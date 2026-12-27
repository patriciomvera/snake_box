import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s41244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751857) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1080971124630487086) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 9150593962542034059310) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 78074720927756) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9740205143286557491204) (lf 3375401) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342104577880981538) (lf 1135033563021803622) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486430125394151096454) (lf 1112477078286237708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091565) (lf 87970459942926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 3293533) (lf 117110136348821) (lf 117110136348821)) (node (lf 434227) (lf 125355869110316) (lf 434227) (lf 434227)) (node (lf 1513271053890756680) (lf 936838887815667748) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007219) (lf 8707800032884510294036) (lf 2007219) (lf 2007219))) (node (node (lf 4093878293) (lf 13423370312) (lf 4093878293) (lf 4093878293)) (node (lf 16711688377) (lf 139654620758136) (lf 16711688377) (lf 16711688377)) (node (lf 16711753881) (lf 7305541231908302716936) (lf 16711753881) (lf 16711753881)) (node (lf 8658067565) (lf 7674737350748855124028) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 954870335869190202) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362575905) (lf 9372062987713613070400) (lf 4362575905) (lf 4362575905)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 147337511018500) (lf 3473717) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094009357) (lf 131951596797976) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 1153057303689166860) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574767) (lf 7674728318260832927758) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 3178861) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447589) (lf 109963242962996) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 936856486645727300) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 7305757417884556427296) (lf 8389566549) (lf 8389566549))) (node (node (lf 1288063580436160534) (lf 900827138058944536) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 35738222026797) (lf 7084387479601361141788) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402653) (lf 6936642379230459625480) (lf 8389402653) (lf 8389402653)) (node (lf 1153060609606910140) (lf 114362363281476) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 1008916280780783688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231151776) (lf 806222407751811080) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742819) (lf 7674728317161321299980) (lf 7315742819) (lf 7315742819))) (node (node (lf 113260302033030) (lf 3350935) (lf 113260302033030) (lf 113260302033030)) (node (lf 1433647) (lf 126454307012636) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 882803943187972116) (lf 15906513101) (lf 15906513101)) (node (lf 140203773485231) (lf 140747018862606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893333) (lf 3539315) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 139650862661696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098995421161226388) (lf 1062958371697426502) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991351) (lf 8707800039481580060704) (lf 991351) (lf 991351))) (node (node (lf 12819095695) (lf 1008913529518686238) (lf 12819095695) (lf 12819095695)) (node (lf 95509714830349899516968988) (lf 9298239962830412316700) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1144037465017401502) (lf 7674584199774221926408) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 9445881521099734106302) (lf 140750776959046) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 2617368583) (lf 2617368583)) (node (lf 2751782949) (lf 1080981571400237142) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 1112503466297262088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930661) (lf 140746884644876) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154485289) (lf 105564391079976) (lf 3154485289) (lf 3154485289)) (node (lf 14027448463) (lf 891800691847618592) (lf 14027448463) (lf 14027448463)) (node (lf 8657969233) (lf 8707601874500905631764) (lf 8657969233) (lf 8657969233))) (node (node (lf 12550660253) (lf 3539325) (lf 12550660253) (lf 12550660253)) (node (lf 4362543157) (lf 125359358771296) (lf 4362543157) (lf 4362543157)) (node (lf 14430150809) (lf 15839158380) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 7674737337554715590692) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910173) (lf 878297596391964716) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 9298023798844391161900) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821409) (lf 114358336749576) (lf 17248821409) (lf 17248821409)) (lf 70926889525313)))) (node (node (node (node (lf 155655) (lf 141304224686273) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 878304193998700596) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 8412724202890844700724) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382180388) (lf 6936642381429482881036) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 9740205152083657170948) (lf 3162411) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342130966965370914) (lf 1144046259834699888) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 44535120453701) (lf 1112496869495832588) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497500845) (lf 6936714440123032567822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482931) (lf 139649520484396) (lf 1482931) (lf 1482931)) (node (lf 132506252353737) (lf 16577232932) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403))) (node (node (lf 10805813389) (lf 15302418532) (lf 10805813389) (lf 10805813389)) (node (lf 9150449853405299277976) (lf 7084324427007554584600) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117010369560772760) (lf 9445363544462503018504) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389500989) (lf 9445624781828193304636) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552453) (lf 900827140743299136) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575969) (lf 9372026976508780085344) (lf 8657575969) (lf 8657575969)) (node (lf 61029808136231) (lf 9445453618654073847820) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112160656171140) (lf 3408183) (lf 112160656171140) (lf 112160656171140)) (node (lf 59927477723173) (lf 86871887822876) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 882803942785318926) (lf 745551) (lf 745551)) (node (lf 110620845065368920025317422) (lf 9445615749340171108366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702859460773) (lf 105565599039546) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933397) (lf 1071964475467087940) (lf 5704933397) (lf 5704933397)) (node (lf 7852433461) (lf 7305793446681575456800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319071) (lf 1080971123154092056) (lf 1319071) (lf 1319071)) (node (lf 68723570860085) (lf 9298059818845317169180) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489042972) (lf 81372987424776) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 14093889002893577470062) (lf 129755526299716) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 1117002671837872200) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 666607519627640840) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 9445615748240659480588) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 909359) (lf 139648446742556) (lf 909359) (lf 909359)) (node (lf 15906480269) (lf 9932529684) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 6936696429023057936404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520954912905) (lf 3424633) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515671) (lf 126457259802696) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 1153030364848906310) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 130852622024736) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793625) (lf 878297596123529256) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 7822203208151649861676) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510223393) (lf 7305757404690416893960) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841377) (lf 129756331606096) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 10134560903) (lf 10134560903)) (node (lf 3825541129) (lf 1035951072684589152) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 16577003528) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 7231790287708884205582) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980732527781374738436) (lf 3293521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583686697) (lf 125355600674856) (lf 7583686697) (lf 7583686697)) (node (lf 1958095) (lf 10737836064) (lf 1958095) (lf 1958095)) (node (lf 141303419347153) (lf 103364025614356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12483543196) (lf 3441023) (lf 12483543196) (lf 12483543196)) (node (lf 4362543145) (lf 138553498501216) (lf 4362543145) (lf 4362543145)) (node (lf 16711868617) (lf 15973376110) (lf 16711868617) (lf 16711868617)) (node (lf 8523833435) (lf 9445624768634053771300) (lf 8523833435) (lf 8523833435))) (node (node (lf 123708011454623) (lf 963877534184423468) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 9150666019036560490540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806307) (lf 129751499767816) (lf 6778806307) (lf 6778806307)) (lf 70926620958785)))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 1008913530995081268) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 9150593972437638709312) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 81373255860236) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 756688309476966532) (lf 3326251) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 368653) (lf 85772107743256) (lf 368653) (lf 368653)) (node (lf 114912455614661) (lf 1112503466565697548) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855504637150434525356) (lf 90169483231246) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080579607) (lf 3424613) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670284) (lf 891816085010481203) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1728691) (lf 9445804903823055896596) (lf 1728691) (lf 1728691))) (node (node (lf 12684861581) (lf 16913031292) (lf 12684861581) (lf 12684861581)) (node (lf 11585104751533025091634) (lf 9150368770466037219352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1007707) (lf 6936615357632695353352) (lf 1007707) (lf 1007707)) (node (lf 139105067180221) (lf 140750105870396) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1026927930309902400) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 9372081028500401651824) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 8707601870102859120652) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 3522871) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 98966515908636) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695949) (lf 9529876494) (lf 1695949) (lf 1695949)) (node (lf 132507192090855) (lf 8781541969884674048014) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 31338296188937) (lf 3285391) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759956) (lf 131953878499386) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 936857586157355078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 8781532972581023940640) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805829775) (lf 878296495806578716) (lf 10805829775) (lf 10805829775)) (node (lf 68723839311925) (lf 9298113862040845713436) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101255839) (lf 7305631303900850290696) (lf 15101255839) (lf 15101255839)) (node (lf 141304358985967) (lf 9445795923012080205892) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 13221666949) (lf 13221666949)) (node (lf 15503532199) (lf 1008922877850550356) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 846775145363636232) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 8781541968785162420236) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3293509) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 125354929586206) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 1062947928283119636) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 87970862596116) (lf 1974385) (lf 1974385))) (node (node (lf 10268876937) (lf 3539321) (lf 10268876937) (lf 10268876937)) (node (lf 1466519) (lf 139651399532616) (lf 1466519) (lf 1466519)) (node (lf 1761479) (lf 16577593424) (lf 1761479) (lf 1761479)) (node (lf 2039929) (lf 9445804910420125663264) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293661) (lf 954870334661230632) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021037) (lf 8855247897879028072492) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843409) (lf 107761266884616) (lf 1843409) (lf 1843409)) (node (lf 70927023808577) (lf 9445795929609149972560) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 11208351879) (lf 11208351879)) (node (lf 828755251310133384) (lf 1144037463741677664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217785703672605851654) (lf 1071931486091722760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314358828) (lf 8707529813608332689422) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583834157) (lf 138549740404776) (lf 7583834157) (lf 7583834157)) (node (lf 53331750412361) (lf 1062947929088426016) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663525072) (lf 107762072190996) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 18143888187405) (lf 13087506460) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639529) (lf 138553766936676) (lf 8120639529) (lf 8120639529)) (node (lf 16711950549) (lf 17180917879) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 129753378816036) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454617) (lf 1135014320024813612) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 9372062976718496792620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 9445795890026731372552) (lf 15504007331) (lf 15504007331)) (lf 141304359002353)))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9150666030031676768320) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260036) (lf 6051252709085342334988) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900812294652502150) (lf 3309873) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315234829) (lf 105563317338136) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614601) (lf 16577036300) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7305757407988951777294) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 12617932860) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 90170691190816) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914386137229) (lf 878296495538143256) (lf 103914386137229) (lf 103914386137229)) (node (lf 16845889723) (lf 7822194192156302082076) (lf 16845889723) (lf 16845889723)) (node (lf 6107602973) (lf 8707502788712033533960) (lf 6107602973) (lf 6107602973)) (node (lf 139104664527037) (lf 108864805060676) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1135014321366990912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695649) (lf 129754385539180) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108012517094375590) (lf 8707709956493916209164) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1216014783430770703) (lf 3522875) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 129754989961380) (lf 116558702215196) (lf 129754989961380) (lf 129754989961380)) (node (lf 1925327) (lf 1071955127135223822) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 8781587005880947834894) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330428900450345598984) (lf 3391859) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466967) (lf 125357211287616) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 13289021510) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 8707755003485306273824) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095695) (lf 1008892084880957468) (lf 12819095695) (lf 12819095695)) (node (lf 68723570745373) (lf 9150593952646429409308) (lf 68723570745373) (lf 68723570745373)) (node (lf 139653010866382) (lf 8781370829800298774536) (lf 139653010866382) (lf 139653010866382)) (node (lf 17249067199) (lf 8781587036667273412678) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1543577607) (lf 3227925) (lf 1543577607) (lf 1543577607)) (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266882) (lf 891787500996575240) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16846282987) (lf 8781587004781436207116) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 130853629116558) (lf 94569274638376) (lf 130853629116558) (lf 130853629116558)) (node (lf 7449731087) (lf 1112479278651703328) (lf 7449731087) (lf 7449731087)) (node (lf 7584211025) (lf 7231862348601457147924) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416458905) (lf 3391869) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 138552693194836) (lf 1368215) (lf 1368215)) (node (lf 14430134423) (lf 1112518864292118608) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756623416) (lf 7305793448880598712356) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 87046201075363972919820312) (lf 1080971124227833896) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139101174472885) (lf 7379562415175108132908) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101206689) (lf 108860778528776) (lf 15101206689) (lf 15101206689)) (node (lf 70926889590897) (lf 140753461313646) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 1135032463510175844) (lf 101166412513416) (lf 101166412513416)) (node (lf 127007083520135) (lf 806225706555179020) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 6936696425724523053070) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339658901) (lf 3539287) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369155863667130412) (lf 105564659515436) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12396716473473078771784) (lf 1153057305031344160) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111830139851395718072385586) (lf 108861583835156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830093) (lf 13087653934) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 136355548954736) (lf 12416622745) (lf 12416622745)) (node (lf 16711852185) (lf 5239505895649074839560) (lf 16711852185) (lf 16711852185)) (node (lf 1144052860663447738) (lf 9445795905419894161444) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1008911880453079196) (lf 900827139535339566) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 7084387489496965791790) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520101) (lf 6051171644292049518604) (lf 59930162520101) (lf 59930162520101)) (lf 141304358969537))))) (node (node (node (node (node (lf 155653) (lf 141304224751841) (lf 155653) (lf 155653)) (node (lf 319523) (lf 1116999921649516590) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 7084387492795500675124) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426180) (lf 8707502790911056789516) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9740205152082650513412) (lf 3408169) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1342130966160048162) (lf 1144040762276560998) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8486466154191170060422) (lf 806234502648332300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 8707583856803861233678) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641530511650192507012) (lf 3342685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 483379) (lf 131952938975276) (lf 483379) (lf 483379)) (node (lf 123709085556937) (lf 11006271524) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 8781587009179482718228) (lf 2056439) (lf 2056439))) (node (node (lf 4093878285) (lf 14228676692) (lf 4093878285) (lf 4093878285)) (node (lf 12416524441) (lf 139654889193596) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253227720) (lf 7674476113383164837896) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889492541) (lf 108864268189756) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 1026927929907249210) (lf 99517413499043) (lf 99517413499043)) (node (lf 8657575997) (lf 9372081002112122585152) (lf 8657575997) (lf 8657575997)) (node (lf 1099008066820014244) (lf 87970325725196) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 147337511141389) (lf 3506485) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315365933) (lf 136349643374616) (lf 7315365933) (lf 7315365933)) (node (lf 14027399305) (lf 806232303759261710) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291503) (lf 107761669537806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3195245) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 963886882651390098) (lf 13154803780) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8389566517) (lf 103364830920736) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829783) (lf 954870333587488792) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311931) (lf 7822257242551085383708) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389304349) (lf 7231790284410349322248) (lf 8389304349) (lf 8389304349)) (node (lf 1139548161054703804) (lf 8707800059272789360708) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1026930679290298440) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 1112467182413004808) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 107761535320076) (lf 8255283307) (lf 8255283307))) (node (node (lf 113261375774854) (lf 3440961) (lf 113261375774854) (lf 113261375774854)) (node (lf 385063) (lf 131951865233436) (lf 385063) (lf 385063)) (node (lf 14027432077) (lf 891794094777851924) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 9445795893325266255886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 116561655005256) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 1071965574978715718) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 8781587015776552484896) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 1026927928028200990) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 9298275991627431346204) (lf 106115557187765) (lf 106115557187765)) (node (lf 139652339712158) (lf 90169080578056) (lf 139652339712158) (lf 139652339712158)) (node (lf 2105473) (lf 8781713137456840015942) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3473689) (lf 4764852231) (lf 4764852231)) (node (lf 2751782921) (lf 1135024766928781398) (lf 2751782921) (lf 2751782921)) (node (lf 8412634141899923931268) (lf 9127223304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722662957) (lf 9445795892225754628108) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362461229) (lf 109962437656616) (lf 4362461229) (lf 4362461229)) (node (lf 1695943) (lf 891811143248035872) (lf 1695943) (lf 1695943)) (node (lf 141303419363565) (lf 8781388850795878055956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550643859) (lf 3359103) (lf 12550643859) (lf 12550643859)) (node (lf 3825639465) (lf 126458870415456) (lf 3825639465) (lf 3825639465)) (node (lf 15101255881) (lf 15838666860) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 108862657576996) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954589) (lf 878300894926897196) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 9371810775139363586092) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345375905) (lf 8707800026287440527368) (lf 141302345375905) (lf 141302345375905)) (lf 70926889394241)))) (node (node (node (node (lf 286727) (lf 141304224555201) (lf 286727) (lf 286727)) (node (lf 1017911383462019235) (lf 878307492533633076) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575599) (lf 9298239976024551850036) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 7231790286609372577804) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 110512261111943) (lf 3195179) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 891789696731340812) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 7231862345302922264590) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 3539297) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 98967723868206) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966728) (lf 1062947929356861476) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 140747421515796) (lf 2056371) (lf 2056371))) (node (node (lf 12684894365) (lf 15436636262) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 8855211858086892765208) (lf 1531963) (lf 1531963)) (node (lf 1117015867253129368) (lf 5460875831733246869512) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 114361826410556) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 954870336271843392) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 9372063005305799114848) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13208400242012121219110) (lf 7305649320498383061004) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112161729912964) (lf 3424567) (lf 112161729912964) (lf 112161729912964)) (node (lf 59926403915789) (lf 92369446043676) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 891811142040076302) (lf 876623) (lf 876623)) (node (lf 110621361578709332567638062) (lf 7674737325460087685134) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (node (lf 134702322458773) (lf 109963645616186) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433477) (lf 1153029268759904324) (lf 7852433477) (lf 7852433477)) (node (lf 16980582645) (lf 7674728328156437577760) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357582479) (lf 1116999920173121560) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 8265096193911231774748) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846086340636) (lf 8707529810309797806088) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 115457138711704186634747966) (lf 130855037943876) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 1135017070347386952) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 720650710592782344) (lf 581699) (lf 581699)) (node (lf 909419) (lf 7674737324360576057356) (lf 909419) (lf 909419))) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 3154436111) (lf 92369580261406) (lf 3154436111) (lf 3154436111)) (node (lf 1062963875027648652) (lf 12013699092) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9372026984762365821102) (lf 7231844334202947633172) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023609) (lf 131954818023496) (lf 2023609) (lf 2023609)) (node (lf 1540295949585793046) (lf 13959299123) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2089207) (lf 140748226822176) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293663) (lf 878300894658461736) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665325) (lf 8855220876281263800364) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838113) (lf 103363220307976) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841345) (lf 130855843250256) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 11208302727) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 1080987068958376032) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687899719) (lf 1062947927477813256) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429734148749317144620) (lf 7305577264003856629774) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371454885892) (lf 3342673) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583834159) (lf 126455112319016) (lf 7583834159) (lf 7583834159)) (node (lf 1695887) (lf 12013797408) (lf 1695887) (lf 1695887)) (node (lf 140753663541484) (lf 8707709960891962720276) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12483526802) (lf 3539327) (lf 12483526802) (lf 12483526802)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 14430052505) (lf 16577839214) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 114360215797796) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677893785) (lf 1026927928967725100) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 9298239971626505338924) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 130851011411976) (lf 15504023779) (lf 15504023779)) (lf 70926084087873)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419248833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 1026927929504596020) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 9298167925027583557696) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 8707529812508821061644) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900803497552822404) (lf 3178801) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 892973) (lf 92369177608216) (lf 892973) (lf 892973)) (node (lf 13490512069) (lf 9395658764) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368015970476) (lf 8707601871202370748430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838675991) (lf 3457381) (lf 5838675991) (lf 5838675991)) (node (lf 33538930286613) (lf 123156980039726) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069898670280) (lf 891816092325429308) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9224480056518695862450) (lf 6936714450018637217824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 17047249022) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819341499) (lf 9297942723055982067736) (lf 12819341499) (lf 12819341499)) (node (lf 6510305365) (lf 7231763262812585050120) (lf 6510305365) (lf 6510305365)) (node (lf 141304224719085) (lf 8781713131959281877052) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 1035935129564659776) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 9372081032898448162936) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 8781388846397831544844) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1215997190170861574) (lf 3359035) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130303739076749) (lf 102265050841116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679555) (lf 12013649934) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 9445624756539425865742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 936857582130823238) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 9445615759235775758368) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819112095) (lf 878297595318222876) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311917) (lf 8265105201110486532124) (lf 68723839311917) (lf 68723839311917)) (node (lf 17114603679) (lf 7674566185375712411656) (lf 17114603679) (lf 17114603679)) (node (lf 17249067259) (lf 9445804930211334963268) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 13221798021) (lf 3293455) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 1026937276360065108) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 882803942382665736) (lf 1859779) (lf 1859779)) (node (lf 15906726115) (lf 9445624755439914237964) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237139) (lf 3342661) (lf 1237139) (lf 1237139)) (node (lf 131404458745999) (lf 126454441230366) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465167) (lf 1112518860265586708) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946257) (lf 8707583860102396117012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393365) (lf 3187075) (lf 12416393365) (lf 12416393365)) (node (lf 1564839) (lf 123159530176596) (lf 1564839) (lf 1564839)) (node (lf 1761431) (lf 1062963868517138483) (lf 1761431) (lf 1761431)) (node (lf 1693423836756623476) (lf 7305757420083579682852) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53330676293657) (lf 1008913530189774888) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 9297969755648862617644) (lf 139100906021021) (lf 139100906021021)) (node (lf 2105569) (lf 8707745983091911983112) (lf 2105569) (lf 2105569)) (node (lf 70927023743073) (lf 9445804936808404729936) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513444) (lf 1035953271707844708) (lf 101166412513444) (lf 101166412513444)) (node (lf 98531217821732469624815622) (lf 1152996279987888136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873069) (lf 8781316789903305113614) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583834153) (lf 139649252048936) (lf 7583834153) (lf 7583834153)) (node (lf 62127843434569) (lf 1112518861070893088) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 8707745989688981749780) (lf 958547) (lf 958547))) (node (node (lf 33537319477269) (lf 13087522846) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639513) (lf 131956831289446) (lf 8120639513) (lf 8120639513)) (node (lf 15101239449) (lf 17181892736) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 130852890460196) (lf 17114816747) (lf 17114816747))) (node (node (lf 864779649745649816) (lf 1144021519279570988) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 9372080991117006307372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 9445804897225986129928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002337)))) (node (node (node (node (lf 1597573) (lf 9482770506746634698944) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9298239982621621616704) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 6936696424625011425292) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900812294652502148) (lf 3326257) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094009381) (lf 109961363914776) (lf 4094009381) (lf 4094009381)) (node (lf 13490512009) (lf 1062947927746248716) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 103363622961166) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 1062952878165819452) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 8781388857392947822624) (lf 8121131093) (lf 8121131093))) (node (node (lf 846764701413179532) (lf 878297595049787416) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1126004373065261234) (lf 8264916049926136627228) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389353501) (lf 8781289765007005958152) (lf 8389353501) (lf 8389353501)) (node (lf 1153060609606975724) (lf 8707755023276515573828) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305118368) (lf 630578718045208584) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870067985174806694) (lf 8781496932788888633356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593105864873598982) (lf 3195197) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 129753983254668) (lf 117658213859356) (lf 129753983254668) (lf 129753983254668)) (node (lf 1925315) (lf 1153019920428040206) (lf 1925315) (lf 1925315)) (node (lf 140203907735759) (lf 9445669792535699652622) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428900450345582600) (lf 3424627) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417831) (lf 131954281152576) (lf 417831) (lf 417831)) (node (lf 14295802005) (lf 13288529990) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 8781541979780278698016) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302671) (lf 1116999920441557020) (lf 1302671) (lf 1302671)) (node (lf 95507501207548606221221916) (lf 9298167905236374257692) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123159665295518) (lf 9445453616455050592264) (lf 123159665295518) (lf 123159665295518)) (node (lf 17114816751) (lf 9445669823322025230406) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 1144030866671910996) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 1112497968739041288) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941613) (lf 9445669791436188024844) (lf 1941613) (lf 1941613))) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 130854635823246) (lf 95668786282536) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027448519) (lf 882793492458659872) (lf 14027448519) (lf 14027448519)) (node (lf 70926084186193) (lf 7305649324896429572116) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12416393353) (lf 3416479) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 123159664394326) (lf 2023591) (lf 2023591)) (node (lf 15101255893) (lf 1071971072536854608) (lf 15101255893) (lf 15101255893)) (node (lf 16712114361) (lf 7674728330355460833316) (lf 16712114361) (lf 16712114361))) (node (node (lf 10625756967207516225564) (lf 1116999921246863400) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 8412580083304722071596) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821409) (lf 8707754990291166740488) (lf 17248821409) (lf 17248821409)) (lf 70926889590881))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 101166412497032) (lf 1144039662764933220) (lf 101166412497032) (lf 101166412497032)) (node (lf 127008023044231) (lf 720652909616037900) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823949) (lf 7231844330904412749838) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525703317) (lf 3195229) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369155863667130408) (lf 109962706092076) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1513262256791076936) (lf 846775147242684452) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 8707754996888236507156) (lf 2023669) (lf 2023669))) (node (node (lf 4093911069) (lf 13087703092) (lf 4093911069) (lf 4093911069)) (node (lf 16711622837) (lf 138554572243056) (lf 16711622837) (lf 16711622837)) (node (lf 16711950537) (lf 5903588682303826657288) (lf 16711950537) (lf 16711950537)) (node (lf 2072701) (lf 7305793462074738245692) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079192) (lf 1008913530592428078) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 8855301942174068244526) (lf 8523358271) (lf 8523358271)) (node (lf 55531981545509) (lf 6936615359831718608908) (lf 55531981545509) (lf 55531981545509)) (lf 141304358904033))))) (node (node (node (node (node (lf 286725) (lf 141304224751809) (lf 286725) (lf 286725)) (node (lf 811043) (lf 1135014320159031342) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382426148) (lf 8781289767206029213708) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 79791760605869319544422404) (lf 3424553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1342130966965370924) (lf 1117024662070427760) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8486466157489704943750) (lf 846775145632071692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 8781370833098833657870) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417827) (lf 136350985551916) (lf 417827) (lf 417827)) (node (lf 132505178579145) (lf 12013830180) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 9445669795834234535956) (lf 2023603) (lf 2023603))) (node (node (lf 10478020867438799912972) (lf 14362894422) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16711622825) (lf 6346382606463792283672) (lf 16711622825) (lf 16711622825)) (node (lf 1008923978503880856) (lf 76974940848136) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8658067517) (lf 8707755018878469062716) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1080971125435793466) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 9298239987019668127816) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 8707583855704349605900) (lf 1892455) (lf 1892455))) (node (node (lf 1206988891270258692) (lf 3522869) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234829) (lf 138548666662936) (lf 7315234829) (lf 7315234829)) (node (lf 936859236700815496) (lf 806234502782550030) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110621361578709332567834702) (lf 8707745986390446866446) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7895918115861830975622) (lf 3244397) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 16577495108) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 8707709967489032486944) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805829775) (lf 1008913529116033048) (lf 10805829775) (lf 10805829775)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846489043028) (lf 7305577260705321746440) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1153060609204256956) (lf 8781587035567761784900) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 11074084997) (lf 11074084997)) (node (lf 3154452519) (lf 1035937878545055816) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620096901280) (lf 666607515064238088) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 893035) (lf 8707745985290935238668) (lf 893035) (lf 893035))) (node (node (lf 113261375897743) (lf 3522881) (lf 113261375897743) (lf 113261375897743)) (node (lf 516143) (lf 136349911810076) (lf 516143) (lf 516143)) (node (lf 15906480325) (lf 1112497969544347668) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 9445804900524521013262) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10805780631) (lf 3375481) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 123158724870216) (lf 1564857) (lf 1564857)) (node (lf 1540295949585891398) (lf 1112519963132674118) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 974951) (lf 9445669802431304302624) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 1144021518340046878) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187757) (lf 6420241649148895789096) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 9445795924111591833670) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 4765048839) (lf 4765048839)) (node (lf 3825541157) (lf 1144031966183538774) (lf 3825541157) (lf 3825541157)) (node (lf 8412670170696942895236) (lf 12013600776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930605) (lf 6051198666989325418510) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583686701) (lf 117659019165736) (lf 7583686701) (lf 7583686701)) (node (lf 16040714439) (lf 936836688792412192) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 7231970434992514236436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 102265185861778) (lf 3383707) (lf 102265185861778) (lf 102265185861778)) (node (lf 3825639449) (lf 131956428636256) (lf 3825639449) (lf 3825639449)) (node (lf 16711950551) (lf 16577822828) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 8707755005684329529380) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910169) (lf 878304193461829676) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 8412724198492798189612) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 8781587002582412951560) (lf 6913040483) (lf 6913040483)) (lf 70926621089889)))) (node (node (node (node (lf 548871) (lf 141303956250849) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 900827139937992756) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9298023806540972556346) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 7305577262904345001996) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 92919001325701) (lf 3244331) (lf 92919001325701) (lf 92919001325701)) (node (lf 368677) (lf 1144050657881211000) (lf 368677) (lf 368677)) (node (lf 44535120453641) (lf 1112497969007476748) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 7305649321597894688782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309060) (lf 3375461) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466531) (lf 102266258800686) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 1071955128611618852) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 8781713109969049321492) (lf 1859795) (lf 1859795))) (node (node (lf 10537312397) (lf 16107724912) (lf 10537312397) (lf 10537312397)) (node (lf 4228358203) (lf 6641611576436974796824) (lf 4228358203) (lf 4228358203)) (node (lf 1117015867118911640) (lf 5903597689503081414664) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224768237) (lf 129754989428796) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 872488965) (lf 3326211) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 963877535526600768) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691421857) (lf 9298276037806919712880) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400238163494748198) (lf 7674584201973245181964) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112161730035853) (lf 3473719) (lf 112161730035853) (lf 112161730035853)) (node (lf 59927477723149) (lf 94568469331996) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 1112497969141694478) (lf 876635) (lf 876635)) (node (lf 110621361578709332299202606) (lf 108861181181966) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143619751945) (lf 3162479) (lf 18143619751945) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 123157785346106) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704818709) (lf 1153057307447263300) (lf 5704818709) (lf 5704818709)) (node (lf 16712114405) (lf 107762877497376) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805829783) (lf 1135014318682636312) (lf 10805829783) (lf 10805829783)) (node (lf 35738221977645) (lf 8412670146501176623132) (lf 35738221977645) (lf 35738221977645)) (node (lf 1567320846488993820) (lf 8781316786604770230280) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 14093889002893577470014) (lf 140750642741316) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 1144024269602144328) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 806232303356608520) (lf 1614019) (lf 1614019)) (node (lf 876643) (lf 108861046964236) (lf 876643) (lf 876643))) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (node (lf 7449468943) (lf 105563719991326) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 9933086740) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 7305631310497920057364) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780629) (lf 3473785) (lf 10805780629) (lf 10805780629)) (node (lf 1564851) (lf 136352864600136) (lf 1564851) (lf 1564851)) (node (lf 1761491) (lf 13960110160) (lf 1761491) (lf 1761491)) (node (lf 2023655) (lf 8781713116566119088160) (lf 2023655) (lf 2023655))) (node (node (lf 35736342732825) (lf 878307491728326696) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 6862999537914772619308) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010214945) (lf 8781496930589865377800) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808625) (lf 140751448047696) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1117015865977405536) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768226848834) (lf 1071931485487259656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314407980) (lf 7674512145478718750734) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980840616371656237060) (lf 3391829) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362444841) (lf 131952670539816) (lf 4362444841) (lf 4362444841)) (node (lf 16040714383) (lf 10738393120) (lf 16040714383) (lf 16040714383)) (node (lf 132507124990160) (lf 7305793440084505690132) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12483543186) (lf 3211649) (lf 12483543186) (lf 12483543186)) (node (lf 8120705081) (lf 131956697071716) (lf 8120705081) (lf 8120705081)) (node (lf 16711868569) (lf 17180917811) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 8707800041680603316260) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863938201) (lf 1035935128222482476) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 9372026947921477763116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 140746616209416) (lf 15772459235) (lf 15772459235)) (lf 116061638510497148659695680)))) (node (node (node (node (lf 1106053) (lf 9482770506747171700960) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1080971125033140276) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9371954901322555981888) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 8781316788803793485836) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900812293645844612) (lf 3211569) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3020201997) (lf 94568200896536) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 12013633548) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659603) (lf 3539301) (lf 5838659603) (lf 5838659603)) (node (lf 33538661720085) (lf 125356003328046) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898653896) (lf 936852081955274803) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 7231862355198526914592) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638229) (lf 878287699444989976) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001528627387) (lf 9298239960631389061144) (lf 138001528627387) (lf 138001528627387)) (node (lf 8389402715) (lf 7305550239107557474312) (lf 8389402715) (lf 8389402715)) (node (lf 141304224719037) (lf 9445795918614033694780) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 1080971125838446656) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 135802974158899) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108016365720846534) (lf 7305757406889440149516) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1216014782356905990) (lf 3391803) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130304812884109) (lf 105563585773596) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925325) (lf 16577052686) (lf 1925325) (lf 1925325)) (node (lf 132507192090799) (lf 114358739402766) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857884217955877012) (lf 109964048269376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 1112503470458011718) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 7674737335355692335136) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546511) (lf 954870333855924252) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311901) (lf 8412724189696705167388) (lf 68723839311901) (lf 68723839311901)) (node (lf 17114521759) (lf 87970057289736) (lf 17114521759) (lf 17114521759)) (node (lf 17249067247) (lf 114362497499206) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 1035944475614822484) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 891787497708085256) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 114358605185036) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161207443) (lf 3162439) (lf 14161207443) (lf 14161207443)) (node (lf 104465350049934) (lf 131951999451166) (lf 104465350049934) (lf 104465350049934)) (node (lf 7449731143) (lf 1153019920830693396) (lf 7449731143) (lf 7449731143)) (node (lf 7584211053) (lf 8781370836397368541204) (lf 7584211053) (lf 7584211053))) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 126458065109076) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 1062963873282097232) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 103365099356196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10625612834976808796184) (lf 1026927928699289640) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 7084387488397454164012) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843361) (lf 9445615746041636225032) (lf 1843361) (lf 1843361)) (node (lf 70927023743041) (lf 130857722298476) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355901063) (lf 3326241) (lf 13355901063) (lf 13355901063)) (node (lf 92919873962120) (lf 1080989267981631588) (lf 92919873962120) (lf 92919873962120)) (node (lf 98531217821735768159698950) (lf 1152996279988445192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127639781) (lf 9445399576558056931342) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136283283) (lf 3473751) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474180087848) (lf 95669054717996) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 62128917192783) (lf 1071944679626792992) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007699) (lf 9445615752638705991700) (lf 1007699) (lf 1007699))) (node (node (lf 2214830101) (lf 13087604776) (lf 2214830101) (lf 2214830101)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 1153051258992459884) (lf 16711852233) (lf 16711852233)) (node (lf 17114816699) (lf 140748495257636) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008894837821505688) (lf 878300895061114926) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 7084360467899201519662) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 5460875833932270125068) (lf 1876069) (lf 1876069)) (lf 141304359002305)))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 878307492936286266) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9372026958916594040896) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 7231844329804901122060) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1155085) (lf 3375413) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 125354526933016) (lf 3020201997) (lf 3020201997)) (node (lf 14027399365) (lf 1071955127001006092) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574823) (lf 8781496933888400261134) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893319) (lf 3457383) (lf 10268893319) (lf 10268893319)) (node (lf 93091568007182266614972436) (lf 102266661453876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107619411) (lf 891820483057057843) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 9445471644047699640352) (lf 8121131061) (lf 8121131061))) (node (node (lf 1302559) (lf 878300893584719896) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 8389402709) (lf 9445372551661757775880) (lf 8389402709) (lf 8389402709)) (node (lf 9445872513900345131196) (lf 8781541999571487998020) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 954873085252239432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 806221308240166920) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 9445579719443640451084) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 3277117) (lf 96217938911367) (lf 96217938911367)) (node (lf 129754989961356) (lf 123155772080156) (lf 129754989961356) (lf 129754989961356)) (node (lf 128656686547138) (lf 806232304161914900) (lf 128656686547138) (lf 128656686547138)) (node (lf 140203907735727) (lf 129751902421006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954929301) (lf 3473779) (lf 88520954929301) (lf 88520954929301)) (node (lf 516135) (lf 136352327729216) (lf 516135) (lf 516135)) (node (lf 16443416725) (lf 16577511494) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 9445624766435030515744) (lf 16443416757) (lf 16443416757))) (node (node (lf 1564831) (lf 900827138461597726) (lf 1564831) (lf 1564831)) (node (lf 95509714830349899919622172) (lf 8855464061865049227292) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139653010866334) (lf 6936714436824497684488) (lf 139653010866334) (lf 139653010866334)) (node (lf 17114816703) (lf 129755660517446) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4764803079) (lf 3326229) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1008923977362178134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 936823494652878856) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930667) (lf 129751768203276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (node (lf 1071961176664227982) (lf 98967321215016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712335) (lf 882803943993278496) (lf 1712335) (lf 1712335)) (node (lf 8657969261) (lf 7674584206371291693076) (lf 8657969261) (lf 8657969261))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361316282518) (lf 136353804124246) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150857) (lf 1112519963803762768) (lf 14430150857) (lf 14430150857)) (node (lf 17249018041) (lf 107763145932836) (lf 17249018041) (lf 17249018041))) (node (node (lf 10625756967207516209176) (lf 1135014319756378152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 8855301941074556616748) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821457) (lf 8781541966586139164680) (lf 17248821457) (lf 17248821457)) (lf 70926889590849))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959808045) (lf 1080990367493259366) (lf 3959808045) (lf 3959808045)) (node (lf 8486466157489772093634) (lf 806232303625043980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823917) (lf 7305631307199385174030) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 3244381) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369155863667114024) (lf 116559775957036) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1513271052884099144) (lf 882803944261713956) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056437) (lf 8781541973183208931348) (lf 2056437) (lf 2056437))) (node (node (lf 33537050976269) (lf 13087752250) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526441) (lf 139654083887216) (lf 12953526441) (lf 12953526441)) (node (lf 15101141145) (lf 6051162634893771505672) (lf 15101141145) (lf 15101141145)) (node (lf 8389615725) (lf 107764756545596) (lf 8389615725) (lf 8389615725))) (node (node (lf 1008911880453062808) (lf 1026927929101942830) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 9298023799943902789678) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918533) (lf 7305550241306580729868) (lf 64328745918533) (lf 64328745918533)) (lf 141304358904001))))) (node (node (node (node (node (lf 548869) (lf 141304224686305) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1144021519413788718) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 13134604253569890156580) (lf 5903624713299868942348) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 9740205152083657170950) (lf 3457321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966965354530) (lf 1135039060579942512) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1646665) (lf 882803942651101196) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 9445453619753585475598) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3440993) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417811) (lf 138550008840236) (lf 417811) (lf 417811)) (node (lf 132506252353741) (lf 11006828580) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 129752305074196) (lf 2056419) (lf 2056419))) (node (node (lf 10805813397) (lf 15033983072) (lf 10805813397) (lf 10805813397)) (node (lf 16711622809) (lf 6346436649659320827928) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867253227672) (lf 8781280757807751200776) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566573) (lf 8781541995173441486908) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 1144021520219095098) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543137) (lf 8855464092651374805076) (lf 4362543137) (lf 4362543137)) (node (lf 61029808365639) (lf 8781370831999322030092) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 94568470126724) (lf 3359031) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538124849165) (lf 139648178307096) (lf 33538124849165) (lf 33538124849165)) (node (lf 647235) (lf 846775145766289422) (lf 647235) (lf 647235)) (node (lf 110621361578709332567834670) (lf 8781532962685419290638) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1253401) (lf 3260781) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933445) (lf 1062957276212330564) (lf 5704933445) (lf 5704933445)) (node (lf 7852564533) (lf 8781496943784004911136) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819112095) (lf 1026927927625547800) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 9298023790048298139676) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567305452923551772) (lf 7674512142180183867400) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 2089087) (lf 9445669822222513602628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 13221568645) (lf 13221568645)) (node (lf 6912548903) (lf 1080973874818842696) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 806225706286743560) (lf 1597507) (lf 1597507)) (node (lf 7449960547) (lf 8781532961585907662860) (lf 7449960547) (lf 7449960547))) (node (node (lf 927837191354310790) (lf 3547567) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 385039) (lf 138548935098396) (lf 385039) (lf 385039)) (node (lf 13758931085) (lf 936830091722645524) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017742) (lf 6051252713483388846100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893321) (lf 3408249) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 125357748158536) (lf 1515687) (lf 1515687)) (node (lf 1540295949585891350) (lf 1153030368271532102) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 974935) (lf 129753110380576) (lf 974935) (lf 974935))) (node (node (lf 35736342749209) (lf 878296496611885096) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 6641602578033813061672) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838161) (lf 8781388844198808289288) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841393) (lf 9445804931310846591046) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 9597689991) (lf 9597689991)) (node (lf 2751766537) (lf 1026943873429831776) (lf 2751766537) (lf 2751766537)) (node (lf 8412670172895966150788) (lf 9127780360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429613) (lf 6936642382528994508814) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83417800140907063963435012) (lf 3244369) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362461225) (lf 123156577386536) (lf 4362461225) (lf 4362461225)) (node (lf 13893165199) (lf 936847139521822752) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363537) (lf 7305757411287486660628) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10604478610) (lf 3408255) (lf 10604478610) (lf 10604478610)) (node (lf 8120639541) (lf 136354475212896) (lf 8120639541) (lf 8120639541)) (node (lf 15101255833) (lf 15972810803) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 8781541981979301953572) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 878307491996762156) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 8855446056262632734764) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181475939) (lf 9445669789237164769288) (lf 7181475939) (lf 7181475939)) (lf 70926621089857)))) (node (node (node (node (lf 286739) (lf 141303956250817) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 954870335466537012) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 8412724209487914467392) (lf 17114341567) (lf 17114341567)) (node (lf 125909316706469) (lf 7674512144379207122956) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (node (lf 499757) (lf 1144052856904466556) (lf 499757) (lf 499757)) (node (lf 44535120437257) (lf 936847138179645452) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167084) (lf 7674584203072756809742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910035) (lf 3391845) (lf 1677910035) (lf 1677910035)) (node (lf 1466515) (lf 105564793733166) (lf 1466515) (lf 1466515)) (node (lf 1080978823360118984) (lf 882808893070671932) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859763) (lf 9445795896623801139220) (lf 1859763) (lf 1859763))) (node (node (lf 12684861589) (lf 16644595832) (lf 12684861589) (lf 12684861589)) (node (lf 8254890043) (lf 8855220865286147522584) (lf 8254890043) (lf 8254890043)) (node (lf 745555) (lf 6051171642093026263048) (lf 745555) (lf 745555)) (node (lf 141304224768189) (lf 130854501072956) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 9372063014101892137072) (lf 141300197744829) (lf 141300197744829)) (node (lf 13208400242012120989734) (lf 90169349013516) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 918828892453707908) (lf 3506487) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915460010125) (lf 95667980976156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188972610) (lf 936847138313863182) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 110621361574202983892762670) (lf 8707754993589701623822) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 31338296188949) (lf 3211631) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857885867424759972) (lf 125356808634426) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433429) (lf 936857579513495603) (lf 7852433429) (lf 7852433429)) (node (lf 16712114389) (lf 8707745996286051516448) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 1144021517937393688) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977629) (lf 9150539909450900865052) (lf 35738221977629) (lf 35738221977629)) (node (lf 17114603735) (lf 9445399573259522048008) (lf 17114603735) (lf 17114603735)) (node (lf 14093889002893308969022) (lf 8781713136357328388164) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 963886881576763476) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 806234502379896840) (lf 1630403) (lf 1630403)) (node (lf 1007723) (lf 8707754992490189996044) (lf 1007723) (lf 1007723))) (node (node (lf 1220755) (lf 3260741) (lf 1220755) (lf 1220755)) (node (lf 7449468943) (lf 123155906297886) (lf 7449468943) (lf 7449468943)) (node (lf 5436465223) (lf 16577101844) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 7674566191972782178324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715094446217) (lf 3506553) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466535) (lf 138551887888456) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 13959618640) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 9445795903220870905888) (lf 2023639) (lf 2023639))) (node (node (lf 53328528777241) (lf 900827139132686376) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399599773) (lf 7084360466799689891884) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337444088807456) (lf 7674728314962298044424) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 70927023808609) (lf 8781713142954398154832) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 10134610055) (lf 10134610055)) (node (lf 101716168319113) (lf 1135030264486920288) (lf 101716168319113) (lf 101716168319113)) (node (lf 98530627489893313900199942) (lf 1071955126732570632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590572) (lf 81373390077966) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583670313) (lf 136350717116456) (lf 7583670313) (lf 7583670313)) (node (lf 1712209) (lf 16577200160) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 7674728321559367811092) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1286173) (lf 13087473688) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 136354743648356) (lf 3825541145) (lf 3825541145)) (node (lf 15101239497) (lf 17181335680) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 8781587017975575740452) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454621) (lf 1080971124496269356) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9298276000423524368428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 8781713103371979554824) (lf 15772475619) (lf 15772475619)) (lf 141304359002361)))) (node (node (node (node (lf 1204357) (lf 9482770506747171700928) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1116999922052169780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9298185939426093072448) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 9445399575458545303564) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7379454317793297612932) (lf 3244337) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (node (lf 14027399367) (lf 9396215820) (lf 14027399367) (lf 14027399367)) (node (lf 9298240007367613317292) (lf 7231970431693979353102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838725143) (lf 3359079) (lf 5838725143) (lf 5838725143)) (node (lf 64325524299797) (lf 131953073193006) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839167571) (lf 12616958003) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 7674584212968361459744) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638221) (lf 878294296514854936) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845873339) (lf 6420241642551826022428) (lf 16845873339) (lf 16845873339)) (node (lf 8389353557) (lf 78074452492296) (lf 8389353557) (lf 8389353557)) (node (lf 141304224653501) (lf 7674737355146901635140) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1116999922857476160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 2023475) (lf 141300197728417) (lf 141300197728417)) (node (lf 1108016365720846502) (lf 103363488743436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1216014783430647814) (lf 3440955) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103365704188044) (lf 109961632350236) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695939) (lf 1062947927880466446) (lf 1695939) (lf 1695939)) (node (lf 140203907735783) (lf 8707800029585975410702) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428896601853558792) (lf 3359091) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466983) (lf 123158187999296) (lf 466983) (lf 466983)) (node (lf 117112149942421) (lf 13288128563) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 108862389141536) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302679) (lf 963877533110681628) (lf 1302679) (lf 1302679)) (node (lf 68723570810925) (lf 8855446047466539712540) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114456223) (lf 8707583853505326350344) (lf 17114456223) (lf 17114456223)) (node (lf 141304358887615) (lf 8707800060372300988486) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 1080980471888609364) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 891811141637423112) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943843) (lf 8707800028486463782924) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 3211591) (lf 1728659) (lf 1728659)) (node (lf 130854635823270) (lf 138549069316126) (lf 130854635823270) (lf 130854635823270)) (node (lf 5302181903) (lf 806234503990509600) (lf 5302181903) (lf 5302181903)) (node (lf 8657969263) (lf 9445453623052120358932) (lf 8657969263) (lf 8657969263))) (node (node (lf 10805780617) (lf 3375485) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 131955623329876) (lf 2023615) (lf 2023615)) (node (lf 14430134471) (lf 1062963869255565392) (lf 14430134471) (lf 14430134471)) (node (lf 1693419988264583224) (lf 8707709969688055742500) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10625756950164884652056) (lf 1035935127954047016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 9297996777246626889772) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821457) (lf 7674737322161552801800) (lf 17248821457) (lf 17248821457)) (node (lf 70927023611969) (lf 140753327095916) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 1117018065000661092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 806222408020246540) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639725) (lf 6051252710184853962766) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657349) (lf 3490135) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369155862459154472) (lf 98967589650476) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 62128917192777) (lf 1071944680231256096) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 33537319477261) (lf 13087637548) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (node (lf 14295834777) (lf 1153057310265835630) (lf 14295834777) (lf 14295834777)) (node (lf 16846250171) (lf 8781713118765142343716) (lf 16846250171) (lf 16846250171))) (node (node (lf 8265006124671624773784) (lf 878307492130979886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 5903597691702104670220) (lf 59930162520133) (lf 59930162520133)) (lf 141304358969585)))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 900827140340645946) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592289) (lf 9298276011418640646208) (lf 4362592289) (lf 4362592289)) (node (lf 1099004218327990436) (lf 7305631306099873546252) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 147336437276676) (lf 3391797) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 1153019920293822476) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897071) (lf 7305793436785970806798) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 3506535) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025196665124454420) (lf 105565196386356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 891820490371940420) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 7231970441589584003104) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022421519) (lf 878307490654584856) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 8264952078723155656732) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510256157) (lf 6051198663690790535176) (lf 6510256157) (lf 6510256157)) (node (lf 1153060609606975676) (lf 9445624786226239815748) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 963880284506996808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 630578722608611336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 3309885) (lf 95668115988614) (lf 95668115988614)) (node (lf 1062952877763625100) (lf 125354795368476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432133) (lf 806234503185203220) (lf 14027432133) (lf 14027432133)) (node (lf 131407411994799) (lf 130851414065166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84122774184073) (lf 3506547) (lf 84122774184073) (lf 84122774184073)) (node (lf 516119) (lf 138551351017536) (lf 516119) (lf 516119)) (node (lf 134704470204565) (lf 1062958375723958342) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040562678857908) (lf 114359947362336) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546511) (lf 954870333990141982) (lf 10671546511) (lf 10671546511)) (node (lf 95509714816837451367415836) (lf 9150666010240467468316) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139653010800798) (lf 7305649318299359805448) (lf 139653010800798) (lf 139653010800798)) (node (lf 17114718399) (lf 130855172161606) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 1026938375871692886) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 936823497270362120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478821) (lf 130851279847436) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 102265856147496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 1112496870838009888) (lf 16040730831) (lf 16040730831)) (node (lf 7584194641) (lf 90169885884436) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671595667) (lf 3473789) (lf 10671595667) (lf 10671595667)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 15838576691) (lf 16711868629) (lf 16711868629)) (node (lf 1153058410315284664) (lf 8707745998485074772004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357631641) (lf 1144021519011135528) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 9150449846254446313516) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101206689) (lf 9445624753240890982408) (lf 15101206689) (lf 15101206689)) (lf 70926889525345))) (node (node (node (lf 9740061028098481635332) (lf 3326245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7181033517) (lf 1117019164512288870) (lf 7181033517) (lf 7181033517)) (node (lf 7896134315035445444742) (lf 720652914179440652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091597) (lf 7674566188674247294990) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756686) (lf 891811143516471332) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007267) (lf 114359142055956) (lf 2007267) (lf 2007267))) (node (node (lf 1946329101) (lf 13087801408) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 138555109113976) (lf 12953526425) (lf 12953526425)) (node (lf 16711950489) (lf 7231754255613330292744) (lf 16711950489) (lf 16711950489)) (node (lf 68727732019261) (lf 9445615774628938547260) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1335331) (lf 1080959575597277230) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 8855446057362144362542) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918501) (lf 7674485122781442850828) (lf 64328745918501) (lf 64328745918501)) (lf 141304358772929))))))
set_option maxRecDepth 524288 in
private def p41244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39f4757905122630a640514b43908e241449485c509622d0c79d8fc31d6210dc0d885bb053219ac2fa84b3096203040fd80150ad615842324b438b8a12c43da85bf16863abc0d88f3896870a6425885c50f6a16e42df8847120a24a4336877b0b3a06ec73e8437103215a42af8b42a25f132c26784d109a617142588e9f1f3a44b63da8e05837616fa265c4cb1c09440e2a885b89c0b154426884d30b8a12cc25885bb0b721ed488184c71c0a124c039847ea20713442699102a25706c42df51298362449e3da85be899711dc2655125808e025a891c78f0f2a1c4a890c2d50d9d132e04e84d109a6171427784b3096217242658551092616e423e847f0e961ed43dc825b00e601d47428cb906ba056488fc75d0b15447688680a0a23714ec08251198f120ab40c191178cda44567f880a2a22710c421c835ca22312cc887c30f061a00a2886cff10cd9442e1338216a2132414494866ca20b207c35e881888ef442c23b84c509ea13c488291090dc62d2a885c4c52203133c26985c50962171c2e48ea91f3e44047994f29920a226223bc4c5099e134c2e284b50962441488486e30f6a16fc36384771d3e06c42e48f28a213133c26885511f39441e3da8814a20b131426884d30b8a12c42dd85b90f6a440e75385c903623cc2880c551036216ea87fc8eb120613ec25485a6a18b00e486250fd802e43ee26480aea1f300d40b8809e835706ac0d7835ca1ef091c7ee50f58b921402879c905125143c626380aea1df014c23246bb897216ea359c6bb0d6612f2876c0cf005143ae02384a108c943a61c28278a1cf1d8c3a187c70d421eaa872c30901f20de419850e38dce1442870c08121bf212c4a9883491c3238425750dd9196239286dc03921b3028486bc4fb2123212446088ea9073250c41c4963a122258a86ac66d21a72134868c9551245433e2c585850fee1cbc3af50cd881e1ff4221439186060e424b2c96512c5432e1aa8442a19307bc22050c7a1860282465c9551195431604f845b2187212446088d2a18323644a1884ea17f054404950bd81c60c6a459c96511651d663a08758a177105c16a50b986ee09e285bc2510c7142c620590b0a16b038c77850b3a0f60c6a858c24d05a942be37086dd0dae3f3a856c157012541863a49060a0fb0c0438e907ca157128c28650a98aa216ea853c7330cf21e6a83ec74106ce41f2852c14d02050b7e20c86bd049a0b7a851c749070a4182850c4190d9142063999080a13f0d4c1a28278a13b0df484dc40f087942661a982728ebf1d241c2875ea12f1d243af48ef8e821c6c07b8757212223ba452c1831dd120c641888a486370c0418d5095a10e04da849c30907b20dd439b8330a0cb1d34832509192ca2512443c935110d423e1a382d4a11b1a043d048c3918625264a58948a1173d541508e2ea11304e4843c82f129d0cd61848334a10b0c241ba8330a1071a0415e50818cf21e7283fc3710e820c0438e820f20fb1d5c18c907b913e251a83cc95510dd41de39986790c321c1c3cd50758e6e1e7a462c831118941ce2f58618a0e30244252506f91ea247649a891ca0db1d243969065068e1d7a49bc7490e620dec3af486192b62182419c833126e1be2835cc2f10bd41a644f8860a0cf0d1c1a287c10e0e18da832c5eb0c71227e4ad889e914f20cc4538340910b230c4a58884922f259448b506380fa36a2801c1350682400c42f50618e561d7a82fc70b06b9417639d8332a0b7055c04b50598912315a432c12506b920be4178864a0af0c2c3a587750e250cbe184832e86670c241995055922e259442f5053853219143364c2f92ca23ba16dc76d0f810b6616c835305b530b6103825c90b724c442d47a5834e068c0b5830b07361c0c1ae432d86120cb23d0c7a50dfa1e82311c7350f4518763a682550be218da222c61d0dfe188a220c445068a110260ccc19185a1f2c617505182de05fc735904f835241360678166a097013405450498e721862823c38304f141160258feea087064c820c049015140fe2a8847ea07b0acc264804b015540ee49288cd9286233281cc37d04f240de1a9843c8a971d1c2a54fe5809a3f92240c44f090140d602684c7015540ce1be838303f509ee3da85d70b7109d613a834704f517062ec85c0a06309642f58636a05f00dc14e80a1205b0bdc815c84112aa2252814c0c1018602540498123082e0e0c7f4502792a62222413c0a11086209c466845ca04b2114811c93111fd40862248601007e1172447c25504a61b22415c82b111d407e32884bca03b234443ec90510f9406e37286510d21222e4aa888aa0330b3405b50179fee21da80ac0b71fe73fcc4455013807e099c245901180ba020a807c64b05920a0a806c38304e523c62a386f911e2402e4ad893891ab254c46a50098daa19aa803c6450cd540161a0889d200725944535001825a075a7ffc88912a620fa7fec063016d3fee05b84ab05053fe641f8ff792a6212a7fac14306b93fce4aa884c9fe324a448288469fdf130c0554fed908621ee4a1887a8a2b138406145138a2612c428a4feb86720cfc21540f78a2e151a077c0ef01ee00a2366c4e90d993fa63a6825106b93f9e27680c69fcb131c2314fe384b218ea7f0c5e50c093f7e1b08301042a0eb418c4fdd8bca18aa7edc21d045200a23a9c7410ea5) (ReplayFast.packedGroup 6 0x76a8a0c55f103144ce22680470942118a70fc19d03b52f768a08847120a226417c82c103760312476c23d064a0d72430c86111d9240635e82bd17b9212e7c1890110960a2c14d82a322a6452a425c84b230a44cc26184cd0bb214444259133230a387c8c384c3208613648c486e70f422c1c15c918b809645128c4c4cd095612a47e18efd0cda17640c089270a1a24c447f85ab0a5a12747ce51878986410c26684ab09523abc735866d124e24c447f81810b5216ac2e2852d0a1a127474f518592023ed28c1c025097945b60938104a2c306240b451339c3e24048b0916d226546063df85bea2db0af45818b0722da0b641638af4a26712ac899517f8dce45f63da86caa2c312ac7db91191c95212e147916102f6212a8bdc0cf02d544f63b8839aa22b114c389484ba2c205bc88a8e1f12023cd473e913d09862484491895312aa212c44a917b1b62459e02080a8a2c30a3c88a91611c3e459c1638eaca2cf108470f8901099a12ac25482f9112a255449188fb0cda3abc7db84d909863f0c2d485cb0b8a459a8b0d1151c3e240479a8e7d227a130c26c8923124e3cec4aa8931112a23fc8b08f3d084645f28bdd17b22fb0b1c17c517b80ae136479d84231e7a1ed42eb84cd058e02cc894c19d0b7d4456894914b1c3e4454210917b12aa225417c84ab22fa19b44948905108e028c1638dfca2fb0b1c757517b8956248c420866d0146393a8bcc18902cd22ee4aa88baa2ef0dfc21d5175864a04228abd11303f53e0681389209c3f3e0c70f84cd1f0206940b7913b818200740b34f819c3e06944808f811c3e13340608015227645562619145831202a289dd155095612a47db91450cda1074493893111fe16a42e291569f03387c480913b1f0a38d47c082a5229244dc6e4802b007200d40338f7b1dce127c8aec149012544ee70f890122ba05bc89d5171834a450a89dd14b099a06c489d914312aa22548b885d9018a07e48b9c2c1083a0be28b8cfb71c9645246eb516f857a2c0a8b6c6e70f41457670f89012296457426681b10182007406285d90b7e10640b6830b22d71dd41cd5169898602a4056804b0571459e28886e71f89459600b80a8a28b455426684ab228a3eda8b1c7a1167d458626684a90dce14442e285a8a25305ec2559128a2bf019c061515d89563edc88b8e4aa2b7130c054801522b306ec0604e1f9f0606ec70f513f890e143270fc9011c3e455479b8421227d4556145829b0546454e7b290451f6d44fe48084cd095644fc3368d3f1f6e130c06080c5003a00840b684bd08221ddc1cd51458cda44fe89f8922a213175c2884e1fa212387c79081791c69387e0dd816f0306387c0b9904d1c19442625591091f0a38d41529116a21306ec8a5911508421334255913b12aa225417c82c1018e00748848e4f02da19b41c58927077a24c445e5109899a452c89d8955112a0be416080c700ce12ac0519145108e44246ed514b85460a847275145a292451288ad13d222a387a8a3c8c11091240625584d3229624048a38eaf1d3219b42699153035239f28a3c1bb120121ce49888729f13225417c4f879112254c4494d4392aa23ea480c4d31d5a13448a59147099a12ac4808f891f0a3e1c3368927126223fc6a18f210bb616fa6a1c4a90b9216a40b78175209a3b9a480c4d12296451c26689012286350c6ee8ddf1a8b176c8934d439a8613448a59147099a12ac7e38fc51a921e843368923018a2dec4aa82c10d721af444a8b7717060be417b82470c5e0fec3d7891b129625a26a1c4d12296240426685db22aa0304038806f224e35146a1911322af06240fc51559f7a452472649019e6e12ac8a584211202454c33649018b9224028a9c4a9124e24c447f85c9229d24068a58900a2a3249c81185a8a29b174c2df513f92aa225489f514b851e0a4c7c251478956451c33687c309a6452c74c9151229a39f28a8c927126223fc25485cd229d45362ea87a12299453e0bd85a8a29b171c5b4514b9f0612ac8a3866d1246255444a84cd084644fa8a4c02d226d451e7c284230b8e24028a2cf85099a393c89d8955112a0be417e82c104be031c00a801f00ce376c016826701423d944238905117e060c1e08311057a08da89dc4cd2276450e03380c0a28305dc05149019f0a24040b78181209a3bea480c4d31d5e133425485a91202241444c913f85f20b040624f879f121ed47c3513d89563ce479082a30cd944ee4208923095619b46ed8e4f227300b405051378956447289ac4b122571d3c3a585b8a2030d3c3878636a0cf1d2c3ae90669d8b1544278c1a90b7511de895847709ea13c426884d30b8e44042e28ec500e644be25984b1092640fa762c4b309623b142a884930b7211f435b8b4aa25711dc26785c71f814146188823c968700b404144cb8962030223bc477099e13d426984ab099644bc2638b4320a244ac899ceaf223237f2895cb4320a2131c26784f509a212ac2e284b10b9244a40d885bf0f6a394488c8fc2a2533ce488c8e1ea0a3133c26884d30b8a12c47c38e990b921ed48958f209687131c26784f509e2134426984ab0b8a12c42e48b431bfa387c8948e50968717142588b4320a244cc0b7817f037616fc3da904d1df944ce25880a3013e00ac016803522661ed42df81b11d9a36c403384a1217d44ce14c8fc2a0a3)) (q (ReplayFast.packedGroup 6 0x1764444884b09aa135c2668ebf0fda130c82191c50a1a121c45e8ec31ce21e142538ea5093e248c6cc44a7807a129a491c487005e129c24e8ea4894f12a4253852d0b56116c47fc8ff1262233a45ecbdd1096135c26a827b11123afc3f681a9054613342ec84c30a1a471482184d709561e243368927126222f447f892308460ef41c59160924712a473a85ab0a5a127475447ed9112212c26b8ebd239e212c5ee827b111206a426b87ed09ae38023f6c2a30bb2133425587890cda45244948905108e029401a8039238e42ac25582a30f1219b4493893111fe248c4aa896d0bb2133425484bf0b7e39a475487a70b56052421187ed0a4a1d44251858ca38f13348e38d92a39f212c26b84d504f6222475f84cd03523512444c27b17ba1334444816f239d47460d280c0a39f17640d880c503ea07e420591b30bb216fc2dd87fd0ad6144a8e6c7890cd9471e25f849d0a1940ae81582fc911309ec26681b1018200748bc8888a3873c1c2968fa8a34f12ac8d3866a911313345ee827b11120af444c828f160522662ec81b1113146f681582f89113212c26a8fd5099a09ec0d880c51096135415187891cbe12ac3368929120a211c490895311120b04052919b800a0a0a8b5c067008602428adc7b705a61b2a893c37f1b07466c0ae48498eba054c2c3427b97ba212c26a84d7099a09ec2e888491b0605ec7404d8382de06ec0b381690b7e4604187916a909305bc424915b02f63a12424c17b0306389a13dcbdd0ba2471c5ee88490986360c42584d7099a473c210827b08821e848938ec30f0a470a893c7a108821084893427b8dce142c8e6827b211f102c847843a84f7473437387b522fe09ec36686570e9e16fc20691bca39f471c42584d71d01473637387b5103a472e2b485b8a38f2f742e891c69cff12ac25487891cfd47263c28b3ea38f2f746c188490986133428881bb099a22628e2c5d721c546fe38386590c721b3a8d4c4c30a21380e0dd889892032d0459b87cf1679226606286bd0b7d21266c18bdd1096135c26691a91202380c74182a1014610844238849120a230444c890305f20b048df8ec30bae1b9c8bf84b50a2146fe25487851e9f172c2d44901a352360c5ee8f4f08420a3c5ee81bb12013d3e0dd8e25054213348df84410f423d3c2118785237546f621d83470c7146a615191bd084246a48e251c38b96304a8d4cbdd1b0613342eb86e70a22360c5ee86e70f6a175c8de91c308420a8c26684ab096a44d48bf86c70582105c12c91c708760e0440a877b2351471e40d881d0e561e8c3838638a387108415184cd2386175c8e2c4410f421e248dd51c38b7e1ed48e0c4410f42449e3c48b3e920313342e89127088216fc48080c4a37b360c5ee884b09ae47040dd91bca38312ac88c8df6a37b13348a191bd237f175c89351bd895646f488c8d7aa37b0a8c22087a10f124524714842323770af45f04d839096360c26a84d703763afa6c1cbdd1096135426b8d831d7e135426680c1018a00541608fd51fde0a2c3c484ab0cda248c4aa88951e92445e21082f89b07212c26a8fd5109613543c482a31cbe12ac88b4bdd9096133c7c5884b17ba360a8dcc14d03e9360e26784d71d692f765ee81a517ba360c26680c1003a45e28dac0c505a6030403780710f1235546ac835d0f0a46d421c8fd0a36b031416980c100de01c46aa8d591fa20d742ed815903f5246e4a5891a9b072f740d28d829137230444d51b383f207d41bf843ca34b00548d24d83899a450c42584cf095646cc6c191191bc546ce42584cf051e46cc7e4884b099e452472a51b3899e1e247e4515184de053c0484e7fa2a219b25eec84b099e2f747c5493992721be25eec84b17ba133c7e44bdd97ba212c26b84cf095612a41518e7f084246cc0ce91b50f1205ec3368923124e2554498886f117a23fc1e085ab062214948db8e6d01c607528dbc049031a033c08551b5837646ce15184d509ae133c26684ab095205ec8d98eb90f1219b4493893111fe16a42e285cb224e3aea8d9c4210546133425587890cda248c49389551262225445e82f9077a0b041c580c7236300740b651ad803e08ea8d2c01f046d39fe151884b09ae133c2558e7f0f1219b44938931117a23fc0dd884b099e135c73f84cd235a46941de838b235f05b400e80c0a35b05bc0c0904d1d9d469642584cf09aa3d0c2118f450f6a133425485a90b8a16fa5eec84b09ae133c2558bdd1bfe446475b4bdd9096133c8d68421099a2f740dd884b099e46b41518421057a46942e984410f421e245f051a5899e13548d691af099a449c8d251af8956446472c51ad89563d0488c8e20a3571dc40b54bdd9cae0a845ee51a583760a8c21084d5099e133425580c50b7e0b048d28783235319b48d3c92312aa3e228d2c44112023f4a8b9c7b522e5468e3dd8712a3432cec2848b34a33f350c472519d924625544725173903620541c0843b038216fa42bc81b22e61b2a425c84b1f0502264aa8856810f0224000808690973ef43c4884aa3370d5421d5199908a21cc0ee5197903620541c0843aa32b03ac42cc94310b1464e01a803d1c7d241e4a4890691e7252c4795191849a0b5a1cdc30b0735463e1c3835ca29b1ed48a6518d80ce010404a4875918221d28c4c4bd230f196432b8712a30b06c46a251538842) (q (ReplayFast.packedGroup 6 0x484014522b9fee02d205dc0bb24533fcc14152278e721502912c7810dba19c2911c01d012548861008282a43f13a425e521d8e72186a90dc4a108c148660368028a42f1e0436e866ca42b154423e5213858e484c42680b6a427222c32282c7095e00441415211a38e1172907c1050e7608cc1bc832ea02b0b1c80a917ea41b122c22d520b82ae0262448c891050548268b48090a40f19ac81d91eea40b0b64557489191222382825c4c72095480e02b9018a40324e448c51ff830e41328fec2cf050547ee2a18474a3f3081c01451f782fe00d405251f58cda12b42d451f3830e46fa8f8c60f0c2e1c4a8f7c52d08bd47b646286f8a3d71ed440d51e9a1a212bc8f3c59b0cd9473e02791cea3cb00b404f51e380ae02d28f0c2a52271052e09e814b06b9477e272847ea3bb13b406251db80ae02da8e2c4e700e6031a8dfc0cf020946160509181800202da8bfc645058e0a128b9c5bf22b71dd420a839aa27b0b347fe512d8046040a87bc63f059a1aaa81fc4e7205301cc0604fdd816e002c1414d4580ce40a24adc703237d209e01c882692b3133c896409b899e026a4aac2a52291254e2249172929713b48ad494389d247124a0c4e922fd24fe2748d44927b13b48c2493b89d2460249ac74521ed2446271903e92131d147ee462d8e8a18b2317c7450c5d18ae3a2862a88b7112422d445f8892117a22cc44908b11176224845c8a8b1d1c2a245478e8e151a07bc74701ed1d563a087548eaf1d043ab45498e8e15223d6c7430f591ebe3a187ae8f531d0c3d447ab8e861eaa23ac44b08e911b6225846c88e7112c2394471889611c218fc301063d0c661808318863b0c0418e446f889611ba463c30b2279226627588989173231c45c4867918e219a46ec94b11b922a64a588a89183252c488482d918220b2448c8c1112121fe460887e90bb230442e485591822152257c955095d004e4aa801290f3255443c48f7921223da434c90910d1244e49a89129273256c49c490f92b62562482c95b121d22d64ad88b4917f241445f48259286209246cc94311b122b64a988ac9043254c410492d92a624b237cc9410df1237e49f86f891bb24ec37c48af927a1be2257c8df095d22b646e84ae868322bc1a048ab915a0d02454c8ab0681208e45483408027208c009482d905a004a414c829002520964128012904320840094ffd89ae3ff28ecc04708c543ae22690eaa1cf101487350b78e9a42da16dc74b05b543be22690eea13b1ff484e50318e9a40c2242c44f090911f6227847c8f831d2c3e0452388a2148a230c44d08c10cc618483308c731d3431c4fe38e9a3f8a31dc74d0c7518d63a686349fbf1c9c7ef46378e9a18da241c44f090511fe227847e8be7114c2f94467889a119a232c44d08c9118e226846284170c341054f9589da3e52880c7052201475e2709142a3ab20048514fe5889a3f928e9c49b0125473e1ae814b064a040a8e3c8cb106d46ee27284bca36b138c8544933920a24ca8d3c15703f945ce01c82ab0c02209a8b7c837109a020405a8127033a07d28b4c06900d60d728b1c63f0d55458681d866aa277122401c90af09f944b6016912c907b230441e512d813642be47285c1013d026e24684fc8133026400a809aa15712a43c485a8909701745a14241909609047c5500b8ba6207213dc3410df2402c454424184f6133c36f8f848473090400c82389f2b01c416880c29eff10ec1ba837f020506d60da835c9d870014491c00b00fd212e13d84cd1efe06c44258ec3099e13547ca87a1236a0a3c060801d160e45e415e484b899a3dfc0d8884b1a8a248a425cf7f04f61334267918510953dfe13d90ab1d86133c7bf84210882458c13d90ab1d86133c85750ab837613348a690ab124709ec491884aa15709ec36884cf0dbe13d4855884aa2530c5407548b18682231c45850af8f0a1e247e850798046042247dd07911f542ae79c84210ba63ce40bd87b5099a12a48b9877b0b5223ec4aa886f2252076a7cad0af1fa53dfe7a086dd1e893b0e7618fb70dc23f12761c6dd0dbe3eea491c4d51f95212e4258fb709a23f0a425c6d50dbe3ee2253c44d097e118213dc4a704f6212c26b8e9a894f129c266816f113306ec89d4841906e17064aa8840894f09ec5ee884b099a226426184a7238a248c2ec81b10a2214348a180c501820b0435e82d3002a007c2e08fef0ad60a2c15c81fb083a40e421e8375047a17d48d38f8c92472f742e889229c7b08ac13a492397ba212c13d8899094e133426191c508821e844918f251f2a10a42e58b3692473c8c4918b690b963e4271cc5d10a21380e3d0892988521e0459f489984f62f7442584cd1252129c8c288990f420af47018e391c7a0a4c3c08bea9c070a44581492984f62f7442584cd094e24a470d8e39052625b422087a11c7a10a43c091ba92db175c896492990962f7413d84a712523c944b686e708823e5421485cb0ba22cda4b6c29122dd24a64258bdd04f6129c266896d238a0a9425580a3108e241449489230cd925b61528bdd12da141c8b7496d909609ec25384cd1c060a948b749318ba2142a493c44d00a6118a491c7811f2122f62148f9091131e047bf44a789aa3e3a13dcbdd094e05bc8b484a702de222413d884b09ae060c0c0904f1be91fb65178a3b0f9e28da253cbdd04f6) (ReplayFast.packedGroup 6 0x139c06153e18ec61eaa9efc72106d60ec485e53dd8f023cba9edc06d08fe159c04953d98fe2106435e82daa10f1c6c09a90870ea94f5e3e5842b87f610aa9eac6b30f814f4e25f91d8a1cb0f9487253d181c604d2461c7dd06da1d54461842aa79f12ac47384fca79b1b7c04d53cb89a613f49c980b6a793194434953c7806e4f1615580a0a7874e0c04d4883916a220a857c179215e4df29e0c06301694efe2ca8668a74b06249d253bd915a248433646f7923623cc31586f70a8d4eee25c86bb0b72106c3e053b98406092414153b7a40224d29a9c05d26a54ed644388a0a65b4cb482653b38b26116a9d8c1b103f54ebe3da881ca75b04d482a8934a5034a0430252d1805e4b429d5c18d20994dfe9bf93a9805a4e9e0bc809e82b34e2c27d414582b205141ae53a5835207d29d1c553024948b6274922ca45748ac41a5345911617043228299014200149a2816aa743061c82752b38d2e1a443b792b2a4c30a541009260a73f2094421539d89d647429cdc1a903f14e667fc9202a72f06348255395a456238a9c9c85511d54e4645688e2a71f238c7fb91e2a71b0624825487f90fe24aa9c5c83d11d54e263da85bca70f0174945c02d25154e161008218a7072364473519fa33e16b29c0c4eb0b754dfe2e088e526fb172427d537ba1e64de647484fca6ef00b433593759fe202829b9d091014149360d8924ca6e33fdc449536f80164d2a8c4c44f23114db600e8096a6d70a4c02b917f058e4da6415885301654d9e14984d720294d9632886caa6c706ec826520f809a483a119c73b04654d86066835ca423122c0199210a6170b04985535f87361ddc25e535d8bea3f9280ed01d04314916922845ca6b706fc0605211a02618049085359801201fa9abc03f0c02117a9aac06309ae02d28b6c03308b645b404053538b22163c019848b08de02040899352a2db14948b6486fa1a221ba9a9c45b08ba11bc238852b0bca23c29a8c9370b0d483e06791b7241e43c2119c233065d4d3e32284aea63f14ec98f534d8382450a8c4c4e523114d2e322829305054d2616393478c8a0a0a9a2c38b050d4b5e0b592d702cd4d0e273806d0902351423f534180da113c24d8910a033136480c533f8f02172c2d6533d86ce1d5299dc60124494ce61ac82d6a66f233c469885b107a4cd699a80e8a65f00f402e848b265d4cd60048080a667121c488533180ae00f4997d2d1238e49aa996c41302d549ae01e926aa65713ac0dd9142a65301dc31b847ca64f195c92446118c1618443895325a1a24022991c6a9264324cc429531f89261182105c2550be2082a98ec60120114c6e0ce904ca01318fc8045319808e11342628461249612f20a3c15b028e0d7298bd0230b4d4c561bc8330a62710441cd531185a20b4c1ae530f897a05ac3bb839aa61b20dc2e091e4a617067406353098192003c085831104354c1e1128028a60b0e4445c86f8a607081c1ae528b82e24a2c968517582a645d2980c2d301894bfe3258282a5fb13b406052fb80de01c41ae41b5837206d297cc4c524754bde02892f5898a14ec23052f3819203a2978c01f04794bbe8c3921ea5db054c0a0835ca597113c96552eb833a02d2974c1d710e621428dfc151237d4b9e0228092a5cb04fc1ae52e380ee0d72970c54d0a454b7e05a8ff9013d4b76064816ca5b70b3c05c52d98ca2487a96bc413118d4b5602b8080a5a74ae404f52d1825a0202967c2c704023fea06dc201051a085c06d8824a59b1324159804b015d4b2e32891baa593430c8f752c790b62112962c29d01414ade95b8ffca5870df413952c1819e040c10f8028a57f040c39e8104a57b06c42759142a57713b47ca81ab22854ae6861845ca56f21342e080a0a56b1954959c6530e254ac639d8334a55f06a40b352ad88e20b0431286c8a3fb192c10091fca5570a4489c52a98c9612ba953c44d098a12f2952c54f0a454a8e12f8082a237014488d4927898a249a950d20321be01fa94fc54f01a2148a943c0230475249e30a8926a1830a7413392871095043623890c11ff9041e0868017020d4a7614e8267253744e44208b42a53305640fe529780ba00b441f884311aa20e44668471252b212c22e845b25271794123862b0e4a24644828604a52306948ff528f809e08ec0118104a51b1044463527fa4fe027a945c841013d4a2614e9013250f210489c528582fe14b48625283919620e4920d24122714a064338914a4ff210c41c8080a4fb20fc93dcff724b549e62769142a4ef3fe47fe52758942024a939c7930e253f76423883f10563fdc7ee5271801602da937c4c5092a18548ec526d806e08040528fff201d48ce0238157246549ae296845aa4d3496c933c84d0b82028a930c82124c149961bb873d0661498e0ce841d03f5498641f80a4a4bf014c30a8466a4bb17ac31b48af8c0a244c457525b858e3ff292cc7ef0f3d495e25884b90d2122ae48e88aaa4ab3ffc1415253818201bc1ae52518a76119a901c4d92405493e0ab8090a49b13ac2df524b8caa194c924c5330a721c4a7fac1551fe9491e8a3809ea48b235446452438aaa0492920c0390916212c91fc21108b948f624d8094a477011c29d921aa4731cd43cf523791aa20d291ac00b0165481e01e9206a4671254918c06d012548be2498fe4a45b1ed42dc4121823e)))) (q (q (ReplayFast.packedGroup 6 0x18fc26888ac91fb1b7c27f47a9863e3d7426387a91c5d0efe18f8f5d098e38bc1df87a982de05fca25904f1dbd197e280866b090e17d423243bf863e3d742628f71098e38bc32f83bf11c9197e32f85d31ee9197e2e2831f1eba13147b884c71c5e12fc7b584b30db613fc28084d3099e121c7488f6327fa244232ec4c51ee2131c71783bf8b8244c218fc8fd1ed617447628f19063e172c7ba84b10cba0efc74881bb0b7e16ec3da85511ee613547b1465d91fa3dac7628f19063e172c7ba865f0b2640a441f8ff709823dc422488ad185218fc3da8f72877f135c26c90aa863f197447e8f6b0cbe14b476f85270a56130c7178ec51e3205e48148845204621cc41f8ff7108e22fc8798455098211147b88d071a0616a43d484a9095a16440678c29176a17dc33186f910620c7c1df838b17ca05b47b9819d0f6a076c2128f74863f3b7c0678f55063e063c5cf8b9b079605aa5f2c38b17ca05b40ce81bb288d0efe1df83bd06c20c725f2c38b02da0b3c0dd8e90976b2ed4337818f055a3d5232ec8fd1ed6197c293852d0a56130c7178ec51e3205e481488471056115426084451ee2341c681859d0f021e243be8f751eaa17743d4865d0cc219945da8be507b60f846078c09063e2274419820505d60a0a3d4cb6108ae2d142828b648cbf341c47e8f6b09823dc42618e2f007240a442188cd08be17dc2fe865f0b22340c2c78939123212b42548839107e23547fb8847126617443d48f7318521e9ca2486610d4a1aac124862d26a6370c87b8e9128a306ec8eb54498f523dcc47e8f6b098638bc814865f095a211c87984c11ee2501e15286d50cd94bce0ce85ba985312c42df85b9033a06ec2a88e9127823d8a3d4c8fd1ed6130c7178ec51e3205e481488452046174468384c11ee200e442188cd08be17f4681865f0b2217dc2c788dd12d2112486284870f5216b42e58f750dce144a3d4c6990b221e0433085951eea1ea43da86e71851197e47e8f6b098638bc7628f1902f240a442290230892431424380391086233422f88471e5220fc2608f71096a12cc25885a70b5617142e5877b0cbe199c3308f75115a4bcc7b987b50dce215a979c4d909aa3a447b1807312213b1676284a920522114811884310b223f47b584c31c5e00e42608f71280e06a48ff8edf0a5a514c2d585c50f021e247ba8f55086e062c0fb8167024e4bcaa03c4c31c5e500e0bf9406a05323f47b584c31c5e00e4260943b1ee13b1647e8f6b098638bc22484b10bb23b149428edf205220fc46a94031d2206c406085bb207e01542a1846f1ec5500e46a85d9096206a42dd85430aa250947b1502991fa3dac2618e2f28a25122762c48711fa3dac2ec84c31c5e00e42608f71096240a46e1848b1d8a3d8a814c5d92682055c95e85131ec6026474886d104be018c15280a1108e20fc7948ff705fa498c05a48fd91fa3c6481494152805515e0208092a8a705fca059231a04a169a814c8fd1e3212c426984cf1d223d8c0d8902891fb172447e50ab9ee650d47b148fda1563b7c91888fd1ec650c6a09848928132394999c8cb24d523f691890ab1dbe5024a2588fd00e601b47488dc3091e4cc247ed0ab1dbe14b425993331c5e13240c88f711eaa1e2447e85aca66711249999284a46312c42698e91099e3d8c039915891fb23f4466933324d542ae85584891ec6123c6e181510086121c91850aba862134c7489363286242ac47284cf1ec613447b994530a021b847ba94558ba650d2a29c4d11ee6134c74885c90b8e3c6449e8f74a15705bc2e08d4327fe51447178f19099206647b88f550b9242aaa18d40902de50c447285c127fe0634717545182de064c9ff8e2ea89705bc0ba81791dbe38bc26384c31eba3dac9b18e9109a65026a049415891e1224a255409a8622394465926b1dbe238c7fb9363209a3a440ce91e3282a370c03193411ec5500ea1888e31fee500ca04819d0362513e74880b500c6513602b944b9ec64d046e15449a7fe05e4827d04f1e31511e05c8e90a88b157c23f544389a6478aa20c0d70a4550fe0318470a87b0a648fb543b85320282a1cc259286f105c16b54358aa248b2a19c4c3015150c6a0184faa46b0a4c16382f9112a224c4458ff7246a4d2aa17c4c30a1d50b601c93a6a857024c04a824d201950a60498095049a051aa13c4e10a19443688680a4a84b018c23754198126121c2509418a847178421b81fca843116ca0fc8ff0b4d50760d291d6a837424427f5419a4d63d72a0bc05723b60b845a15415a63602d2a09c48926f950460a7940f8646040aa06c645050d5026a048f5d097e131c7b58e2f09f623942e0940b23fe3b7aa05c03502fe027aa04c44923fe3b7c942926b1c5e233426188e709f63daaa01c5c91e32500c27e88e5119649aca03d3a11dbd501602e846ea807171c7ba85c91e3211240d4893f23fe3dcc76f86d3250a3dc42648e2ea803437422d53ff8072027a9fec06700e6370c4ac8f62a7f713b48af5069863a41a409b53f9848e09aa9fbc937046d1a5e38c87528d1f1a3c25a8696a7eb093413941398272173c433890aa7e700a4887825306b91dbe3b784bca5eb014424992f4a7e310143d553ef802a007c11f41af85a606bc06253ed85920a129f5c48909f54fa638e8756a7cf1dac1c853e583de0f5c21f53e380e6) (q (ReplayFast.packedGroup 6 0x15e4081557d822604d2abdc41105a920a643e8828aaf31c8c18d55778e3a0c62197c737065d55d64598390aae71d9c1c855718f9655be3b187acaadb0f8c3d0556b88221b2aab4c76307f62274ab3c9650f59243e4878946aa1f1364a8753c580724f1486193569fdb3fb410d48c38e2e230aab2c76b0f594c360168057261a020aab1c3770e7608bc199556180be0184454555f881a10faaaec37b0661556e1bd8731065d4ab626b92acaab31cf40809084aaaf25944405269852249a2aaac6452219554e4c38028aaa30e043fc909a9b070dfc0f58d82899706940c4917901520074265554f892e144aa14c417285142fe02190beaa9b0e0c1ae554b87b61102aa4d4d911c5551e05c937105f155160d29278aa8705e40515541808253d2a9fc2f706d20be2a9ec29b222d54ee100900ea58b00dc96255398b964002a9bc073005154d62aa863306b954ce0c69040aa630a6ca67552ba4060b34a95552fa9d6514e7fb9452aa5b53aca95d37105ed547e025951eaa530b1c17b55278986410aa92c5c909fd548e02582af0155548625d86ceaa3f0abc057500182ea40021dec42307794fb632593ecaa3b1ae4376550580ba1234a82551b8bb21432a82d505013554661bc832ca42b138c90a550faa1e02daa8bc12703b94e469c884f8aa2b017c0cf80b4aa27054404c55118a8216328d6c0152359543e42989330d55543626a94baaa17136c24c950980da1202a5ec4db2979541e269805709fa54169c58082aa07123404d938b109554060338514a9ff01047f754fda05a028a1dec785077953ee1488e44a9f3034c0d18166a9ef0ddc19654f5832e029a8a9c17b22a553ce1938236a9e3063c9b154ef832a10dc1f954ed84da081c11b54eb858e02daa74c6130c1a1c4aa73d41b281511de27e84770a01539621b86ee88cb011c23254e38f1218fc88654e186060ffc45854df848e18b62f2862ca9bb0f743d054db89a21b4c27f5183872e460aa6cc4d72981535e14880a0a9ab18fc32488aea9a725a43d652ad80c63fdc46a92ad016d534626482b50159533e21082fca99b1744a3f521b8082131c90d54cb85261b7c32284ff233a19aaa64c033091e116aa63d15f269a50a2a62c03908b5530e2f2864324022422a60c8d51fee018ca1280b50a864bcaa5fd3b9121152f624b850ca977017423854b9854a44daa5bc5dd0a2552d680293dea48f16a492389028e1b1c3437f94b5097e1502a5ac70d0dfe17ac2318540a883155ca2054b38982175c374850aa96306c481f54af889e124c48850b9847608fc12890b8a87340fc061855128721212a56c0732957113c48853d18f2e1a3a918d23101450ce61b293d08277045c07b413382760ce409954a98986459a971c07525c5529e2638460a91f108ca4754a586b209e2a51c38302b952864a88756a93f3f24a4ec4891f79526e247805709a620fc4218ff7107202dc05a808328c20444201824506de400aa4cc04d08cd525e02b84d302b305640404583892e160aa4ac05d09160202a49c4d508dd41e60279079047d160e2a88582a9230c7444f894727d1523e2148f24a1af435c04f548d8dc214028ddc44f2375522e2f2827aa9134e2c043548780e6139c23f5485920a251aa41c21104260f028c1d18302d5520624784faa5e30054978547f89ba1432a3ec4d10db213f2a3dd07b063951e6027810928ef008c11e547587422c7aa39c54328e3135ca12546f95222ac40718ab8a8db134c27d546b854e0292a34cab71572115c55f54678e361d52915c7350f3547c67488ea30c023af25ebcaff09ee2bea5e9d1f117a52f565928b3b073e2cc25e9c05308cd2f3e02b922b01052f365e68be117a60e7c5eb4bcd979a2f541d48bce979b0e8c1d88bcca8cb122469e544781fe511aa31c11d023200a2a30c48f00660202a2fc0390141517626980b6a1c3134c02b90e1016d516e632848f1a4551666528057189d514e47184fca897170447284fca8931b8c9e452d380724b4aa23c73d06653d5e150829d1ead38c614d8e30a7fb38bc3008e5ca6f3015c059536189a602e299ec4d309f944be38e933c92c320c44b050ab8072431c22d504f899e13f2814c74d0e961b1a762c057010530a60278102904f11244134c0f8dbe4f2a604c2f917ba3ca49bc49b985f24dc47fe47a99fee3ff232ec04f020e04141849360877f137c373850a863f0c7c7ae84bf098e3dac71787a9077e3c642e489b90cba239427f84d3099e3a447b193fd225d2f96292865e8cbb0c7c7ae87a90cb926e618f8f5d097e3dac26286df1ee10efe18f8f5d098a3dc425f8f6b17ca3dcc369831f1eba12fc7b589b908ee131c71793a11dbe502c2e088e50f5213f41df8e91257a4ff46e1912f091a3d8a1dfc31f1eba131c71793a11dbe502c25f8f6b137211dc5f28f73108e24cc1df84c51ee212c40d485bf0f4e43da5f2c31f1eba12fc7b589b90b8e3dd45dac1a9127d26e618f8f5d098e38bc9d08edf28162ed44dc84c51ee2211481187a90b521e240c58f54976b0c7c7ae84c71c5e4e8476f940b0b8223942628f71097e3dac25484ff0db61b4c0d48bb51ee926e61df87a913720c7c7ae84c71c5e4e8476f940b108a408c2628f710b521e047ba81a9063e3d7425f8f6b098a3dc42638e2f27423b7ca05883f173e2ed649f8f72973f) (ReplayFast.packedGroup 6 0x69aaf7c26f012157b62e885beaab3033c0c79558abd7033caacc04f064e042a6b3c03908ba234c8a394d685030c1c181830500721124aeb8847107e20ac41080550522403c1408d67058213b4aac55e7833a17248a955dd88b6437686e8500abaf00e4a6b55d185222ab2ae5c4872955565684894d6ab0b506c04f5577834a02faab8c321047155a6067816caacb13ac06355598376031aa76c4b109721a52a71c409118d494e6588484835706ac9294cb18e9e048c1ae43f387d605841f941a7834e32c2a59c3270471529ea1690912a49407601f901ca9331f24ab45447855a538a834c36520d1498601b92609a8b01046a252c1809e4b0280ac293202950fe1469594a84b1c7cac2518589a64612a09c4cf2825421e1b99086a7b7126c9ed520fa41e34429b3c06326cd49b6148926ca1ef1b5487b5411805e5772885c0312215503e26b9424a0f70d9c83d45838ba2160a9f4c04328213d5e1528f56a7cb0dd49f2528588924a128bfc29322fd47be01e91eea7cf1324ae553c186ce55da9cfc04529d94c7e1fd9570a3ff135ca1f51bf880255928dcc4dd2965465626180aca2c30d9c9f450e588024f9a0d7c4ed035d4316028931e9a5f458422e4d1787ae556268ac04d294d3446263949899cb0de4a234cc38e6e4392625c72d0ebd311625c8692986f0c0c182864b050d30d65c08b410fba2e0a488c4fd105b437422e449988520be213fc40b05b9069e416827f02a2311425180430892069c0bc939f00aa024a0d3c27f2682311441684a30072112418383050932209442781a6893301540318498834f069c80c8d66905b465413f81a71ace00e42248307060a4d046618063104a213c80c4599904a213a24cd15d19c1069e622827f0b32069c24c8d36834f465422481a7273e4ffc02a8847117e137c6648c371a6e4574ae8847f19d218cc6258d17031e1554067804305fe50441ae839302d5069e0b7818302f2069c0368cc922ba33a20d3c2ff186a330c6888ce122ba010c06781a7282245a22ccd195188a00e42248307060a018c26b8825273e213c0b78179278206746648ce90bbe46e213fc03908920c1c182891100c6135c4108825273e20fc42780a11ffa09fc2458c6284ff0c14224830710422324416845b0b3209fc47049119a6e3114672844f122230dc8ca844905fe007400a8055273e05bc0c181791a2a4b8c67481a71a2d34566648d171a03054ca074ce5892e34da625c2a12bad052e0a58102988b46546648d4b1a0231146258ce508920154036939f02f23382680c4d300721124183830500c61224410939f1192238c22d859f09f5339667294ab1a6d312e6228d4b19ca312c02a915c9897134c01c8d00988b352c6979195189634546224d2f89a600e42248307060a015c410939f1192238c8624c4b9a96134c01c8449060e0c146978821273e2324471817918964316a64859f290134be672805500c6015ca558c549a2b352c01c90c509a634062248307060a209442780b5033a47fa672cd2f2bce05e40c1817f02de121c01c8449060e0c146728d01298a14942cf946d11ca004c03195eb008646fa680c307060a232441080632bd6033c24d8d112b9a3382672cd2f2bce05e40c1817f02de121c6728cc71a2a052402180cf2bd2040c292832721560a5468055e782fe05bc243803908920c1c18290c5104220fc41a88c911c60284a62845d0b3e51b46638c5d019e45b4041804f04223402862c05718c534be24384491a5e4e7c9ff919500ae170462e8c4511ca134c9be93a1189534beaf38487218a50b42e088e52b2e126c69750c5890e112486291950a4a57acaf4849b19c157ae24d8cc2abd3010c0a491f2abcf1124031939f860e0c1401c939f27fd428685086c6abcb052ca07519580720c1c180940b0a5a4652a79c04f29e54b2601c92c92815578e2e384fea32b05fc8ca8842abc3112486255df8dd21a4a878c04d21e1577618383012bb704b407355d9892a47629e9c49f27a5442e18283012215575e181830102ee10841dd55d580ba5182a04d40926f9574e267848d2975574626d9508a63b0a7c98e55cfa1ba13e20d3c18b0726069c0b255cd8352062c0b355cb856a02aa8aec04322b947ee31291fb0b75572686191f6ab8f1b7c15295c5aa4a4244aa155c380ce42b2ae0c06d23a556fe15c9034ab7b138c25e55bb91c63fdc472888b058e4dbca7555b99082021a8b7c05722dd56de0788028a22b114488a55b5831a033c8b6533585661a5242ec5c9091e00cc296812d02ea43fc41e885d266956ce0c69362ab6300c41339504ab5f12747f2421980160862ad6c073295d56ae26886d309f949460289250ab531894a5d525f898a497aad3c047092a11829c7c4d3271e4df2ad2c8c911a623347fb883d11ce02dc04195a385d213f280ed01d08b95686133828d00ae00c4aca8082ab3f49ac09a542589165092acec1692b3705b4067819aab3315442c2559789a64df2acac8351fee20dc44592ce9ff70b1c7fd559389ba14420f3c1e70125564626e951aa853019c8eb94292a01563e1e8928ca0f755dc83d912ea3f3113c03b91f8ab1b154c2dd46c58d821b1425e558b8e4e0c6aac1c71f2b05562639e80ff2629561e124869f121156161d986670f15560e333876707561e2aac0c37328cd09de03d8276aaff))) (q (ReplayFast.packedGroup 6 0x3f5c3da85d31f1a579e7de85512bce16f2b58c8e511965324019845d0bea149422a946123855abe267805d2976020cb56c2632d3931866da8c611bd231fc6e1564780e646c62a8848498c337a463091b128fa37aa8d8d1b111d20834b2356a985461e2431f866cac8f5024b2995b31b5946c62688dea98c337a436f90f51bd246c426784ab11ca232c44590d10dbe012c14990070cda17d43bd926b2d52116c002934b281a0b041c596ad2c8e09040398c60ad5b4f8c6d256a98a4a36a4a3087891b9546c6b548005236147d6151878902f647d28d8c8e511160a4c9a5940d05820e2c8d856ab8f761de2b2cd65904795aa647288cb08b65a9e86886df2d4b11243228293095e165c336546180960abca3056598046042aabac2c9051e0be2a30c199064e042c9ebc023047d4f3e0c6917aa3d3133c01988e511c6239c46588d51072532422e94bb280a020c39282470a2e530a237c46f23d239729b7c91d129947a662d8e2f18ff1b7c9e7446f88de47a47138c5b265635ec72e84490dbe31ec63f84d128fa238c47290d1111623a4794893311965324019845d0e4a17dc8f6c63f05260b249f688ad0cda0be4a9f86ab0ece0e8c28c91ed27ad47a62378e5d18b647a40198e5f09a251f447288e911ce232c79489331072532422e87250bee208e31f88cb2992222c86886df08920a4c1648c3726960a14a3284af0cda54fc17c93b900161d9c1fa87450a32518449c812b104547a6237820d1cba4cac62d8d8728fa5964474446f88de388a61dc5f70bfa00cc36f8449279a133ca8288e511c6434446584af11aa19b4a6485190eca4edca5d446fa656397436f8c5b08de0b046c28c3b21e930feaba895698772394473888b107230ec027936f25a2384261dc03311ca232c22e85f50dbe23a479488e71072222c149934b05ee002c0ff825f25a259c4708451d864e51e2237d32b09da397462d93e30186031402a819d0d321154237851d094a2c4228ece4d0526191401986df08924f34267950511ca23ac17385c923d221d40ed446f8dbe112461f8c3b1b02133caf986450526239447188ad21a2222c46a90070cda11bc23885fd0bee1d9428e56a3806651f447288cb08ba116c39288e71072238c46a84d12baa52eca0286270c0a04ac28b890d2d4330bc2a3569f8e4a5a767f08909122e2432b4dc1bb24f15a6641989449853408401f8c28ad0b18fc36a9684ad2f1b547e55651aca22342614d65b11a1053e0a78c28ad2b0f8411e533986aa4ce2b49c8d121e619c2b48c921000a5a3e813934aa6034c04055568d8c024072b45c40d07b610eab44c2c9162d5a1e3008f1881a7034c0145685807e180414f8d2ead070c24186823cad03089c1bb83e1065959fe36c898cacfb13442678fc2a0171ed4805567b86120c34380870f0c3208f2b3cc6e1093159de137826d06b90b0e16182c5104559d620e83eeace7063c0b55671847659be11e966d864e0af2b35c8f701ed30262108c08acd3046c1ae4c29864a30a288bc2a3222d599e09f80cd0249147628e9201297d5996322829724414f3e810803f0c020a7c46693cf1a5d598e36c8fd4acc306ec067816d238a47e4b15c41105ad4546022806722a206d2a32c64b2c55056e273806709361204319847f0aaa113cb0f804502b6025c1378fe9036a5192b2fc5b5103159760118236acb31344b2956278382519616991c498c3113c0dd80cf2cb2471262dd62728ca585462d8c61091634d262dc48f0912316ab0ac4e72c295196b138d510e9e1d34243806709065192b2dc6012ca30a7c87986452ca2401a8e6c2a3239946be27581bb235d596601482c103fe4d2ab2bc0330526099c3009384acab3dac98e8fcaa00f0a4c80356538daa18fc4998f2921e60a4c164866d0d561aa417b82f92a7e4c7caab93f8aca320ac43e938505d24882b27c4891c99593616093e2ac4f589c6a684550912516c69c8067089e443c0208c94ac97170c2b385be91f7077447d85aca77b18fc36a93bcac933edc2458de2ac8f0abc193819907e1591600780eaac870634b20c04b055e029ab1fc2d303823f9ab1ec2d305a2051a7c0c29f0c8a3e02b1dcb9f11c558e615794f2ac6f034c0b64f819f0258b2b1ac1270b114c060c882b882b7056c0a381b526013e067c09220ac67434444a5631819e0634082562f819e063c614562d8c020a7c3355437a07e50dc9f1562b85921aa2b13c4eb2c46121cb138e552c4a58a67da848b1bc1589e243848f09123764726962580ce0104a63562380e6572a6a2c073090211fc9a18d45008a38bab10c5cb084a076ab0fc067008a443a983c235260d4a1e00b9286ac3b0c24186823eac37015495191aca6b701bc9ad51b1837646c47f356198e961d3c0d885c2ac2f113c2528980ac2b1d343a7807309093b260c1817f1d91507e296941f24d5584e05290c308b5584626884cf1bb9583e2968edea2d705248b555c9ab9249aab06c0392c174dcc27e56098b8e36ea766d26b1d99581e26884cf1e75050603781bf0aa603340a08124ac0b05fc76856038e9a1212b00c4891e6d4bfe10092fe988b12c462255ff89aa5012afec2951e3157ee19390790472049c12f8086abf30c3c185816aabef134478455f5823e046c61455f3891213f2af8c489209d45660dd903e850313ac8ac41a78502) (q (ReplayFast.packedGroup 6 0x209626784ab18fe1b7c86888cb2992149493591cd2d46585464a8e111c6e06c42ea814d104a0654ad456a39c56383471a9627829a58760ca8327020d30ee8f68c3b1cb9415649a90552b3d57ee9d08e0cabcf23e4433959e98771b7c27e88e5119630eca64443580ba10d2940c8e72502575641c9012ab9f15440d885d50b7a121436180c6a50300cc47288cb08ba532439288e71072238c46a805d280a11c4aea80830226179413492812b3d10d60198435010556a621981f6a8c3444c0fb4435a80a11c4aea81130869191e32394d4a77b121436185bca66f1ed42a885bc85b71fd416d51eda3da3612949d5cf24d5055602281552bdd47b695e82c29f8b102c21e4c5b8e92162a237c40b05ad0b0e62d932b05863f14237505183fe41427a2c4231e8947a636a95749f8b3cfcad98fc51bc1442e22488d526a622b27e2ceeb1dfd3e4e31f84d5115923c6295852711e13bae019812d24d614b40ba93369dab0a8c3c493bc9d9b0204041812704be51e2411c535104511be72a82c3a656316c161846e9a83239487a4cf7a69e239267ad5a90d8d318626785452901209603984ed2c4e15440a0835d0eff18cc242454580ba133c01988e511c6239c46588d51072532422e94bb2526020a161c77f0a8a0b0c63f8f188eff15141618c610efe2094a3e8f490dbe14042e285c70aa233169168f4a904b318416185450efe239467a8825198933d646594c921a21b7c66284ab006611742fa852505263e149358ed128c25a8a662c8cb2d4e532261dd0d12d4920962688f488eff1dfc9e68f368eff1b7c01988e511d2238c868888b11963ca449994c908ba14942fa88252c0e1dfc31f8c3b1d9a51848e68f20987700cc22e85f70bfa532446a86df08922ecea02874717651dfeb03803311ca232c22e85f5299214943bf926b28c23b52412c03311ca232c22e85f52992149486886df08921a644128ecd28c21914afd8f84904b00cc47288cb08ba5324473883911c6235436f84cf2a0a5014a5d95d504d21d1c0898935123e20bc09a80dd10492ece1498c3723d91dfe01988e5119611742fb85fd2992238c46a90d10dbe33dc67a8f3b1e4e3e4ca82940529760a8c3368517126a1dfc900482580ba00cc47288cb08ba239c2248645052620941828c3a9047034497045459e8e0b0e1618d6518fe342463082c31aca1b7c87a803311ca23a447388cb1e5224cc41c94c908ba1c942fb88232c2a217401988e5119611742fa94c90a4a1b7cb0e94611a823312161cc611dd60b0c36f8fc521ea31fc01988e51196532422e87250bee17246a190d10dbe47d429390d10dbe19141498f85242e1df42d184690aa2583c6838d031eaa3dd446f81990ba623dc2a28bb29f8b318477582c30dbe43d46308eeb058600cc47288cb08ba17dca64872511ce20e447489331e52208c63f86df1ec6350601988e511961174a6488e71072238c46a84cf2a0a5754a0294bb025610d607b906f12690b0eb5f82c31ee2099c6a088cf11a621cc41e8087024e04b403984e708d2154413a848521ea1b84b318fd71e0e579c6b096270c6605047c6835d086a0c8c3ae83889a830b0ca3e84552992212629284e700e615446b08fd52386121487a9627028218cc370835d10923f5a161d0f50dc25b04133947d00662174100828d203a5aec46888cf11a621f44158873107a442c10b91e9202604c40958d411f863f14af3958b26fa227c25582c324415aeeb5e88372d765b02b5ed6c1051a0804a64852510ba5b0c133803310f25af2b61d4131df55b06a098f64ad7f00cc47288e7119620e4a648f7104ce021c041812d00163c1c43c8525051a5af610b8311236d5aee8098fbca3d3575404382671ec942e6b578f649dd7318477590b923d1533e36f82a3299d47a636f90f50dbe00cc32282931a5e17dc2fe88e511d2239c7948933107247a4411c4d1104547a636f80330c8a0a4c69785f511ca232ca64852510ba47a4a3090d11f0a1e247c751e99196532436f90d11f0a191422495f723d15ac610485f2a1733bac63086df21ea42e447290d10dbe19141498f852c3a5a8e2a892170f123e44b30c5d3245921262e98848ac3b1b7c47290d11f0a191446594c9089257ee12091e98b2e12ba85cc04b055e1b7c47290d11f0a1dec1498033119611742fa961d11ce20e4b0d94c90a4a57ec44584ed23d21544b1384850c6642e40ff934b281a0b041c591c5037e0d74190823906fa0faa8f4c6df11ca43447c2864511965324224885d0b2e12bc2678ef89f2701748f44f858c8a0a4c3364eeb98c25ac4775966321e93baeb31885d2d7600cc47288cb08ba532439288eb10ea239c41c88e311aa23a4794804b1f263bacb5a820d2d4659847c24eebad6a3baa7c9c20d1f2610842e49153033a0a3c17c96af058247147e156bb80662394465845d0bea532429288e71072012c10682af2bf6586c42e8f0d2d463bec2738551090a187485c56b9a8fa3f52b5ac4212ae95ace12f823cad633184b5996b10dc25ad47eb85d326fa50d412056b78a4a51e2b5ac85d2c863c1ab58c6e12d61579e3da85d32bcd5ace87a885d11ca232ca64803308ba1494b5887c308525acc22087a11f1a1bc43c28c1aad6717d4a308f06ad63239446594c90066117439288eb10ea239c41c88e311aa1a6410696b12d5e) (ReplayFast.packedGroup 6 0x14b46d64bb3864e58ba353c5f52d6d147613395b925890b0ea6f931f0d4d07de21083c082ab019c0aa92ba82b70b04b32410f821e52c40ad41cf886e062c0fb415b839e056c6f082c3039e043c7e480392876211c415887d054a4f8c160903f033a01cc2278f3f0c8a595c1418f6b0016003c0ff851d1dfe013c876451d807250ec42288731086216441c884721e604b40b88d5700fe0754179900685a71024120c3c9118d043e0e78fb51aa614740e182c300720b4ca1d8843107220fc0e78241054a122c908805d250242ac0408269024e2ecc06c93ad09aa043c7b753ad91aa5014089928b826a217c8bacc2f01ed2ece16982c3054a354c24588270bee17f401c90ab0a3a070c120844922ea50ec41f88d5108e20ac4998f2921e61b5426a8bb2a2eb0b0c24581cf2b923c0a6a9c241039e056c16982c3007250ec42390f31bca4c746a98dd69aaf00e409681712516115c0744d5389aa594a120c24105860b4c0ad81cf054a354a120c2d31aae14748ba814d03861a640e78fb5021f0b0c01c943b108620e441f88d5009e0364152809d0892122c02e9281104e42ac040825f04d217d429294792ce20c9c0ff8241104211c408793aca68705fc94bc78122194a06245884aa2eb056c0e79629039e3bfc16182d3054a57226abc15b039e378228ec2c305a60a940ad81cf0a3a354eb149281104d147616981cf02b614722f4c04f22e9147616180392876210c41c809d054a1154b1484a5104e42ac57d8fb51bc214742fa852500ba3bfcb368ecc8a3b3ed479f93871bc10b4e0ad81cf058659246f18fb705a63f3c6f18d571aa60a4401c84d5251244e4855883f1086235441c88cd2a1a57fc22e85e50a2e1c94a6a910a85a73edc9448f6d00ba00e422486990522535c855883f1086149446a8839119a212c040845d252e097c13181270bea1c94120969d08e6145c089854711ea244c30285e91042037428e415b85860b4c24d81cf0072056c7e4943b108e43ccb2a84e700ce120488080452685573e4238825926651920adc2c3104a073c169815b2502115422282a5013a0aec5805557885207729dec453041200a2940c6011ed5126636e849885a70b0c412807b039e06ec7da8d511a9a13ac06282c1277a3f2c16982d1028e4a029dec0392876211c4998f2921e60a9431f86d509aa4c7435594072a7e0be435482f7263e18a4aab826aa5030b0416180392876210c466884710563ca41528067039e0274169966526963dac0ff8045277a025c243845d0bea59c49408efea77b35346a8825f2cee0bdc2a986dd1f9a4dce2e99388a503011404b90b9890e4a12412c1cf1f91147628e8f00839f073c24788250dbe37a49a088250dbe4a023d5c9630f5520960e78487295a0b0c0e7848f090e122485c8dd9007220940ab809904be4dcc9f182c1205e3dc4152902da05a50ea9b9c25f00ce00e47de82a52876211c8798f2905ee0b0406184ed1ec64c747df50b9839e588c85c533789a25a9a85cd0b9039e4a0e244848f1bb142e69a090b882b758540ad50b9858600e485c943b108e073c24492832cb63d8a941c489007250ec2e0960109d634f469c8067108e3ca41528487008a06ec06282c125060bdc268825f1f7e58f404b528391ca5492940d49d039d42e60e78489091e37a46dbd3411f7931869b9904e8a8b239447392830a89073e16181cf0dbe00e4b6348498b82239428082a521565b1427e41cf85865a6c0e78849217231843709663266e3f5a630c2c32d36073c4248db718c242e685c967d2d9a070c9de960d2502531614e8f64a17300e434c8de929ae20fc42188d510722334a62845d0e4a5b2485c53bd9bb637148279091258921260e782c310924ef46dbc291007236da9decc612d864cde2f0933698c30a442738073007202842e088e50a0217140d88551277a55da424c2c31092598c6305281a50213f2424c2c32d3637a41488699041a00e405090ab107e210c46a8839119a117439296af1f79073e161969b0072073cb6588492b9d5b3636c8f771f864a246f756cb9bd23dc4b64d2891f795ae61ba835c839f0b0c01c81cf2b9f0a446dbc0a10b822394b5c4c61acfa2a6e01c959509f9073eb4d82c3039e2126b0a8699007211547a3829129ae42ac2e088e51091073e1618f950d32083401c8455094a073c54d904715c63ef42678c6105de37a494b80a098c3133cae7913b02f236da0e7c699041a37a47a38fbd18c2073c267929723c95a6e9a082c300725a6c36f96c7854a50ec85585c111ca13f428096c58b3a52e2b4dc2c300725a6cb628fc32b2a51f2b62d69b0586598cb6056c38dc23f5ab60c0392d7f565482754f5809653d2b5ec07309ce12048bcd3e304b250da412c0452b85132e81d921685870b0c41291790586132c412c8251ca95aee29e832b02115a9e31f86a8904b0b0c41296a5899645e600b81a522f1455e2f09156ad470c9408355cf8066541404d82670a892db62228b6ca9eb0abca7a55a985461e243384d458592192c1008890904b0b0c4128e5d091e122436f95a9090e393427380731b0a325472f915d0c7e35147088601053e481aad4c48709da39346c28c9527c635141608f80a3db01ccae74c3ba12608f2412c2c323da397461d84d11cbe133c36f882511ca14042e285c71c9a398499bc1b1266d))))) (q (q (q (ReplayFast.packedGroup 6 0x343a604d03d09de0d3c1a6810f05aa3022607cc0f1a262be41758b029a270b941718b3a981f2bd458782f1162d30260258c09221e40f4277810f00aa0d341a197af0876303c2478c4d18a2310421097a4981f13bc087834d068610ecbca830b06122c2c5868b0f073e346c6078ca698130d341a197af08765e4c1a7844f096e008482c97b105160acc60482d52f66113c185830912fa25ec4bf8979073e0b9c1758c511a2600cca8257b39952347c6938c5309a656ec9e64c0989de043c0618cdd1a4e343c16086df18115ec602597ad861a0d3c1a183092f595ebe025834f06860c3418482af2f5b09e411b57ab9fe65992bd4c12d15255d6e246975aaf27412c0c89792af4f12349685793af263462bd1c4212f455e961638b0eaf2733ac2109793069a0d0c21d870b0e025e8e3d197a186160c24bcfcb1f16520ea459f4d0d98de099c686579d98ae099c67f579399d60d341a1843b2f263462bcdc2c715b55e4e210979b2f263412bcdd793069e0d341a183512f3609c457082672d8d5e6ebc6834f069a019cbcbc2d52f2d5e665708213163d5e5e5879795858e32cabc9c04d05665e02bc8c4ad0b555e3e30c823eaf1b1134026910eaf1714ec68a5789814605bcafc57878402086e01d821aaf0b010490c578391c6536abc0c30d0612185411f50fb8092063487d577f833a0c2c187816caefb3fdc4719596aeeb5dd42468d38a4ff0144184830f005a14ec084810b024e05bc93f577b899e4dfa82cd05918a6123468f5059891e4162bbcc7b50ba6206abbbc30b235d5dd69959773869e0d341a183512d8d435e01a90d6a4330c34187844f24312e9e033973897432e9c1d48ba0aee30c2c1848ab315620e7c55a576f832257e2bb6c6d918dd58f67f8963c801b00345cf5673819e0e5cb39573f82f65cfa2f7c5ef0c6d5dae39d8712aed30e7c0ea57678c2a4942896c83922595a86b50885ea48b4914a025765a9e238dabb1c1d300fd58d62a19634aec31854a79c4c524a144b60168327009e0174425808104be049c89694f2aebf064444c575d83225342badc05d01364e2c96852938b924a4ab93d72710854e060dd9380aeb34a1476852e181ae4b82babc5c929cd5d563bd85acae9f0e2cba75753a6563612ba8c38b02d95d3e0dd8168ae9b12347d0574b89164e1aba4c11511e15d1e0679672ae8b130ca99574383764d8c8d785bf031e456aba0d32b1ba15cfe3c485acae7b011c25095c2ae7712b49105739889a011c8875737894242faa35c03728d550a62519428ae6b011c250814701255cce72182ab1eb95cc64f1821313d5086e18a821aae5f00dc01a8ed89fdb05f418a8fed01490a5e14b9384acfb59f47b5572d8f4e16e2669ccd319a20d72b95c4891f7d5ca6251918ca6b713ac9ad5727919a117ab27d64f1ca95c962b98098ae47546404c56efadde504ab90c0cf02115c7e0b6816703160e6a82fc31f29993ffe7ff966487930f240b547038e06417ab8ed41b01415c6e0bc8cd6ae33193c456571780ae4b42b70c497215252ac0de92e2a7d70f840844f25830605e479243c7878e05b2920c4cf27d5095e9f9825706b91516267803911ca238c47385c1119620e4920854508ba116c88587250a4e191a801c4db2dc109161b7805723b602d412290028f4b1e940b3571589825bcaaccc86702691a6e2ea9598886b413c26795d3086a1a6c8855713836e0d72b88ccab195a1c4ab84c0390142210c466845d107e23547fb90ab2e12595ab6fcff711aa5c22b17c64b2c5d526e89c80392dbe526a854c5d109b642a2801c1110806400ab87c7850b595c3606781870205231e463868eae1705445d95709adda5bfab83c1510205437686e845cae0b3fdc8ed5703906a212aa60c4d709ba1744a605701837a24eab7fd1ff28e24d547fe8249121241bc09d56fd881e1b2ab7dc4a30a1d5be60c7904cac5f00e4b1756f786120c3411b56f5833a4d52a89c4a32a255bce25194ccade3565cb77d09128595bb67fe869f23fd23b60b580d70e25056e415815a80df013cb41801f00de23b2b75c5d10a255ba6039849729555b9e1c596e5837655a2b71c5d12dc3125c28556b986125ae2b6fc0a10b82239441f8ff709a64b548f181c928d95b763e2907aadb71e9c48087d10fae2d9ab6cd5c91995473e0c391ceab574cdc49988e92b555b5e6f696d589163f02b69c6011ee9430e8fb90c323dd5b460d491b4a6eb4dd433856cf8142211c87996cd8f02414ab65c19d02d1006600f801901254c5639d9314ad93408c2d5448380da120ab63cc6918ca0d72b62c74b0d9958eeb1d95aaad87008c00c810a923f59ac48f56b78f022deab57c4ad0b49473e06791cead271804b499020ad4f0c94971569b82fa029296ad13910824b52b3ec4891ec559c63a4874b103959b6ae48efeacaf134cb05537580724dd2a9ac4e5103e206c3ae87b725c611fca9a848083f307e40fe5655a5c652aa0fcc11b03f1594e1d88af6ac9318fc369866cac7b18fc369866aa75b1e9c9d6562f89b258361678fdd9fba0282b00c0a1108e20fc4158ff724e24d1a900c76924015006a0084fcab73053489654478306511aa86c597115953560ce82c126f14eb631286ae81670b040ce80b2a1db12dc25985109e9f054c29e858c9aaf05e43c08f4e8d4b1d0c3a286a49aa7) (q (ReplayFast.packedGroup 6 0xac41f545a987d2170447284f307e21a1c9f18d388b4b196c1d3839d07e213cc2d287c30f2e1b8c34c830b06122cc45928b1716f61d9c391878b12ae25949f887b516f916966758ca509e60fa42e088e52a4a134c422887307e235bc65985cd085205e470f91dc89e71b846b786d91ad21b441f8865109e613348be44f387d217044728ceb09e617249be865b074e0fc437087970b4a121c3688ca9069e0d0c2d48c0f0562204417582f304e62b6a408c3a707e21b4465484870cb61b843cb85a50b52303c158834f06862c3c174827315c116a632887970da20f6c5eb8c450ffe1b2a2d2c39d06160c241f68ac715662ac455e87230ece20443c58ac512ba252489744f3994a05e467543e9994a0e9c65483e887e30e9c6548ceb05fe0b0427983f10ef632742e69679112a3ca46a1888b11d232aca9284a9095616a42d2922102de05d42928c832bd631e2655cceb19520b0464e9679112a17041d383e981464b140b7971b05620fa264ec3a707e21e5c3bd84f3195233ac17f8c9f0b9205e4aa188450b82408c47285a9095254921f8cca5074e32a41858309193a028c962816f07e20ac4b8d4c9d89e60e9c1608ca919d60c2c18488470b823ca441588e505f210741f582b11a0a488425595248d0f11a4bba904e89e732a467582ff09e6327447285c12a863252279cceb0dc21b441a783a7069a0b541608ca905fe12ac26784f31ade1e5c64a8d392a86113c0398847221e21f4415802b24421a1c6828d23009e5b6264ec6e11ade33ac65482ff192a550c42383a70f2e33ac2e484fb0da20d3c1a682d5195221f4bba844f00e6443c01586872682516a343c34f069a0b5c328834306a2131457b97390d1a3414b6385f504ce4e1233bd37105e90e9e1a68343087633ac17f834f196e0adc68c8421074e19dc34382d52f422c3c3408b3b05d22b84114921904f12ce61638cb88d0f0d341a1843b069e5e84a1b868b259519de6758421061646bc1a7834d05aa5e9465543a799d6346421082ff196e0adc1a6834308760d3c1d38cdd2f2d0e9e2348ceb1a32108417f8cb7056e08341a6834308760c2c184897f2f422c7c59486870cee1a043458b3916761c9c67f83a70db20bfc67d921f193933ee65480a3107e210c46a883919f533fe243892720b133ee36c865b19f6212cb5695d299f7487cbb64cdd99d610844bf961e99af015ca754cb79a3233ac654834d068610ec2108af899530a44652c2ff1929313e2e4803d281214b4254942095ef014c158978095bf123ca4d4711891231fa17fcadf2f0a5e4c27782ff0e222bdc66b8cdd19c6328c267925b1fee40f44718cf10dbe57ca57bd76f15ed30e6267943095ef30e4264834f069a13bcbc98adf05fe1c4416a834308762bdc1638ca50566313a57bd03d15ee33ea61cc4ef2f262b7c17f87112f0a010461c88df19fe133c65b8d271a1e32a436f82a308420b1cbbf954699ff34fc6558cc18dbe134cadd9524996f0c3418484cf198232dc65386df2be6239447490d11e52401ca6785f52d653306267925b1fee238caf98cbf8dbe358261cccfd19fe342c652848900c65dc246fc0410e1e1c041868309055e5e3a388c04106860c2c18480672222443c8b380ab096e25f44bd91432d1625fc1cf8711021e33f4a918d0e8e2340f49f38cfa85ff2b7c020834d06860c2c18482ff0e22019c88793e712fa25ec21d897f073e3462388cceb069e0d3416a82ff068630e421d8711058e2c3c2108d188e230d341a182ff2f262b7c46f8c3908761324bc280410e1e1c2c380830d0e220c241879711194e12242108c4f12fe5e8459a80290d0e022cbcc8b38989f01040554c3995be302602093e691bf0d3c1a688df19520b54163976f19ba0d341a1843b1a1e2bde2108b0e91bf3374020834d0686019c88793e70876343c28dc42112fd0bfe1068adf2f0a0104bc982ff1a4e347c32284cf0a3632a403391112602459a28dc28d04020b1cbbf806301750bfe146820109de0bfc224803f021e2bdc61c8d3f196e018c244925b058e2134427888b1196004c46c922108b6117428d94710c9e193439288df022a59aa57bc6df18fe3e0424482c719552b7ebc984ef18122b7c57b82b5197e313c6298c6b021e1b7c62082c71f0132febc98c0915be2bdc15a84ef197e33f4685848f021e516265fd79318122b7c57b82b505160d0c1a782711a46080413384ef069e0d34247810f2d1a0b54bcd8cb695ef2b7c1a1834f181209c4bc9870f0e021c441848cbf189e314c1468ad915ee084c580862127ce012462385410a5a2bf265fcadf06860d3c60482712f2632fc67e848f1a3633046859459994a5164bb8c6df058e4f2a68dc19107d132fe133828d15b131462478c7e95bf3464bc98c0918a20d0c1a7827106160c2465f842119ae099c56e839f15bd32febc98c0918a20d341a1843b069e09c41858309163e2ca457083a704ce5dc466b8cfd091e06347758cbe98a30d341a1843b069e09c43878701061231346278c510536108457c97992f422ce434386209a2710844f343e9869a0d0c185830907d20fc43cb844299830d0c1a78c0904e25e4c277830d06a20c3c0878cdd1a4e33f462986df053e099c01889c72a0a347c039802900920574660812d170d30261a683432f5e10ecbc9870b0e0240f46048cdd2f46) (ReplayFast.packedGroup 6 0xc7c8458e91228a250c7ba914d1c5e25547c38f70a29b56cca288edf1dd6370a8a2d08b1d223e047ae8d57090e24947b5937d2812239476f85c1285a56cc717508b9f023d746ab8487124a0c7c8458f6b28125bc476f95331c5d422e0e184e9063e250c7ba84290b96174428886e51ee21e044aa91451c5d3e066ab849d1aae3dac243892526fa239c41c88e50b82124c2508f631b864ea402e92d11c5e4e5c76f4d57a0be3dac4928d571c5e3e04ae38f709f033e046ab8e2f20be3dac492908b1eea1b84888d52511ca1704654508b8ca213a418f87b50dc61e5c36586c70d1a09648dd90649f03355c717817920be3dac2e484e9124a3d5484584212292550c7b88847108a17043288f2910e623940ee84ff26fa049c36886e11eea1ed436582c105ea097c03e80991b85355e82f8f6b0b92070c18f91110ca2355c7aa8421243e25fc4c38f810881355e82f91111ed6249418f8d5727ce3dd400a8049009a010437094ab1dbe3d749419292a293172436f952511ca350c86891f49f031ed432884e90dc61b1c3658259063e202c3468f8120c944467b585c9124a3dc436f94cb2a4a17d4add8fe51d22043c7ae4d57856a1e5ca244955854a550c423884521e6408c90b84ad1aad24964aa89251d22134c7b5831f2222564478c5111863e249474884d31ed613647b98955077e3dd426b8f63089e12ac24c92d91ee10efe2eb83be89330a4c16392172c66126282cc429246925564928e9109ae3d8c26984971ed52496492807320b2255408794af1eb92556492831f092e16c681f94270b62521a492cf63124a133c7b5911120b22554a288dc292ab13547b984cf1ed61b9c7ba8f190b963dc43c084290da20c7c4aa8e2f0ba2451659b8b69088253741ef80ac924b3d8c26a8f73099e3dac88886e71eea1b4482c8f7109560c7c95e8dc32b22121c1498781229219b424e8e2f124a3d74a9388cd0066583c22d51119ec6133c7b585d1099e3dac266831f0a21416626691591ec6133c26a8f6b1ee63e1e372831f1c713e06227831f25b1351e37285109a8b1b6426884fe9a7f00b40524d2980ce55922f8c2550be218e2693c28d1a89348608894e12941347e18c93b504d530ae1b280e3063930563a285e5276d304660a8d1f18221f546154d1f8fa61fac6104c158fce1f943e68c14823b013c193823e8237046c08e80c09a371f1459f4d0fadb62daa2f9c6530be534362ba94449a171844aec4cff8db240649c9850099f7030c20b80c099e333c4b028e2299e305d40bc8e1099c7011411d83772cee45a40694cdd8ba2553a669c48d2ef533462619592997f13a48a64cb98b96555a65bc4e10a2132ae5768ae105d62b6a654c2912a85329605d8d20993b4f0cae94c9b8b820a64051816f2689320e03984e7090131e63129464981f099c6074b39869e0d0c13c8b3898d751f436c88e52c16222c62bc005201d314e26991da989b02ec185830f04e1311e274917c988b0d3c1a1827916723252607c057287e3b125ebc279061a0c24027823c96730c34184804b056608da598d39322792c6e0cb94d0962b123ca3e939324051ad6148962e8d0f099c81745a9861a0c3c227953688ef0104264914487d3131c17f43a796562c841cf8b3485ff06248b34271835205b20adcf8705ed02ee277834f069a0d0c1a883a70176043c0ad8cf11a4e11345d38c6b05fe443c02980511a1609c4669815d04ce5ea217fc3a702b602ec277810f1a4e2e9c6358cf1194a01540398d3f091a4e1c93f8cd082b70e9c27780bb021e1b7c0ad82ff174e33f4b0f844f1a3e0fa42e088e50d0d0fa665282a52f110bfe65282a5074e13bc05d810f06120c3c17f88e50b82028c8fb9139014205bc6238c53005614ec08542ff89de056c65286df074e02ec08782ff28fa140482784fd08ee0fa487a8ce287d3133425582a5089e01cc9f1910f058200ac05094b9108e43cc794866b2a7e0be417b871f0b520fa458a86b509792c56185830916622c945b9839f063224d4279c91d11410fa618583090d721b0c5988b2516fa0e7c1f442ff85fe13bc65282a50dbe0e9c05d810f090e13cc227807327c6139c240910f0582189401580a1108e3ca449982f7266e16a435c8b0328b6014c15d45a99a1a014c69444f39a721b7c34380ba82b71b7c65292c50b822394279815b099e4f3427f85c91899056e0ad80bb09e64f8c1a1820d069e09c465292c5108620e44238f29006e0a9436f8ce32f3a315c17e842909d6351c2e980c315ce0154bb145a585762b62279c3a709de02ec0878ba71a45056e65292c502b6211a05dccb3058e02ea1f8c8e511c617047fb918481770e9c17f80bb05260a4464d40bb874e32fc17f83a7069e0d3416a8af50576083415e839d06122c2c58b80bb07e21f0c2798b13101a201c58c8b1b0e2e0d9c9e0889f128e1d52279c5c90b490fc605d85a5112a17041a7834d05aa0d0c2218b0f09e60fc22d2c8931fee22542e082ff18fa461465144f385fe10a40e880a3193d0fc61d384f3085233c41f88ca289e70e9c6ba8cbb07e3134cadd84fe81770be41d382ff19d6358464a8cb30c8a134c7ee95bb000a000427f81cb01750fa6a4c8318874f0c2465483a707e213cc2d283e9108e3ca42d4895d05ee2c5c57a8b0b0cfa0ac458a82131a0925761648b389023))) (q (ReplayFast.packedGroup 6 0x1274a66544f89ba142aa26c4c32b2151262608d46a88b5b7c41f543f813202540358146a86313746854c3f8ece30fc3c5432f86ee0cba859cfd72da63eb2748c24d1d21300e184837706b90eae1db83ab180530c625c8778983b1c74602d0b3225d0e861d083b3075a301260ccc1f183230c460e50118062099c808542184ce039aa0ccf7d253318040734f4f8bc24a6224fc4bf093d307e3d38c1e9a8f137c6a3475b8eb63d3a8f6c4e323d9505636f9696a80f013cb5d54038dbe598a941d2832c514f0e0f0968aa41f063490750f789b243da306c28d2a7517ce30685f2a65b033c9964c2b8e5230aa9dfc0392e5d4ede0349666a76b13acb0c4ce78176339a6aacc4d1aa94c262fe94c28007000c98452138526484a9cac7730979405eaa786b70b71303e92d9017181d431626390c4863f133c18f913ca6bb06ec65f51f380a2053429d91f2a6a73fdc46a96fea17f126c85f534d833a4eaa9a2c4d300ae4e54a40410d80c61ed427486cb0d8e0b04312810ca66f176466841af9f2a06bc0d5529988724a62980c6d3266d3e4e2258f928cbf48c442385c10a4a43cc472865e9ff700040028ffaa5271224b844c6180721224630527f9f2a4d34b9a52758062099c041523f89925d9a2f9c2090c6217ca607cc0f04ce0a34243935d270948d60198839119a48fc7624159899e12340ac522385661a42871c4df21c547ae85082d4a37b112c019848b08b6117480993530a4e14ac32388e0a30318fca0344a780a2129a685c4bf1a15451626c92da893f127c286510b85325832857c04724e9417e3c087891f21410615294c49f0f005c91141e7a3ae019c0f34f759f521b747d64f73806e02827b8d4d9107d3daeb4a823a9ec71af420c87c09ebb005c00e80949eab33ec16b4f198816105c0fd4edf98623064619cc311865307e60f8c1918623b7a60fc7cd0faa1f1c60f4c338fc230ca618c7e70fa230c276fc7cd0f8a306a618c7dd18613a4620b8cb09c5f0df47e24dc380725c9c0524677858e19dca7544a7893a129a6abc19929a1342e24e951a894f14ec25345e78bce22ba684c5f51a21341e27486cf0d921ed43784d058bd64922492c2cd05f122c615282c72c01147e32a84b900da569c685851f08fd0e3e22684bc871b113cade431f8db23fdc4719524862f3fdc80c40e7862e3d740738f6b093a417a073c0e71c5e0c7c6e18d571ee60e34748838f11ca17048f2816f11310e3e6ab8f73116251f21c6c02d2732535a18fc3171eba128418f83171eba011c23091d91162039c7178d091a0a14ec76f940b071a0e3c92592a691630c5c7ae8d57090e417c7b588b11b86039c717892505323dc424383171eba355c7b9932b1d22341c2718f63227a21342e092f728163b7a683c4871a12341498c492581ce38bc49280a32a864512492c0e71c5e121c82f8f6b062e3d746ab8f730c96249441f8ff71162370c9958e91059e46047ee4d03859225ae1488ca9085246f22d8cf2905f10c5e0738e2f1aae3dcc18f896b090e0c5ca0a8f6b0b621ad4748496b92d63dac0738e2f0072355c7b9864b124a0c7c6818d07250a3b7c9d08f19274e20fc4218839119a533424b84a31ec6442c6e1496b81ce38bc01c8925250a3b7c9d090af1e3122c618f8487091a3d8ca579215002a01dc92e84628f5b19f4287438f8b82239441f88d51fee355c7b984eb09ba138c7488f6b1ec65bb499e438d8bea1ce476f80e71c5e502c2e088e5108e43cc41f8d571ee60c7c7b8861b0c7e17aca6692151ed63d8c36994db08964efc7c94317890e0c7c7c340e781ce5d7c0738925063e3a440c880a922ce534400b8dc31ee205ac02b838b202908160cc904081cf0c7ca998f5501ce3a442758d57025f0a040dd91af00e258ac06241298c7e1b548e640e7863e04a446591eb01560a2c054888b0112039c76f81811aae3dcc4928d031a0e0b3c3258283050a0014005800f040a080c1c5838f071a02dc428818902da21cc78c801d025e370c91a95db025a067c18b831301d222c429486f8825f3b7c09780e9024e5062097c5252c1e486c7ae41299aae3dcc492884d059e44f4a2680b681cf067476f81811aae3dcc492831f1a06341c167864b0172213442880891116232c43981a91e3258847ba91eb01560a2c1428283071e0e34002800b001e080c073812f025222c42e9896b0f5a543c3688cd10db23daa073d76901cd48d609697692bb547ae76f804d00823d746e1960f23d54516a018f18a11746fc4b191609aaf355c78c92351c5e500c845844d246a38bc8a2831f243e194415d95d0a11748d47178d571e324e847ae831f1dbe583ca0592851086422c466934123d6370a91ad1451aae3c64492831f208602a48b3904b1dbe00546e18f5d273a583c748805723d623247fb94eaa3d70c7c93594c9090e53347b551858bb647aa8a6c14d0d3545162748d571e3205bc18f914d031238bc148914501463dac42389430a2243cc7ba86d10dca5b347b8514589d2355c78c9145063e249404e8291014620fc7fb91850b8e3dd449f893d033a513a8c2caff097a194415d514d9aae175478c5145863e113c010844d1ec64e747ae8e91211645142ea94d8a28b0c7c41f88c927fe49ac71790431dbd422e24395912cf93e1ea66967c9f0356ec27e4d579f023d746ab848709d2) (q (ReplayFast.packedGroup 6 0x417407f840102b91c6620787f908851266bc08e0a880308d4ab18749061250fc217893681ff5e547ae40ed89d65d8a046c0ed0af203b4672820d01fe14940468f5d07aa0f5c1e183d9073a0de40938499080205742b985610386079421b831110e21c645998ad716be0ffc37ac117034221b443588f3116a151c37a97388e3316845b08acf15fe2d6c5968b670e32199c1ff8747022e0c0c3b3977b07225a2c45b8243118222a430283710bca2b9c1288b6290e32afc5568ac7158a2af433387db1e1e119473144019eba0f5c1ea80ed19ca126407f83c307b20e741bc86972d16055c0b4840d08861f0c6788abf155a2b1c56287190cce100234bc0452ee9126602580a68667191424c41d98962103420785c281db03b4078d4d11eb903b67ae83d707aa0f6457e979306f207640ae8f5d07ae0f545d1966701da03c41ec978906662d647058ac68667199c332878106665da461385a317790cce2178e291c2e05d455f41d983b23d72076cf5d01da07660f8978881db03c4bc9808d1eba0f541eb83c307b210741bc812706220574b338333174638947228e13121e00f42968175175a03b434b88590b8a21c4b6581d897470104053490f9c4a3914709852d02ea2e62232c035258d03c67ae83d707860de448781f108ca03c40ae44659eba0f641eb83d515fa243c0f89793011a11940a88ba3158e2afca34961e974705e40bf82a51da52bf65838aad0b462bf2487d7891eb91a5e5d88ba3175e2eacac1890f0d2d5e5621b893686670de4398815106661d247ae83d506125b4449b842f2ced5e4e7ae83d707b215f4564578f898602babc4c3d707b22b225accb5916e2115c5a75783ac9e390abc0cf2d02e23bc2bbac26d2db10236bba830906f23d741ec83c307ae0f54046968b29da05a42068cb10b715deebbd8acf07fe2cb2bbdcb6916ce2cb45b587170f8a30fabbacf5d07860f5cb888f5d07b20f5434783792ed15b4602291ad0129577e1e196d11eba0de40ae94d187865d1a5a9c1791d9d02367ae83d907aa0f5c1bc808d0d1e0d4cbb48ac996a6577a046cac91eba0f541eb8379011a0f0c67280ff250e05740f2816495933d741ea83d706a60de41ec868f29a2023432d83c3073a055c22190cd0f860544bba96d906661c546788401958e2acc5648401187d5dd602280e719e22aac55f82111559382e70e81751c155dc625984bb0d295d8e03880c0a9cb53b42df52c782fe502c96380ec811b5394046822d04e953967ae83d907aa1a3c1a983792ed25d8c672873d01fe09b40ae8577124e5394b6f85210a815db601c902aa9cb53b434786950a1a1944a72502ba9ae0a4481557639eba0f541eb837907b21a3c1a997692ec6577abb4c1f11026110abb1cf5d07b20f54347835306f25d8c221881316a55d8e7ae83d903e22d4ab6fc4b3049d3d761bc8f5d06a65b7c21d574d931a25e41748974ae730ffc1c8572f880e55ba483c9070b9d548625b9520ae375ae4a274bab97561f6c5d75679844e09cab35c7cf2e5d598e4b291beac3f199c7d44f5dacd61034b45961f1eba05a40f584410ba65ae27aed66b081a5a2cb0f971b03d603e4b3c9519008a5d34b3197391eba15ac2de574dae3607ac2e98440ae73089c0554f5d9eba05b2b9ac0a905795cbe3a9972792c646fab8dd61f2cd65c46206816897971b541648bcaab6f08243894891a426002c4484b5382de2d4cadb56b9896216fab35c379087659acb5c52fd85aa4bf416b477f80ee13943bf57098fb62f025ddc7d917755bb6943816cacf30de4b3c56dfac3e07940f58168adb3081c11d40f181e205aa885c4d90c7e442ab69cee902fe38dab68c1e502d15b360bf8ef0ad773d740b5461d9b0a123c72a4483890611fc272861cad2f1d243a5881491131e144448f8c97772f0c3f28bbaac534a0cb14974d1f315a56226968d8cf21862b45c74b081e5ae2b43c40b0e9a0964b5c567983d603e40ae566b8df605341985667a1d60572b31c0f9033558a69418dd0a5ab00b496a561f88120de4b0f843a96a7168c2d08b52ac431a4c30c561f83ca07ac826837908120cc437e839aabbf56dc55e859d157156de5638b590b3e2da205fc071017d23be1b888ee81fb03f4adb424f849e577ab0cd4d91069433e86785b8a70b055c2508098a3a701b40ab91d2905308044149384a8af055c036849b28ad583e35e82d68d83170c35d86c10832175c3e0560d9fee4bcc05a55e7a8e2150c9164159899e00cc245805d2482056447288e311ce232c46a883908b65014041852702260dbcaf38546a57300cc95c9138a3334ea40bc9198ac0b134cb00d5bb11f95536445934f00230b24008934a823713b40338f950126025467d811b2a9957ae2ce8458865f089c19755df849600a2aecc7591589574638c87548d431a843e684050eaa258c3d745ef8dd2400a1c7c4e3295e124c1c780770bde4852adec3970ef1569e26095deaacb1cf411f501f89da407aaabc49d0a1d467e2e4919f26f9551e3dc84170b7d54ee25194b6aa6f5a1c7a3551b8426039a607d5271e9521fe0188c0e852f0a5c43f9006a99f130cb79535fa7564f3c0de952326bd5116af092d3288a44eaa62d35527264902a61c1ad036659daa50c651293713a49535499973e5e0aa40c40d0879516e0bf90d6a8b31754b685451897e) (ReplayFast.packedGroup 6 0x2ff61678037052a3f725fcc02b1797128cb754bc3991e5e146984bbb8a4a43aa498cbb7097e127426e802b12612d763da8b398ba6440a599c5750ade207a596c4dd0a1d2c661a7834304f259ea4aec4c32df51c3e02b8b2c8e17307c76f8c22861b07a4060402b80560a34073870b061a2ce4015829119290c36385802b05160d3c1a1827906191c2e015828b189a0a446a694ff19290c363878701061a0c2411b823900a61862338c5951f2500aebbb802a85bb00b45e580a0805700ac16e4491a2723fc4804402b8056440216ec491176e00ac368834f069a0d0c1a8870b05ba1ba46b48cb32d8e358416684d92406015ca96884d10a62d742e090d11e520be489c8c951666012c2fa96f70ce2405415783a31a310b76385802b176e2eec284834f069a0b74368870106860d446b48cb32d8e425c6b7895d00ae192c5898b190f9e543a5ddccb30e163194385805700561b446b486eb184e2d744938c452c5e348a385cbb72a161c2c0158d69196634e4586c0e716171834415885322791c2e248834f069a00ac16e8343008a2eecb7b867d178635a4659967b1a320b34585870b270a10ea585c30b06122c2c1cf8b0c8e171c2c380830b06122fd45fc83a90f462ff25e1c49117760114b7b867d0bea1b441578cb31ac22f0c64a4491976e00ac368834f0686097c88082792a1635a465984911a71309e16684d92a592f2e42092808d4b123ca83400d89a218fc490892d0d4a24ac44d8ff7059a43dc80c82f92a7e0fec00695610ed2534a5ddc0452d052aa62f2870592322414303431780c60c5a30dc921204e1832248c06309ae0b34a96402b97763584382802b0da20d3c1a182790922186c6a648dfa00e434ca75461b8176186c025938d2cf5186e632870f0e022d7430d80e715d200c430095051a4648bc69c449191be00ac26186e706860d3c38282790e1e1c0469c8aa92a462d7430d80e715d2180469184911fc92aa638587011551237e37387050056237c6324b63a422039a46fc4c30e161c0446f95231551237e38787010c36039c90895af1a451c165db87050056137c37286e716c6237cbc28d391ac22ef637a80e691bf1c0438588df15531e741a1834d087a35bc5548d188e0b00ac5de8d4d0e0a32ca5b1cb63093d1c161a187010dce425ca7f94a90dca010493c93fb0e0a019c9e186bd1aea443c4bf8bc793262efe3e8898e977b02ecb528cb295773fcca2e402b976e2ef437386e500561b446b08abb178e097c6168bcb058e0bdc44a88930b82222c7fb8bbe978f1b4401586e50dce2ef455d8d61061a0c245e38045047a17d46138c2d993e31dc63e977f20b1309e5e18bcb997625546514bc781ce1b4401586e5177a3584380870f0c364f4c64a8cb31a4618045e14abb9ac21c3c3808abb04be2f1c30d93d31ade3254613884721e62f2a613d43b1ee600e467e4bcb81ce4cec6914abb9ac22aec64a8c27197633540bf8bca984f32cc6658781006a44dc4584abb8e161c041a6834306120c3c0218149020605bc0ca879b087a2aec5e58c9f155232125e5c2c729f92f1e02294312cf52ef637386e5177a35825e1d007124224ac7fb9027228e2efe7fd943a977b5dcc64a91e1108e43cc32292171add00ae0158bbb8dca2ede6268d4c974f22542d2c88b244100ae27686d11ac200ac08785a5174e45c465245a586860d3c13c810f06160c246328c951a9a348c01691390c8a170488e88e50ef64f3469c85a900a601445ae82bb01ce332c8158bc7062a10741f58d1880570d3c1a18bb700562eec13c967b0b492eee0158bb70e020d0c37390970da2019ca80910f0d7a25dc4c9898f057659ec6b78c951a46097c3e8976c8057358401586e70da235bcb678c94976f0d0c1a78ba704f22edc02985a4976f2e9c6b08bbb0c8a2eda5ddc343069e09e41868309047a16965ae85a4976f2e9c36885f518ca4ddc64a4b63894653fc387870127a6486c30d822b2e491c1637392790e0252a4a7f834327861c141a8834d061e0104033950127e61c2c3cd941d1ade33ac3c0842914712d7e0cb904a96bb5084bb94b3380965a0a596cff728b92c9e26988b095af00b4b054acf964e0e7c5994abb9976329c554c4232f411bd616397ab24b50ffe2018111114d03fe2e385cb1e5503c67ae83d716c6577a046cf5d01e202342b09788811b02340a695631eba07940e180f101fe0f541eb83c307b20e7437a8ac7158a2acc5558abb15522ab438b874106e20c0c08b83ff0eae0b844a28aaf114e5a1c1238ac08deb1bd459685a116651bd637a8acf0b422b5a37ac3ff0dea2d7c3b39739116e25245ae8b6716d22b9c1b887170ead2d761ff86f515ca2d745af8371175f1f6c3ac4b639eba0f5c1ec80f1175e02345b18bb7046a08bc04a4bb985262f2a5dbcf5d07ae0f0c00e816a97631134229861e88bf00e4863845e975f15dc5644bad88a211342a04ba397462ee45dd8bb697472e8c5e187df177d2eae61885b897471f94b844b63811a0de40a8905c96b721c486686eb0de2137c3674b598ef24452078c0f11eba0234a68956295fb426422140f183e23d741eb83c306f203c40ae857d2d75243eb148ae291e71f1457948c1889a12cc3498620915345a461648718816110a435c8b321c910066ab90f1088903fe7ae83c32e8e02342c08f5d06f2)))) (q (q (ReplayFast.packedGroup 6 0x4df4a3184cd09a2393472f85510f7616e42e986e11cc130b66168e4d0c3a11646c286151c8617d486e8e0100661174a6088c897d3393426a8e431b0a00cc5f485430ba24e0286ec4e10982437471c4c2d89824374616461da1ba11646c286151c86187424584c1185a393286ec4591b0a013c30a8e4321ba121c30e848b0dca393490a925d2343033c8fc50dd8bea18547218459276e398486e93a10b96388a86ec6151c8611646c280330bea4e8471186d1276e398486e84290cf2326464a95490a6a53a4b3991a0aa9317d430a8e4308b2361401993a11c461b449db8e6121ba10a433c95592343398471b84410f0a468460950dd9c8639542e690dca76f1b446c280330dd21b8c72a861d1cbe134448848a998964fda2f4d2031cbd116664c8c950c26208c9a092b51c9a5e0422c85d522ba4af472a8e01099e17a42e38e611152043472f8cffa27a4e4ca3e48a9899e1b4437184fd1662397a2f4d2bd1c02018c2f484e919fe397a2f4d2bd1c025524a364459992a3264bc0882329d2184c95a86151c86388c22c8e550982128c2e884dd237239842e58a41097911669a08e4d0bea4cac7008e2302a2013c64c8c952b2e172447288e3298a232c7fb88d5033a11647fe947123fe033cab485250582150c31281090bd20e649db822f11520d72bc2c06d09364b9abc0c61526825c54bc1577f881a16fa764c30f01ae53a2704cec902f63822bbed6e320ca1b1abbdce551dfe4b247d0524589d21b1a5f8c2c71d4d2fb61508f9097d339346c292451c852f9e5f38aff0fa61f945f84be797d22fb43e78be6aeef2c0c56c82e915e942861a9863921415dd614892b8a05b04249f5955a984f1b541528c27059a00048164ceb8d0220043d048dd870633aa19dc5e51236237419d8908aee710340f0843aaedb038cb7b576986fa433260ec37301be3072b9cc41d0da20bcc6555725855e43c2006c6d5001a5922764cec91c120604703571d8ee21e8a8cdcf811d01280e50287dd140538268cd81791c11466e7648e1a81a701a40694e0589d63812642c299233650ea430c40d08160312298c517190a21842985709900a342219cc11306712e9e3228ba6adf7201c846432f87c60cbaabec37d087952460f59176a8970df421d53d586ea0f5421d4c2f825a5242379d44b0145151e1b987cf022655f442f8867185e25442a386f30ea9301638e87cf180923de97184848a971cbc68443418e8e0d0447b854aa72b4e549ea52fba5f6031ab7bc3652af15bae07280e11339347e39382131a3d53864a39160a10f0444a70494d86ea0f5421e46098fb21984ac09087129a244c2968608827b04f407856e38d8e09643654691898a185434856cfa68238fa704c17502f63822b65c4c508c15aee2f8863908a600a2b59c19d1c4639542e4934526823612a5cc6df0f02171ca5c56998b965c3a991d203059a1364991568ba1be3b12458c2a5058e22c47f9c645000a00041418ff329d55446796915d82ae177c2518c5b013206a4819851300565a2c8b490af02ae06a4b4584a302ae177c7c38513035207ec0fa80992066316c015916922ba062cb8f843d0e121bf4407951097c70a441498e5c97bf2f7c5f1568b8bbe07ec20784dd0b7d316e3a78c5aa9df1e5c19382b129dd33ae1268ceaad0f00e4a1d566983fe5acaadbc7910f32497c30a85372b6e0472b33c4d32e3952e6a5c9090acb3126c3189508a837506c962562f8d6e2062848d43b212223f25f9c2c7205d11f63a7874d08f92fbe072831a97c30e0c1c2858a8ceb19d434284bc97bf2fbc5f087c517bd2fbe3e887cb17dd2f8e5f98be30fba2fc29f5d3eb020958960cc951eac3f0dd41be823cabbf0804179901cab9f12ec25982b52b4b542c34955838dfa1862ab0d6990ea95576a8582b12ee10476158811caa570d9c60e55198f1a1e4c88a550b8f221e6488a5507919e408c46890f303021e242d58669895a19a27c0c6df09a63e025d3cba705ed534e39b8330a9a3099c0188f72a8d31324a995463899e12349be543181f25462a0ec3f711854a7e2f9929f0e254fce269977d01694f4e31f84d305320b3c7ee800500022aec9a353c3854a4024490892b1fee451c80c8001287535062e08d409937033c64d5377853e099c7ae50c1891a430299dc05709a600cc24795a4886b123c46a8434a58f122446488cd29b2239c2e29240a4f3137425e522f893a249a8becac305e22ad28b8c48f00ae48d4427945ca037130480d50d380ee18cc24050c78dca1b2a84cc4a120d713acb12505da8fa5a74ae950598b2a46027fdd5cf29ad056e0ad860c9a4f122426886d9007e11243068d27111a20ac46688e908b6164c27c4f7380ae3b1486f90189ebb1b54a95492d859a1b7c490892b21e60034496889b11d243dc17c87d729b53b7e32291cc98af0a4462b94d69cc71e443894e1389d21b8c8be4e0b95562b0c1798ab49aeb0c041fc900519c934660e688c2867f073407087dd11860cfc8434d098702425a67ec327009e5962675c4172cd1339639183b1063133561f2907499771fd41ec843c994f1cc4aae4ca587b2201421e4ca3a8c603c264fc7251856181c48988a0990b044c09b45498226145c071854920d604da63ec28f27d931de2928d08988b122ca5d4c2d89b65b8a611c0fb02b9238631f84d911c1) (q (ReplayFast.packedGroup 6 0xab42d58e291ada11347998cf901764a146ea8ed68b573f341568085017611346f88e49194216ac6ea8e169be311347d696ef1f99344e14482ad1a263e426eac01b004a05440c79673257e4452689c4411a2536ee013801b00420094aa947bd8e72260a2d5ce291872396a144c0851cc21ef42d581bb05111ef65d08ec105161ef4a2f883f1fee16ac9aa819d051131d625b964a981f11340428e49055a05e47994b63a4d23aa231dc6d92c150946128863a8d3b262c34e8992943b1cdc11e45ab855a03747a54447810a398206ecf91055a31d2042c5ab1f9a0ab40428dd50966006c055954b015102165b18a1d0f7a0ab4223844f1bbe0a2c15982b51f22108479e8dbb181e3c7402e80330916099c18a8201042e21dc43e88211076234404280dd08b5377e259801b01553756259801b01562d8c50e82b304ea2734a108dec96c72d8c15684b3003602ac054954b12fd2d8e5b184b31baa548c7c84dd5855a10847a54b63943a1ef42278ded1f822d8c7eb4a1d803653fc50e8f9127ce0abc22684452166262250ec2ad1e9652a415694ff2a96146a1d4ca0b07522872607cc0f1dad370e84389508b570ab42d58f4a98eb110428d45ab8b5613bc63a86f09aef1d341ab835b0e9644826b8c4b3003602ac1ed80a898eb0ab463a801b27cd16ae2d5898c9adb0ab4226844f1e7a122479945ab8dbe3f5c2d582ad1e9516ae15680bb0db216acae78c758882146c7c845ab897612dc2d54c738db257ca5f4c48909ae00e422d90ab2802232417287a8974b122426b944527fd2e862278fc0919f097c09380908b5740a46bb42ad855a006c01085ab0d8242b400d8021249e01ec0e1808f0af6158c2b7896f131e26144c1958106e6044c84446c1889a113c42d45ab855a113422785ab0d82216eb1496168d8312cc17f8e608b5711347d682ad089a113c2d5807b2daa585a2d5c01b004a0084013955300720ab42278fcd1bda3f0426784890b561b4489d859f280116ae229844f055a006c010924f216e35bc7e08d731f9a00e42d584bb096612dc4c686c90dbe0b047eb88cf1d824adc1458bed2a164f222d5c6ef1f9a263436c8fd8855b45746f687bd0b56177c25984b70a1a121c156802700360084012844f1306554c42d86991a8e1b0442688d71f823f5c15288272dfe4e74760485b8f7a113c42d88cf80424e7242dcfc11fb213546b88d6d1d82480c426884f10aa232c41c88d923791b062e0859f27fd1aee0cb9432855b0ab42d5c01b22aa3982156c2ad06270094ae642ad9f221aec7c8852522ba12ec259844d08a2008425b844f02de061c2a087150e721cd439e872f23a20ab47cf8dd51dea3aa402e940b107e3fdc1898fb10d1a1b9480c8fb286271e244c842ad9f22457401c86c118e631d46d78d9d10b637c4156905f0b56370c50c8a8b0b22163c2fb83132ac1216e8ae844f1bbe00e425d84b30d1a2fb437292b7059a37ca3dec44d1f5916ae1568789014a40942d546c1889e5b54af041e78a12079a35dc18312e108c61118231005113360898373212a1d5222cc34921950f4e5d0839f07622e921c9c17d28d50a260128167079e05b2138c271193217d430a861308b21ef476495cd1c46325488a94e9218e0a241588e111c8614b48f781751192233c7fb9023072612a426685a70cea17142e586bb0a9a39840dd922d10b6397a1c9ce111c8647bc4648ff71c460e4c42d8e5f25b2130486e43939c22390c0dd86c085130e4c1c582b11c22390c0ce971f02ce388c0b783d30a5a47bc46790230d7612a425682891c021b0686e84c123ae49e496c8d850d82397c726848b17d10a2672191ef11923fdc468882b058e49c414446bb8b4e17142e585c90a9a398472a86bb2b4d1b0627585570d824712863cc99192a17d430a861308b209c43de91151c22390c76490c702da388c0ce81bb1c0247bc4648ff710b6397c96c84c11caa5acc2e494c51c99216e8a28e008f7b0ac47218e11007a326464a86550f220e5c29691ef1192233c7fb885b20461de43d987bb0f7a39848638e2319e2172c2d384a925b605b4b1b80170046032407480eb025a0c446c29677046d4b6e72f819d03764b6c70050c7831630b60d4816884e3116470886151c8617d471b8c2d0a5a47bc0c088c9119e235481182710caa431c8ad81a9262e17142ed85ad0f0a398298bce050b7a5ae42df8e010a860e3426e9316a18f17d430a8e4308b2384471b82710caa47bc4679023030214b461681a902da009486387790f6639849db8e55098249e2863c77b0cea1e342d684dd1cc2171c72a4c7d8f621de2138cc991d9230b41388e370c2a390c22c8e110a5a06042fa91ef119e408c61688d11056326476490c71caa4edc730838b0736456c1a9841118fa397c32886e30d961b34272906498fb17d422c8e110c2a390c8f788d1105631f471b50c783525c7c0b68411082a0e2c8638c7d1cbd431e32884df218d4ede2e3970ea62f3934bc19470a213009496b4c2d9c6e11647088e2302e6185472185f5185a395429691ef0b92437446784a9262d437672a8e4310ba50246c293412f0530b671b84591c22388c0b986151c8617d4260852d23de233c81196991cc2137430ec6e92211116664c86151c8632542fa84591b0a00cc9d08e230c3a30b472a845d119a239c41194e921ea) (ReplayFast.packedGroup 6 0x29ba4fbc7cf0fb62a3a4e5ca8b151a1f24536430d804212dc18649c988a6113c35c8fe285130a244bf4211ae62083c1088a12855b0ab452545318a622a3c3eb8a6e8a631f8c3e58a708513021421481e705ce272420e844d1e5a14c44e58a0305121af437785d9139b2e8454587e914dd272e298844d010a108c7be81e705da0b9c4e4893713b6272c3f189cc93b712ec2598453089a1a4c34682b10c3d273649b89db139a25ea4edc57f070e27ec84b86fd1ec5273649b81e704be113400d8021139a15d42b880971482269403e8dd0939b113400d802502123bc44c180e312dd14c60428423089a3df40f382f305da272400d80250b5614c44cb893713961f8c3e58a1b14e215c42bf810914b642d44d749cb93e2286433e82b12a3629e24e4c085089a3494691950b08463df2298c7d10a6227ca4cbca8d0f962a2a298c7dd0fa22a3c3408a88872b0b245f841e7810a0e540f38997139210741c0837d0a62276c4ee49c9810a0a2479989d9139a1f844ee499783ce0e5484a844d1a46349404284bb003612dc012950b1efa108c29886d71f561b1c3b690752472265c4e68a0b14560e0c4e4899e932f113400d802506fa0dfc4e589d1132e272608490b48a6327641be8a3483cf11346918d25010a27240f3950b0d023df44fb842313cd079e4e481e72ee214c44ebcc4b1ba914c6042844d072a2644bb8835f068e348c22984511a5a0ddc1c18a050c0628dc50589e70e2e1f143ed83b7147628bc7be83eb20ae1dd42d787391be628b4515807b0a61180e3ee898e83cf27241ca90950cb6021433e89d7070a0ddc53f81e7151629e450c871d0bca180a0f3c395139219f44eb8385010a079c5d08a3717e71f6c5174ba18fba1f8c53641e7810a1e140f34a0593561f744cf41e7810a272484a83950cfa275c1c28a7f06ee1b44226865b1efa0ac415a80e704ea390c5f98ea303ce28c42f28a0b146e1c8c301c603120a53820f3c44d010a006c01084b708521f743e58f2d151a079c06186bd0ddd275e1ca835f212a196c04289d71a5a27344ee89d5126e0e1c21187e30bca1c7c4e5899713a6180c2b8891513a220c485e49c9872a0df44ba4395a12a11346918d25010a0e54a858f7d0846272434089f7138e279c4f68ef51c5e42747d589e10d4627ca4fbc44d1a463494a85828f1ef92726042844d1a463494a858f7d084641844e48a35146e1b843f28a051f41272601290c6872b425404284bb09660e546b686930d1a2e8414489f706a63ecc4e449f7804a110c0f786bb83d2059a1cad095089a348c69280850da225d435d86e51f4227dc76b90ad0d7a4fd4126827925760e52856c41d089a113c7cc84cf215a3a8c03182c729d64dc417d49f792ea1aec37289f70d7a11342278f991f42133c3688085215a3a8c03182c72a5a280c1458c4b2ee142b60109089896e030a4fbc44d12ea1aec3728fa10da242546918d25010a54849fa824d04f20e540aa8f2d085225fa1cac2c1089a113c7cc84cf1a46349425d84511d46018ca2e952d10a60a2c794977105f653a421187791efa0e5416a46bb889a348c692808500361bbc4fb90ad219642cc84484231efa1aec158955d1c8622a45efc29117bd432e37789f7215a457413a50b3804a42cc863c43d081a10240b650b3889a348c69284bb08a25574ade94e8a15b11346918d25010a12ec2288f2d08524224220844306a61024139877929d25572844c085147628e43e48a058ba228ba4fbc44d1f5602148568a051e5a5da421482c913ed2816856844d1f561bbc859908905922812859c0252b9a4272856c419232142262268021096e42b41669088a15b02144fb87e30bbe27ea850c2c71d4527264eb844d004212dc205840f081a27244ef9521018e1a8c5f849db8fb2276a84ac453089e42dc31c82591392113401084b7058e42260618ea2a06f0d1c81b508788a6113c53990b713a9409625d8453096e113c8504fb3845609ca799c3851ad93c763a5876d222933961b08ce49deb38bc84e95209daf12ec25b8ea9aed20df443886ce9d0f038c76c453181c614c2724c2911c7d37ce13a8279069653a2501ca0313ed34b669689dc9be312942be80909bab114c226802700364fdc30fc72d0c3d35ce2c080909153009c00d88a89adb12ec2599061212e1cb4346470186861c0484b4a7f94fe2a02696c9cd0fba276a53fca7f0fba28ca695ca811a27298c2358f9899431db4223428985122a1c54287dd1469037606e898c97432e845368a6f0fb229aa5d0cba1150e1f945454ba18fbe1f6c5424b638eda111c54487d11509111e22387d50fce2a322d5c5ab0faa1f8454745ab95121f2c543444794761f3451b42ad80fa26b2144c28914721f6451b42898fce1f8454540dd931e1f644c84085889a3eb40428e6116c600ac15680dd089e5b5c2238289097612cc7a58ded1ae63f5c2d5950b0d2a17d4bba4b63888e0a2415684bb09663d2c6b78d731fae56942d54447810a3984152828912ed03765d080dd09462d8c22380dd003600846078ec12a02475c04980951ae635bc46e4c0f852200e46504b63888e0374226801b1a5634b4607942916c5328616392b697db135c45845ab97da344a06ecca10b560372650c5ab1f2202141568e29030602141568e291f9a11347998ba526563a1a2d5cfcd010a))) (q (ReplayFast.packedGroup 6 0x16043ce89a48933079c0c28453089e15e42bd84990516275cbb885710c0624dc85b857f0fda199c43485d1293d21a64fc89bd148a28344d0874504920d8410a81111ae91fb652989fd138629cc50989a707ee1d14124830106c21e769ef81112009180e2bc849903ce15ec0c284b300360084227857f012e180ca6692828c07273c17089f88af3079c04287e1140215c452b857914ea312c17389d88af302143f0818508ae157e2bd8a468933079c2bd89810ae206144bb898308ae2624223c67d0c410ab64e18457137d08461e7915a841f29d422b8a5683cf180c04241cdadd6283c06f89a2830b021422681e7042215e47d481850f022a3a0c2c1e7055a02142bc855f0c4211347d4820f02de12642238025089e1f2c50c8a7906c20ebc3ce89ad039a037c7658eed2b16228c4348167034a06145f68e688f3b0ab404282110af2272c2bf87018a6228ec51c87c9145d15e6156872b041e05bc0f384bb096612dc3d091830f35126622382ad041e05bc00d802509310846156893704211266abf810a8423272c24c821114720ab4107816f03ce0214229844d08a222241f690570e5e168c5154499855a1cac3808f1c8423079c226879d041e05bc15682110af229642cf89c714dd084610884988f3b3ea43c080848933083c0b7844700360094081844d135a28640e680df075e3b94ae68eca888f24dc15643d187a22a1c3f58a6e87a31f843f18a6a879b1cdc78e42ad804a083c0b7816b041e05bc0f380850036009424c82ad132e1dc41e6922b02161e72156c08513961264223820f02de079c226801b004a28dc51a8a3b0f8a28e43b883cd2456282c0858a2b0e3a03943d090a7073a0f441568a3110d6279a303c6070fd912664e5808508a6114482b89e50932273451b8bf314711266107816f03ce12cc226801b004a0f3439a810b09321e824f2c20f02de271e01285b302cd265e4cb87dd0fa22a3a454c74b0eda00ac88a479d83ce11343d0820f02de12cc00d802502d612661e880af2b9a12621e6c7370ee20f343ce486b842a3b62310c453089a22a2303c60714e21f4453646078fd21f5c546455f939625fa156ca31041a114c013801b089e282c11e93c1216e228451989130bca181a107c9711396079c042844d004e006c107821114721e841f283e7055a08dc11f873320ee312c3cd8ca114690ab64e582111472079c3d083e71dea279a107c20f0423079c042844d0f023ea2107c9711396079c042844d004e006c10789910f420f941f38211047e1ccc83b8b630f3508460f387a107ce113450281e70f420f9c6ef420f92e2083c108886b055a0f84aad42ad90d62864156875f089a006c012872f14b2157c4d6902d2169157e229844d089e16042b690b71a56292a156ca1903ce188453c872713ba084c1568085089a12dc2bf8a6f0ada172c78a81df0b750ab62268451135a271c2af872f0a82298c06c81130aea0ab483449c7935a113400d802514b240b4743462188a61134310486b83ce114c226886b11531cb430c486b841a009c00d8937047a114c226844f0ebe42dc3978a8110d616042b68d13149521ae53c85e514b2286464f89ac8423009c00d8211115224dc11f46218e5a1882108c20f13e2079c77a420f92e2079c042844d004e006c22887a10e561e6c3b883e507ce37cc799823f13e61f541088a751426299c4f591d50afe280c4ea89a70332083c2a08ed901c6294a108c3e507ce009c00d872b1e6608fc259844d04222e844f142118faa0f941f3802700361cac799823f073a0d843938ef513de27948ea89c704220c64435889c9deb12cc226801b174302ac50149f392e2079c3d083e507ce009c00d872b1e6608fc3cd876d089a27cc50d8ef514f6198c5d04f3388a6113430c4ef58e56079c3cd876d12e21e841f389f3004e113400d8a891f5247549fb81912e6537ce39581e70f36009c3d083e70eda0214259844d00361fac3eb89f315123ea48ea93f701565cca6eac72b0eda1e6a6b6c72f1759351e14994fa943b009c00d8733143934b625d84b717e3102cb7e4ba1842a3d7a545c66113d510fe0c6818f087e557c204959a94ff102c16a49cb83ce11347d489cb14fe0f6c5454a7f83ce11347d489cb14fe2a2e149897694ff00941e2816a940b25dc501d7331f51272e0f38a03089a3ea43758a050d7a3f141c089cb1efa0a8c15e897693970214259801b015243243d089ca940b079c5018a050036008425d84b70dd6114c22790370c721b3c207843d06fe02442268fa9010a009c7be8dd10f0625d44c894210eda4204b0f4a0588a6113c85b8ef50dd5280e0f3844d1eea26324fbc9dd14f2546c50c49db94ea199c543428988a61134013801b088a1864194823683cf27dc2268d231a4a0a240f3825f010a280c3728a050882542c4ed80dc94070a240f3825f089a006c010844f1406216c2204a03810a11347d086e1051229fc20589f71a4634940f3825f2a1626444c686bd13261f144c783811406110a53fc44d004212dc06190a112f128162598a030bbe351a501c44d00360084227885ba49e216a4fbc9f7089a3eac5018ea3059a25e2501c021211227de2268d231a4a0a240f3825f08160b6416b8347206e110c58d8e43052227dc6e89421056225da4fbc01b096e450c0f292089397272c4fb8a710f8a) (q (ReplayFast.packedGroup 6 0xed41d8897712e225ec1139430933712dc01080c3049a266c4c949c792fe554c0e9896e938b1ff44c949c397c625da4e0cf5505b11cb60f385d32cbd199e0f387c31322262c4c7898912fe25dc38b836d0cce17943aa94850c09187e25d84b308a6113430f872d045658824d1c44d089e268a331c66313e22a2c4f7466393b619943318a788bc7178c87649bf876e41ea4dec9a10d8126d600d80211ae602524d9c577135b16744c149a787620e8c50449a5a2b6205a4d1c4a513431774876461f88a6113430f42a780760a9a4cdc4192c1d265e01994948e531ca45f748f9881e32ea451c37b19490cfe1da833e9113132499a448380da120a2f7c4c10bdd0eae1d983aa89331f5424c487180721172435c7c92e5d21a627296588fdb0f9cb7d47df89c247423edc0492c611cbe39597088e43139486942db881e0b6a06ec77b01b9151624585448e330c246714701ace254d206dc87b01b5043626b810c8d7718fc984451f896a147a301c6d71a050a9e1538fec8b5700d49a1406f80e201ba2bcc4a1263114c6267913a89331b44619444782ea313a1b1c02f2bb50c4eb958fca841f114c22790b6839b264406ec08506c60374013801b004200944c787db2aa50376107857d039a264c0f380dd0626083cbb48509089a006c010844f20e1083e10780dd810a0d8c06e420f86c6079c18981cd030a12ec229844f005612641be9769216e21c42218a8d1506281c2068409041e1d0438b8249138a289c298879d0e7a286c1b38d21088d14c61be8afd0c262d6a24cc36303ce0c4c2a4897509320dfc8664499931e1c5c1b88499219a11041ba896f0eae0b844a3889f073a25ec4bb96f707b6037c4b8449986e21c5c866844106ea0e7424c89f513361d5c83f894713c2227c1ed96f701be26ca24cd0cd068e103cb0744478ae626ba1fcc4470af6152a1b1c4990af612642b881e7039a061422785790a622d443ce8a5b1436312c83685650afe277c5418a65135e0d8c1fc45798626079c2afc3810e31152e4c4898108ae260a24cc31303ce0e0404281cd09321c642a5449983ce0c4c0e684990abe29c45a885750b3a296a2afc381219912660f38313039a126424384470702061439790cd0f39126668481e68627079c24c83128a9307344c9449983de1262189c4b70626103cbbf43138a920e04189843c8a972a243ef8a7083cf079c4bf454983ce25fc042898f0fb6009c00d8021004a554c04287db07a205bc24cc0250d750f466dd81ef12e10c062048375078610f20e6c1cd132202143e2898e841f12ec1ab840916b107363d3808509320734180857107a214c41078a19030a113c2b2857b0afe298c52589ad08ae0d9453c8c4b20da27741fc8a808a6315c41848530841f02143e381cd060215c41e88185089e28542b2857b0afe298452389a9041e0d94625906d13b229f41fcc07d08d615221e8ca590f8e295a180c3010f8e1f245354301950e1f4c53741cd810a073418085810af615d44d6856914de24dc52c8a631432044c071836501ee23e42e595988603111c0e683d114950736223802b09321e9c04287c9039a299c2b885310afe111c509857b0ae2006c01281090ae2294c4d380e31486113c2b28a5f0602421c2358ef88603006c010825f012e418a0e6c7a7096e07342bd91ca839b02143e484990602157c0e6854b14a1073601584990f4e15c4298857f0ae2283c00d8021039a083410989d1012609d20e6c5710aca293c00d80250212111c2298027089e0fe44e890b714aa11ac0738ef9047e07344da81ef2a950fe650780270036097c1fc455f948215c451e43018ec602143e484990e86061422b8301148114c63a484bb003600942bf8731222a1de420483c327ca04146534301830a115c292871f088e00ac3a48085089a006c012857f126e15944d08a0d021228fc18080e30a2e14c437c85fb0bee1e148e180e72aba3ba2298c83110ce5db419c839d0386110224cc7a703ce06140428a390e021f1c2b88a351456111c2bd8a3108ae28a20f3c185010a10740f387a70f961c044cb85ab0af615c42238a4b14b2115c53c41e783ce26421fcc23d2a350f4649b8a79030a009c00d845714b21cbc3af823d13ed0ab6123839f1a3d079e04287e303ce1264156853107a23d8c37e875f0c050ab624c81e7030a15c42bc855f0af627243ce85651ec616cc37e87610eea15fc3af8721055a0fe443489d114aa268c52787ed144121a622b89d514e6269c52f8a230fdb0da4123811308d60c0c1a04721939e28f452189a1147e287c5228369048e1c8408987470a2e0c0c1fa948a8abf15e404287e1030a083c2af4579810a1f842298451089e312c396906d0afe111c2d58a5713b226a453e856520ae1c841b48745048e2984512811306060fd41d188a7113a42f449b8a148933079c0428185093215e42b885b30b5615ec223879d949a29ec22b8a5a8af302143f1818508a6113c29889fb0b6a0fdc52e87470af2312c49b875f216e299c508872f14d20c041b08a510492115c5208581134a044ca5a4579810a180c1e8449983ce02143f1849907a227ec4e085790c07180c5338447888e275a301c5f513a6009c00d8937047a546c508457987ee02143f1818508a6113c62589370ebe42dc5338a110e5e29a4180836114a21d1412484571482) (ReplayFast.packedGroup 6 0x5cd20f3c595095d050e06e81cd0dd21b02078c5951159037607886c101ba079c099801b0042025404889b5066d03c606e89a103cd037606e80f1078600941eb816a81e303741ba80f104fe178c0a1427fa1361522078c0dd06ea110421d835501e20cb20a1c13301ba1b0400d80210122050c07840dd82660374013801b047a09fc07340dd932203741f08133041e006c01089bd01220dfc1d482890876102cba6428987b60a221f0c133003600844de8091075212cc054815119e225c21d4c44d0036008422785e310b50a2625d84b30d260a2219bc57d103d0cb609984b30036008425b80911346143c360427f826625d44bd8213131108ce25d801b004212dc012844f2dc65aec363420f92ea2634179897e826704cc4c8820f04660cb41078991026609fa196c22b09990b7e01084b7138108ce119820f0cb6264409982df057e09fa16fc233041e196c259801b057202aa119c23305be09349614233865a08cc1f5820f0cb62412196c1331322083c32d866104ff26343328976846704cc10782330976114c331822f0e762302119c37705be0934b3c420f826612ec259827f0d1a1a4c1f0820f06ee08ca107c4b3026612ec13f899101ba0cdc346861f102e0f848ad83a90cce0f844c88133097612cc13f868d0c3e0cb419b87ab05be037440b84190d260a2c2fa8731041e1f0c1268453089a006c228802125fa464434f872d0f621c4c71e942b0e7201ec243862f07ee039caef8f7c8f570c241858c4d07523e2a1f0c2df0266264406e8337097612cc13f868d0c3e205c20c86930e62083c3e1824d00420e7497e91910e5a1ec41f087ab07da0c2c34f898f12f625bc60e89708f57114c22883092ed50f86108827307c20cb41ce80dd0f86114c228834307061c4c71e873900f60fdc4be83f5187d0fde4cf8a0b146e28b41fb8a2a84ff0cdc107827f0f560ddc41889058cc20aec0c883ec906304cc19b87f992fe1ef64c682f112ed1eae16f824d041e09ca330c4b300360f3c05482ba84ff083c15c827e8753269c1d4427f8966006c055827f12ed0cde16f824d041e4b0a13fcf8d1eae38c2107c99101ba1f0c099820d041e187c115822f131e25dc4df897a841f199c4c88133097612cc3468d550cc209fc10783368e631d243a58816866f083406e87c308a611444b7897f1312262c1b5871f1fc2245448289131062251c4af8ce52ba225ec4c78731044e1d2438989770ec2509213fc4bb026612cc346866705be0934226833704fe043c7d7967f1f450cde10689910266262410783368cc3199c25d813309661a346aa82df0cc2102c34f43378e3e1a6406e84bb004e006c01084b7004a1b1c4c587f90ffe3f844c795532d3a241419b8947175d1a7e12684bb004212dc97e919120522372330c4b70042199c25d813309661a346aa82df0cc21d2446e80c1049a0b5481282d88cc3199c25d813309661a346aa899101ba0b7c1268021102e1d2c20c86608ccf264406e81331341198646e92fc8c5f2a1453089a9142a0fdc52b44cd931219844c6446b8f5644ba16fc133096e12ec16f86cb04a226444c98979131a262c3e390e712d2246c4a495871312187c4c7912f12f608bc39d8bb085bf04cc4c880dd05be1ffc3fc90ed01ba1f0c3a584b70042030c2268027003600944bc898d2aa6263c38b846b04a2262c3d9869f04921d4c4a289172b0e18bc4c484cd09ee3afc7d592c72bd5133622984511ab61c4c2ce87bc88d712ec22984b7089e10ba128c453089e0942217d0b70d910b7e4bc897f02660bac4c641339322037409985dd05bd0d261a494a487ef038c266433f885e0af216fc4b3026612dc28684a3067e258c09980dd0dd203743e18453089e42dc4c5897f12de0df440787fd04f211ac4c78993049a0dcc3aa876305be25e219fc4b3026612dc28680270036008401284a3067e037420e81330dd211ac229844f216e09d410683f712f608bc113866687ef03743e1836119ca227c4a383f692c712cc09984b70a1a009c00d8021004a26ccaa948b386ce51ec89742df92c60b7a351c4b7035216fa235c453089a1c5438b871f0c3229da1fbc755131d0cb63918717142d04ce23583f702661e9c06e802700360084012832d10320cfeaa9857513590cb609983f712fe0fec235832d12de113422784a500f603743e184bb096620342b1856f131e26144c187172b020cfc266894512e20364071896512f64f84b4095630d321a54376446b8266114c22790b700561e9c25d844d0036008425b844f13162604360809308d622cc46e86cf12f21a8c1898faa91671e9c63a446b889e1d3c4c2846b1a790fde09987630f4e03743e18453089e42dc01580270036008425b802506fa203c409898b131e554c38b8753128a259443582df12e625e474885b885bf1a8c9f8413381ba27144cd80dd0266264c3fb87fb05be25fc06e87c3004e006c0108025131e554c4bc836d0e2e072c0e883f70eaa25cc4b88421128a22cc0b0957312f90cb6226844f0659271e013801b004200944e3432d811e1292099c99b13260374226844f0fee1fec16f89cb094a023c03d802700360084012898f12fe554c4bc896f06da50745d7839d07660ec44a7897712f620bc1138377065a036409949cb85be03743fb801b00421b04049898f12fe25e4a0e82e3073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25120e6c13303d625fc0e6898683d7037439581ea842b0f9c84640fb842a03ec0f5c233130d03ee07d81350266037404281eb07ce1fe414480dc83d7021407d80dd03d60a26400898e83d743b414481eb0f7a0942144c1330176339c28d8f8a83d704cc042967101ba546415e40fb842a04d409980dd0ea207ac04280fb05123c7440e86d105b605bc3bd8453089a11443cb912319be320467982910072555216dc21503d6021407d828901ba0b6c4bb821503d6021407d828902661d4406e8f1d2106207216dc2911902386ca8c824185463d1a0f5c7510266037430382411e3a1f943f481ea81f7037409a8133138e03ec661898712fe1f0c06e836d0396260c4bd946712e61c6c4a38161113e25f41cf831b01b2066c1f387971385085606e872b042a263c4c3808502661fa44bf4215826a085406e82bf8e6e25ea10ac0dd0f2a066c395898f01b203743c987950f861ccc38a8133225e22cc1b38947041a227c15f831b042a27ac1d68a30842b08544bb4289805643b46734251826625fa120c133145e03743038a6d1e3a1f9c0158a6a83d700ac51a4135826a57e4013802500360084aa981eb0466021406e845308a212dc8959122846704cc4bf80dd0fd61f5c4c681ef9152264a0f5c13312fe03743ca872b010a07363f4898e826b442406e4133839a0374013801b004200944c18133038607ac0f7958921260dd447c896f01b2264c09a88a3087a263c3e1880910160dcc4c695530a8e26142ae898109ee241c3ac413581ba07bc8498135265907be09980dd039a260c39a8135089a006c2288025214a1502099c0dd039a260c39a8135026607ae09a802507920372099c45308a207ac0f78713068604ca0f7c34b06ae10ea0f5c025235504d60f5813501ba0f7c220880b130d07ae12881eb03de04d406e82411a2e1cd45d68233100a0a244c780d912de25ec4be897706e60e94602428981ba0f7ca7142338e6a2eb4042843f0f9e0e044c741eb81ba07344c180fb81f607aa0f7c0dd026a0f7c144825103de02143e9898c83df03741ef8135051207bc16f825108a6114416d843b27aa0d2c1a19519057e2874389877104650b7e1ef954b28960b6e1ab834d2a320cfa144c8090881094606e83df039a264c3fa876d2472260a0f7c4b32a6607ba119c98d0fa625ec4be9727046509060e6898283df073406e898303d71cd45d6413583de07840f581c301ba0f7c0b781cd13060f444b78973131a345c39a8bad022225ec06c8365026a219c4a882330f861f4c91c876d132508ce06e8085225e20144c741ef83c207bc06e83df039a12dc404898324721db42df421188a6113c1198634839b073406e8453004e006c2288021004a084404282410e961db420782db0512554c16f898d04a21f94389872b131d0b7e34c80dd0eda1d2c229845100561adc389898b0e661cac39b8989131e25ec49a936f22c10a261208211039a14942d985af12e6261408b82df131a09fc14442df81ba09042d989730b5e261408b840f04221db43a581cd08a6114412887130e560a26477898e84a303741a182ef087a0f744bb42418422021406e899304a226343e6824084a30374229844d04a21cccb4642518a4a08441288987030a073412f844d00360084227854b0a1237c213fc3f90309094604280dd0f9e0906397898e8423073406e80270036008401288090fea202c402898d1326554c4c783710e361a84b35897912fa102c12041cd8a4a0374229844d12ea073416d8251132608444c6869d04fe1f0c402898f0e361d4c4a2891712ca0a244c487331ad235aca8c8618851309444c580dd05b6264c484833d0f5d09fe06e80850f9a428c4c7421181ba0b6c4c9880923aa08440428185131e152c3e789870a121bba0e6c97501ba114c227827f005642dc40491d51dae02144c78289039a3c72144c9932a421f3c858830d130d09fe4ba82331a5a0df406e84bb08a6008425b844f0fea110c9ce90b1085d084633c86ea839b037439b87330df6114c22790b700560b6c84e93d90d320e746b883df07ba542c5f189ed13c627844d889eb06ce092439484f31211050ea0194151f9104ce1a6843a81bb04cc00d802101ba024404a8577130626442ce813301ba006c0108091012a15f44c340dd839a050c06e8133004e006c01084b7004a25d44c8828912f227244c58211101a1fdc40786212aa6264c4bf898906d24c7c4b4891b126a1a6413f83b507460cb44b8427fa63e259c44f85a112e216744c18d6d01b20404abc897a842303744c88143004e006c0108025131e09fc4bf821112e20b7c2d0955285bf0ed43fd899307f6168c68c89830ae625ba108c13312ea050c06e899104fe25fc4c7821105bd0cb64be816101820b6216fc9870ff6264c3e1871706e21d544a28965263d08460998975028603744c8828912f209fc4bf82ed12ee17148828819065a08442e2897f131e25f41fa859d11860b7c99c89830386271c1a38c22865b0e741d1915b12f909fe3e1898f13221c5c099897506e21d544a2896501ba009c00d8021004a1ff440989932aa621ac4b991bf12fa09fc4bb832d07720e741db89712ee60dd44bd432da0fe16742d0897b1306345c4b8427f8966006c13f42898f860b9c4bf87fd101e264c4c7840506e21c5c3aa894512ca55ba13fc3c502c2) (q (ReplayFast.packedGroup 6 0xe2c8d7437186ce3cdc1b8803104ce0ee4a8243719e6e0d9c267844b06e200147a386df279a3274472874521a2222c1498edf269e3e148039347281a16442c787870bca0b14181930486e30ee41b88699099e112ca82809b193a23947a38ce9073f4d3c2c790d1269e3e14803859107510dc61b884c7076a026c47288e321a2222c7fb8f471e9244f4b54839f2a463c8a1cfce771e260644149974f27d90dc61b88031091a13bc15f8267106e20d4a8288cb0dbe1b64797810f08ba116c9a98e8286e312341b8839f006600bc7978ecb0dbe4f3447290d11f023b7c73d94f11e3d0e7e1cf83b98dbe3d1a1cfc69900ba133c246844b2a0a026c64e826911ca238c47390d11196235441c94050102044c1cf8cdb1e5e4d3c7c290070b22163c1d4c78718290e7e82a891086e313bc1da809b11ca23a447190d111163ca47fb83a906e200cc1cf43a987520ed636f86d91e990ea6277809b11c63fdc1b8848d099e026c47188d5280a017447388390102044c4748f2911ca232c44590d12a0a09a41cf94012b3e149cb50439f9e5e3cc431f96a905260b241428f851e3e0be41c5877b055e0644b3a43719e2a3c6c087913d1ced0d9e79b837106ce430471143679e6e0dc41b384c5073e0ea4016802f1c325d9c70343a99e6e133c24680e71c46497c49382912c16436437085c50aba33121cfc39f005a388a1cfc4cf091a3d2419c8e2286cf3cdc1b383a90ca20e7a1d4cf370cb60dc402e848d1c463cb46768ce92bae0a4495c8545107e4a6c855872511aa0dce131905c86e33cdc1b8865106e60e7e01882bf04ce20d4a8288d50da21b84ae98f4b0c4a1ed49224373a07a039a1b8cf3706e20dca1c8cd110a4a1324878869502de5d521b9c36709920dcc01780e72ece3b421b9cf3701763d2467780e70db2185492f924b111214cc159804d09921234277809b2a0a239c12f88392c364a1c11c93bd0e7a4924959878d0ddd0d9e79b836706e30db4ad843678cb63cdc1b380331e590d9e796836706db1b647a4436980660d9e267848d2be254144889401193a238c47387250a5a179446a88390c0a50144cb891502260dbcacc4355899e1234af889112802327447188e70e4a179412388d510721814b4e95ff132e24340899174867f006c262901e867b0b3c55d91fc86730a4431d43378f1a49ca197c209047d056e1648267051a056a182c305060e2082196c8592c890c363e587d116fd0b7e31f86d526450b6e24a851f0719096e383958284ab006c12a825b00510afe2469010851341645cf427f9b0a05fc6d44251897e12741df4233ac5e207a108c497290d083e1d880e283df042c2bb8102839b18fc496866a830b133c920938308e104d674d81991cdd04ce12686c881cb172479c40e38e4633944b0878a81c30b3406ec039256d02167c584891f05009e013848b0912378a013cddb091e3eda012d357207658b2010c76707ea0e4200dc025026a0084013801b1306009401580dd0e6a3c741288135178e0212013c57104fd006e2928135030a006c01080270afe03842a5402780360084013856501c603842928251026a061404289890f3a115c3e88a4881c716bc01040e184a204d40428bbf004a037439981ee804f006c2928025026a008413f858880370944010857b0ac615f400d836b06da26aa00dc0dd0036009c3998988804f09440128135010a0374229844d004e1f44b468a76804f009401580dd1e3a04cc53d401b8e4a0944012802101ba073400d80e501c626544d587ed0eae26644a3889f1fbd006e0e680d90bea009401080dd004e006c1078a1713561cdc07089bb0fda0f94a69833506ee08ea107c251026a02143e88211026a021412887d1041d0846012802b01ba26741e689ae841f04d406e80e1132625c44bd876d19a90736012802b01ba07344c7820f057e3c72107c135010a09443e8899283d70f8c84641cd931e1c941288025026a021401080dd0eae251c4a7889f105e3f7cac5839d084a0ebc0e689b70fda27a20e6c025026a037419c908d133104ce01280dd08a65a52012c135010a008409980dd003600940f5897f131a25ec0e687e70b66263c4b985710e5615fc4c18f1d12de042407181c70baa32f20f5c0dd06121cdc78e81cd826a0214099897f131a1f544c94135826a094406e8021100e04cc0e64135804203743f9899303d604d43128251004203743f988070f860fec3de830d0ed626344bd869d08d507ae01080dd1006263a0e6c20f065e1ef209ac02101ba1fcc4038211131503ee3b6872b24b1008606e801b096603ec05580a907ce12dc0108ceb042a1f0c3f8828901f6008406e84b3003602a405582150fe2264c099897f07ce33ac4c787c30d021cdc66182330f4625bc4c1876103d65602010c027004a006c0109553026625fc25980ab01520374876898d0fd60214b38813512f6330c19780910d8104d6099897f131a1fac04280dd003612cc05580a907ce0c341cf832d1f1503ee099897f0266073404280fb2ce243b409a80dd05b60f9c16f8f8b131a0cb636f8f8d189a546216fc2db01f60b7c186c0dd12fa2634ac782eb12f10b7e07d898d01ba0b6c1cf897b065e0bcc4ba42db81f61ef2144c28902c216fa144c98f132625f4845897a81f703ec0e6808501ba1fc4351423382022eb20f5c3fb2ace) (ReplayFast.packedGroup 6 0x54944718ff72a2a3ff446a80630b92112c2448693007e0614aee94710bf60c143a2824901ee23c447a8591123a19249c845ff8b923d7c61c94c5033a17fa37dc1911f191b06162932b1d790b1604380e70d8237a42e484cf2292319c63184cf08961b7c47e82c511c91b1694c86928d8318d404346b38322412a2ffd3ab1dc117e63c4914e8607222c868829f08960804803940d0bea0c0c7f282c5090e11b63a2874708d90b1644590d1053e08048038f852cca4d3ca0685f90bfe1df4162858f260915160c680cf265a1512351c2c926951a8632784ae8c931924315469fa992117415f935310691a7600b936c8cc305bc29284870cc11a4e2449413007e20b233acb3126f9086e21088bc827704ec10d86510966526c721467182ea05ec77446678082019ca1593fa8cc714ec90746618ef6467a10dc13b010e02ec331821b1cbe3264721831f1c0213ac2bc421b810e172407386610992039c05d8fab1ad6128490d923b23b214cc92585f50c223c246b584c9099e02ec14682010cce549436886e11fb21e3434982b51f1e086c43b8ff724b641ac75f466791c63fdc92d932b1d7d199629d87da8cc7172407386351bd619861e68d448c6b518c9c582be84c31b640ad413b810e1224130869901ce00fc2598c3928262394465845d08b604ec700863526ba398231ac8bb1c224d8cb7294f102de0e2c71b828d077918be264851a8bcf117422d87250a4e179a30cc041023511ae2d38d9684c3098401f80e684c3098404380e70912504c47288cb08b60f2472f8c3908d63c2209dd41311c623547fb848900c64fcc7fe91ff027651c2130c4cf010e0984019803f007a371c6cf8d7d0db231cc6ab88e91b7a0f9679496b484c3122432d80872826239447188e71196235441c845d08b614ac130862f0c321494a0988eb10ea172436c8d871aa6355c6e6817b08420f940ee462f87fe1b646e343ff89120174ae98083048e1b64b4e4261810e504c472888b1872039c30c82610c1a36b2130d41311ca222c130860d1b0d0986a0988eb10ea23a479488e5111630e46ab860d0b9231c46368dcd02f61084a98953d22a60774132826107fe044442f81368c33021ca0995d511cd0f9609387da810f021c79b43b5acee50fa1b6c4a1008e1862155c65f01450a1e1cb8c30810f0ed41b68087050e0aac25089271c463d1c3178635109a23949aa819d197e3d2c36d83e48c6b170464d940b1da118be1b68087050e12844938f47076a0aac71193d31e910aae9958e80850f021c99583b51c4618bc74080e71e8e00dc9e382ab107e018c22582010c8a0a1c410462f86da0ed404394a11c464cac07380370c5e3a021f2c4cf07ca13fa317d5fd0142211c41580e723fa3d22310c4e9099e028486c883f0b8a536230fc6db0c3d0a1e0648ff7204e4d54143819d2ea1187e2e395848c3314ec0a890eb01323e1c117810884630ac4adb86948037006c11840d38036034a303c01b0ce9181600d93948243006c09042578036095a2f1c01b194516be00d935e849f006c12740fd803603f22d3c01b203d168e00d92d88aef006c38c456580364c1a2a5c01b0d89152600d910e8a8f006c3b7454580364c3a28fc01b25dd146e00d921e89e7006c96044cd80361aca25ec01b097903be00d80ee8977006c7ed4029803600a2228c63f0dbe133c848943b223a19c441f444d853e2e9a21fc4a1124d10be47283f9a1a23e142cd934e878f1b7cb0543a9878e059a1b6c3f9087e3cb4b60836d05221b8494983a886db0db4b6043fba9ee5c8a1fcc3b51c450f862f886ce87731b641fd43b59e6e0ee4825819107f20ed41f083b887f311441dc90350516131c043903d272e3c8c25091d90bea496c426887901ce5e1c76843b5876a114481e83f887733cdc21783b908a110be79b84b3089a11421fbc4d307ed10169bd8ede87f70b349e543f9a4b6213444580e70c1a3d2209dc13b059641bc48443e188a23d1c26380bb1f02121c7f28d150e7214cc00d8cef25dd0ee61dc843f08490ed61da83e108a2101422883b51e46090421784871fca3d247a38ce907f50f861da83e109760fe4202cce11e763c842028f3887f30f8425d960707f21334244842e899b0ed47988cdb080a3cba25dc3b52c0e39f473c8e851cf63a0c639919d2d510e461598615072112de29685a68967006c26492d8892b49ec471446b8a4a114e0a887da889f0a3c227445187c23a02227c8e511c6222c7fb900f00164062226c42f087f1224796442f99fe3d22212c4cf0817514c92d410d8ca21b8c0864405ad520a8c49643fb8bea07321fcce791e4e3c7c1fbd13d272631ca1fac01b0992407a1f2c5c71e950f86995808687a340f47a343cd91ca0f26445860c810f021c6da43c589d604ba1e1c74d2d890ea6740935d1e950e7e7f2856f1a210dc60da92fa82b3133c246844b013623940ac88cb27664d3a1b3c5e50e0a52fa13dc9112d3e5002043cf3706ce0dc4267848d08963d1c36f93cd193a239447488e311ce1d142e090d111163ca446a883923c2501463d83a9000a00bc70383c3052619141cf8f85200e4d2c9dc934f05fa021c3c3877d0bca0b142c7836b022609ea1e1cff70dbe44f4b548df729e2386a1d4d3cd11ca17048f08c7b099e238c44586df193a112ca82839f1fee44f46fb829327da))) (q (ReplayFast.packedGroup 6 0x407446588d5060a239c2fd94c9280a49043a381150b265c64478466183124aba1b4c0330db2541413383688c9b43f40b34307a4b60c1c42693331b3d0c1e100803f00c6112c92d819f109a213c326864f1196004c46c926b08b60c1ca388c492e9110060cc8400867b018c33286612b420cf46f54665899e171c24a84fa8cc356840868dec8cbb027423493a100c91866b51865c8bf300cc99d869e88e3366415f8e9287ff1e24b5791cc87fb13a42fc43e597663a5a1c8c33b27990d560198c9d2a0a099c1aa413b87ca23a209ac489091a364a032c0f7010e04d409d82ad00ca172426783910bea09c4a658e5c8723133c1c88e010b925284b008e5c8723133c2e484a121d614ec493852519e2397447e88e51a864d7499f8e6080cb0ab404380f7026a04ec27797831c86504c4718ff700ca496c700406580ce30e4708807b041a05440328bb31c6d0196a0988eb10ea23a47948c390b9205ec8a9828f084207740ce81111fce0b0417a836f026e218c443826b00ca091c0c24367856252ca156c08701ee04d409d84cf055a018c6c2848d28c64e3c47188e7033a235441c84e9280a5e9c2a183671c210a0e1419568855b03dc09a813b0d3208340438e011b0a0174a3188e710725e9c70882ad1c861a4c72e94630d32083419d42ad855a196c1c84367aad2170c141d6f922b5075e16091dc8277021c09d81d7099e56ec2e484cf11f9075e04385c90276133c14181d7090e3f942fa94ca83af131c267844b26fa23941b3934f11ca43442e486df22920a4c7c2859b03ae548c74d4367899e4df42638699099e08348a4833b07fd0a0e05d8283090e12241b38d250c323a8a1b3c4ef2c510a0e09d8699010e0d9c141932b1d450d9e267937d0d3208341418dd106771b7c1b342838896133c9be88e5269e163c2c8864511c6235444590d10b921b7c8a490071f0a0a4c2fe85972bba0014000940d050611c41fe95730e8a0cec45b41d791d621d44748f2909da075a1b3c44b099e23949a7864521a2401c7c282930f0e165c47188d511ca232c44595d329920d9a32cc6df11bd04ee2678087017604ec32c84c70cc2359433284871fca345430b86698a66147a332c4cf092a4df232cc0870276172481e8fa9187253149a68f068bf3196425e413b899e021c09d85f91d7a198632892cd0c2a249c92f8661111117e609d80871d7a3a8c9668c39031a39ba156d41311ce20e447188d511ca232c244805d00665324ae9845d010614acb56413b810e02ec276813b055a35942fc8de900ce49fa2fcc4c70b920174a3188e711d620e443a97a71e0e58947c6817b084207740938664855b131c2d3413ba07a13bc0878fa8826b03dc04382ad026a17e47008e5f0b9204ea2fcc0870cea17e42e4813b0cd117e626384cf1d7e1b4c2e4952511ca548c6a190d11d3617e463b973e8ceb19d42e4813b0b923eac3608c39298a4c6c78446759d7e3a8ca0988e50912222c86886d3099e112c351934f1f0a00142cb9400873f399c18fc1912c8104d615680f7099e021c09a831f1cba397c7008927090e19d218fc0f7055a04d40438e5f1c8638045989412826b021c05d8135063e172426782b3259a1854493925f02de121c292919f21fe4df43bd885511c62224a76839f227a32d4925439f9d7e0e7ca6c4135810e04d418fcfd5063e3af209ac087259a1b0409a831f1d4504d661c941311d23ca418f92cd026a1b1636c96b48d833eac61c818d1e111a4e13894f28cd3131c26791492a463e3a1c8c4ef021d0d56019848d099e5414123827a855b03dc267808706aa0e442e48e5f0da645240dd8e3729e23844678975b1b0a34a416086d329b623a4499863f0d523ca4472888b0112434414994cb2a9a1a8c7c293ed05f20bdca9f8005001e165c15680ea872303dc1aa97530722021c07b835500ba518c47388392f4e3974bb08e10872303dc1aa8e43010e03dc1aa8c39282623a47948e5f1c221b64b5a976486ab13bc1aa865b0722131c334810f2e8119a61c884c706aa196c04384ef00ba518c47388392f4e043cad98ef087230d540438391099e4cac8a483ffaa46372a1c8c6df099e123404d975b11ca238c6a190d111aa50142a183910b920ffc2fa85f92b66548c77445f98f1219a42fc43ff873e4e021c8c4ef0cb6043c26795b32292548c772435586aa021c05d83ff0722192481e8d65213237a2324d03d1f510ffe26484c71f510e4602e83ff28c623944738d4310725e9c32485c907211926ad98f068723497c1c8853b199e492a1ffc05d09d6518c47388392f4e16bc7784355810e1724995820d06aa30e4ad98da886ab4904473883911c6235447288cb091200cc1aa94c908ba14ac1ff419f833e496a31ac10f1d790d5601983552a0917fe1e4884c8b4b1f2c5be42c584c23eaa07bc0f7177a0b12181c5f5177504ee59894da81ef04ec07b808701ce380431a9752858b04ec72e80f7858a03dc04380e70b92133c36f914911fa239447188d506050b1607b82c5010e039c362932b19823a8a0ebc04100ce457c8a182c1033a0bdc46781d681ef021c36080f701ce131c03184cf063e3f5428d863d29d6067e14682c70b4a213207bc6c1010e17fc7d480f700c617242448693007e504ca62818511ca238c0cf88cb1fee235422d8ffd28e2247cac340f7899e) (q (ReplayFast.packedGroup 6 0x21c95e833c8e6f0954b5d46a183624dca32cc5910d4118ee26291328bf31b8c9e8447182ae42ba15fd35d1bd909168f988a4828347ec364411b9fee091207bc0e708d2050407b811b0912004c01f84710c76397c6c28267057e17e42a186591c0117e624485f88c7718ec37084710236122463f8469028203dc00987371cbe3984aa2810d1c011cde0098e5c8c7711c408d848918fe050400983551b0a046caf888e31fee496c2388469028203dc0098e5f2a8a3802238cd270235050607387370c76133c08d848900720bfc626845509de11a486092c5053a210c2e090db2156582c949883911ca171429286e108e237ac2528c691b2e37b4a099285010e36a40a681410c9216343ae93108e6f046c31d80e7099e122423492c5053a210c86d88cd0d3e1224855852525261974aa28711891249acaf48e6e8cbb4af475f427b8912133caf888e31fee23547fe91ff059609ea238c4ef021e11c231dc4cf0236122401c863b053a039a08dc65d01ce4b14423882b0c1a046c7d5865d01ce4b14423882b0c1a1974073811b218237ac96285c111ca20fc7fb84cf0d263f643888fd5098a011c6b48d6b09425b2c8ec85330c22174c3d98e0524b63afa398c5c11116315a394c5c902f25612391c7892f22446232ec0130cba390a38dc0131cbd1976073846901ee046c009865d1cbe1b64b9e95b11b091976073811b002638045858e5e880b00d417f42bf899e0afc91b94048237197408d80e7258a170447284051d46133c349935d1f59046e32e840502351c660d8938882371c64391872909da1c6c2508047189a359408d472d84be0bcca8b80968e53528475e47238e32039c8608d97067e37a238dc651254d1c660738711806e133c84886df258a211c879883f089603c2349c6e12bc503c632280f120a50cee267848d067519762028013099e11a407b8e0101ce390cb9e8d85091a099c15f8031106a2354a0285430cb3004ca8286e103624dcc73045cd8dc21734b3346498ca2384a2d8c29d006e1b842e39666880b10141e3c3c701cd102e29d95e8880b004c1568e5d2942390a1e3d27d2589045e1749276813711a46698087005a123403184cf01360dcc27d85c522de170489c811705de5c0a1b9c8e511ce170441c913905de2d0a04dc02d091a133ca81809b2c16238c17087a8867b004c6c2433b805a0bfe15283c682b323948688f848193214c16385b080270dcc00981590192122432440c9813a11a403280c905fe056423b84b5096213bc19d865d0c6a018c1dc840b1fa90cee0ac80c906e60274234871b00c9056604e846900ca03241b9801302b2121c244833b055b0a4c156433b80961ca2156c0630c8a133c36f92132c0a496c2ca90d482b3004ca7a83730cba133cb5281591f021c44296803d0dbe50020acc4cf1f02101474b40c9813a11a415680c902b20dcc00984ef2d4a062496686351d4903260ac83730026032424684891ba60c1e0c492cc8193004c0c492cd038605641b9865d060e018c1dc80c900c60ee42678faf24b6213c7fb88d911c651c427e85430dc259847d843079de636ac1fb83070679056604e8469055a05641b9871882b3070c1b98013041a5a940c48f8102b2196416c820d099e112c36f833b09fa239486888cb2d5249ac74b8395055e1a4c1498f850b362e5a32cc6990677133c36f84fd11ca232c935833b1b25056632e8d8b1cd200cc36f8158826b1224243872c80271c8c32c809d08d2004c0328489090e04d4396c0410e53570c7514135ad4a04d2391c659013a11a40098065177a1c64244871b88ee3ea238cc4ef08d258a238bd5c31cdd196604e846900ca0fa4009809d08d2019424686592d4a365a32cc013090e3f9404e846900ca123432e86591b520624878828b0bea039c6f4925b056a213438b8dca8cb3004c2438fe500c617d426786588e23101473345999ce62ed473a43b79d1649ac732401386e6004c04e846900ca5a9407383b708ee3af404e846900ca5a943888ea2876f039c04e846900ca5a941b980130cba39bc7518d9724d6471c15f40eb8b5a0edc0754373813a11a49c6806480270274234801300c90cf608a8f0c819349ac08b88c880273e0406483730026070c19e806307723ddc15f8835022f3fdc46a8116867b0624878828b00f60cf2009c01306e703242cc83e900c60dca2ccc0c900c619742cc83b91bde3c347d782ff24d612c4963459980c611dc1b9c3b91bd503261b980c90e36133c24a84fd0dc221fc5da8f7886e7004c06443078d320d5499d86e10e31045699d926a802701ec08a801306e503260c4830721e20fa4058865d0e3636ac15c85990192573238dc18921e20a2c1f4833c860f0c1c26484b5096219747d4840b899e102c36886e1255a232438cd26b176a3c3a183c2ff022a1974183471790f25e1a2ccc44b1b8a366401d820124b6018c2cc4705824e498a202c6df08091bde81a84a1270a08ac7f246c1832e5c9234fc5c9010d0cf619e80e6822b02c408a8dd08d271b7c67b84fc88072d7cadf4249a4ea039a0d0c2e91d89045e9aa8ffd23fe51c42018249022e068437b886c8ceb46b49274665a4f623221b9c0332676496ca64845d109e3fdc392883911b2238c1b98ec4822b039cad08ea2802700cc02e84cf0896404c1338201051a20dc41a88390026) (ReplayFast.packedGroup 6 0xce41f2817f02f2021c1fc833b08150fe619d8da287cb05240788065099e13bc234962908090ce60a48065099e122417f414982920ce41fc806508d205e404383e501ed102e9488d9287f35b3403243398292062e0328489099e0a44855859f21b505260a4818b01ee0ce41f2c14d17650ce60328469010e334c117418b829203c403280f7099e13bc234818b010e08bc246805d23ca256442185c1107223945a184fb0b8e12947d68fa9086e0ac417782f317b108be0788dd0831703c403284cf09de11a42e48cd31b4658a486b414980ca03dc23484892bc21494b7780872c4e11a403296ef010e0194244928501e213bc23484a50a62019424495e127fe170447292410b3a171c94284cf107e23542368843119a20e496980f109de062c2cc8ba9021e1e5c0d384351b5d001603284cf1fba3ff40029228821b4124b6140f1867211a42678065021a0a9436f95c5010e052407b80f102de0f94250853b22361d44875822f0d390f9623484cf00ca043415286df2b8a021c0b7818311620524032810d0dbe0a9463080f707ca019c279916a81e3133c032810d054a1b7c22580a3108e20fc2e090f311ca03c447e433980ca043429b8339099e102c4588065021a0a941fc91f70b82239422843f9821a1b7c07b804507f2413c243871687f3043447286df099e112c1fc440b8a6e0194234840a8d2744c403245378eaa14da181c2a501462114811884721e60c0c3914537867204342678065054a028c2e088e511fa101424380f7008a11a429b86f308a30434b9e8065006a0a9426784510d263afc5da8ec08de70a9405185c111ca1a7c47e45378e2e1a7a19cc10d00ca133c4588338880b1b7c15286f28673043407b80450672121c2448d231a4a3a8c03384eb298d0ce603284cf05fe101477842ff80720bfa18bc317107d09ee2998460821b09ec29b806501ee04343b7816f03061d441938f8c821b14dc086807b00ca03dc10684cf0eb21d8213dc537021a01ec03280f7041a133c234833904f61d8219cc33902191dc60c18f7c8edf043407b807b00ca083426787618db2192c14882c90146211c2e08f29126620ac47282f72a7e0be4a3286ab27da35149fc87d72cc6220229bc537021a019426784690db20a44ae293a1010d1c6e1488c6a8673019401c8489099e0ce229fd2b5097914c603285311de114de07b843f0a6e01940bf810d00ca133c778848900720ce229bc0f7087e04342348537010e14fc3b0871b257a3a8a3b0c4690a6e021c29f806524d24af4734453f80ca14c636c85308a6f019426786d92221102e0bc8086821b14fc086853700ca1d843b7840b1e491dbe03280f708d205e432e80868ec314fc08685370ec11dae7fc94d68ec301943acc17f1e0d14fe29f8755a4d2019229fc53f021a14dc7ea453f821a14dc29f47518a760544083453f989a019407b84cf08d2359475e8155010e0a44ae286e126ba3f5a29bc43f01ed12560bf88a48463497c29f8537256a131430a8230884b3d54061427b830605e40bf8f8d010e1974779410d84f63ea413d8469084a021c086806501ee12547d6871b1de253bc7be818324d11c6e032871182fe49a224ac4cf092a1a4a13dc27b021919760a48bb284f701949498ba5007203dc1068be904f60b947fe8ff711c6167c9204425821a01941fbc17924d10436234810d010e197462684ef07ee03dc2128d2502aa3a8a212c06501ee122401c9545084a1b849428ec11cde53bc74d818329ae57844218525119a1c42212c06505223182086c06509de0fdc08696ef1f550fde31a8fa8821b03dc0228065099e11a40868ea30b9205e4276806719520a4442388450b825714794887311ca1b44370937d1f5a121c396842507ee3df2212d1530842075e0ce81d705e90fde32882b10bf21ed4bbe410dadde0196234810d038601921c8c6510dc61b1a09bc6f91066219c4ab878b085232e40ed8111026d0da60ce81d705f10cf615885f884e3249c2b7925e830b49243dd85b8821b061413882ad06d2004c72e848d0026133c92d8ff711c61a4c086427184e20ab40c2427184e20614009833d06d20e443708e5d021b043473043918026109419ec4ef08d25e0a138c01301ee361472e82710c75061619e818506d21a6407b820d07210d5629d961c867b061432d836908d2021c07b801309de0cf4700810f190e32240aa8d7e867b004c19e8e0086070c0cad4433d88d2021c009973d1b0906160098e5d189a0cf400983f71c0212341b486510d3203dc1068013099e112c2768c971926390c1aa86d10dc239840c292410eaa235c3da8cf4830b00cc02e848d01ee0834267844b11ca239c46586590eaa20e4a64845d030a020c295852718290fde0098e01067e0da219ec33d0026380407b836908d2021c0098c9902a90da60098e5f06d211a4043801307ee0ab472e43f7802613bc38d810f07ee390a38dc0131c010fde00984cf2e7a0cf42468e5d28064f3447488e3126623540d294050a8613ac3a843698e360da41fb805d091a004c1dc8e0087ef1d640098e0107ee390a3acc0f70026185431d8d848eaf005ca3b47558066232c32c94c90bce164c25747538caa12f23a8c64b05921aac3d385c28e9b194cb5843698e9a004c72f80130cb611a404380f70baa0da4721892724be15749c0474d88d2)))) (q (q (ReplayFast.packedGroup 6 0x3bfc0a8804300f6196c1ce9545026e3f342fc80cf27d504de6a78d4b1e7e05e421485cb03b606748ee82c105ea488413284ad0c9e04dc923411d800a196c04d8fa1250a3bfc0a880431d6a019c01c84ed1a9a354407f865108d2055479f82911ace535c85585f5108e149408e8f29117e3e2c1b48fcd12960cec1b382d104be01bc8a8863905050da60bc96e707790a0e14186c6867713b419d436788420bd41608c4686771b240678736867305e4aa18847108a3ca44398338823b0ac408e433988520be498581da823b0c9c83c40ff8dc61b4432d809b000a112c234811d090e3ad47e680ff01ce00dc14e92c5108e210c4228f29107221cc1aa95451bc258a4117805d00fe4bdc06d8efe81ff196c04d80050dc63f3475a8d51023a121c01586d108d2249c07f96290072055414894d7108e2114794887306a903fe08e84870dc61b4432d809b000a11a449396291d423e9c02295c31e560ce407f8179085232a416088450676477208ec65b0136001475a833f000a1b8c32d869908d23e8401c92851dfe04746f084a500ba4a24073829129ae42ac16e92b9107e210c292852b04c617d446a88391d9a5a744cb89372c6a11ca08ec0051f424a1477f86e31f9a1b440a8811d01ce0a749628847108a3ca4439954506ab3cfc0bc85cb08520da40ed411d80ce00147d092851dfe00e427686e31f9a354401586d108d205541aa8f3f0bea0a446548179085242ac423811d2056149445f8f8b04be51e43c2831107810ce619c8fa6837f07040df8697036a59dcab843559ace3e9c79580ff067205e4654842905822114063833b90e6387a19cc96b1e550bfe163828d2a590ab6009923924bd09463b687f30f3d062e067802881fb47ac364409b81363af407e84c90ca2026c07b84df097903f6700809b800a026c0c5809b055a397426182ff0672412c81a833b16be548c1ed825104ea039c7a38de91fae099c07e433b867240d482584ed1a160944aa587a11fae3e34a4791c886735a947a38fa91bd24cbc78342ff85fe128c33342ffa95253fc03391d702be12ecb9442ad800a3f2207ac0f51f1509fe252890e81fb10a457040f584363d12037c209009e01bc9de823d01fa03cc07a8618848b013cb90411d8dc60ac4328811d06ce17c47548af881370fd404d422fa84237820c5ce5d2e8a3f220a4c4c109be194425e409b8136045e0028e5481ef001475a40f1851e37ea04dc4c10b4d019672b85f91cb5004e32882b10d2100160328005091a133c0788065000a0cec00980650292060c2348005091a133c9bf8087013603dcbb0811680270524032800502fe004c24684cf0e363c220a4cc4d0026001424684cf00ca017404d80f723ca256441f837328fa2354a5d86251d7e3f546b5861524be13143a684eb0ea64922009c065000a0cec002848d099e019400980f1845e44e40c582ff09f9004e0098469000a1234267806526fe021c04d80f72ec203c40c1811786723e32078c01308d203dc04d976101e2001424684cf00ca4dfc04391e5107e1b8446a8fd7280a150c12240f180ca0014016848d01ee133c4ac84fd2c1605bc0c188e7051644b47c6401381e21b4400940f188d2001424684cf00ca4dfc043809b01ee03c408b940b28b620fc2e388d5280a52ec2a1862502923134122925f098a19443a6868d0b4e1e3465a9248848b1a8475e41499fae0cfc760411781363c1c26285a71cdd03c6234848d099e4dfc04386151e0e516c75e85c7036224fc7eb401380ca0014016848d2d7d00160028149022e03c403293d31bd5001600980f7029203c404d82ad022e121c029806508d214ec14c864521de118412280050bea12d442382c121e619ac36886db188e37b2009c14900c6045c07880650026133c6d4827f006a187c96f8ded057f067465f414981ee03c404d82ad057e045c243892700ca37aca01863f2232052215fc0f701e2026c1568355022e121c03284691b2e14ec14c864521de17d4122884721e619ac36d82be848b0364aa180a3010e0ce4122435580ca03c408b84cf1b5200d40bf861f057e0fe208bc0f701360ab42438927022d0ce60a68354855b0ab419c8063077203c46f542ad87ca0ab419c43e587ca026c07880f72ec237a21f2c06505220ce41f280350c410fe60788d9686730ce42e088e5209e1b7c0788de90136131419c85c111ca03c4a3e846b1bd50ce619c83f9099e112c36f842f209d0fe63498339867203c403283f91b320a448fb92911b550fe604d806501ee1854262829123ee49441f2c0f11b510ce60328469010e05e403280a30522019217fc2ef05ca212c86f8ffc845f019402e848d099e20fc42185c11fee20e44728ffd2b462d0a0c5c0652272123426788e311ce3fdc41c941682931b4c03282a501ee083426787310ec20b2444a88e5125e458c98082f72a7e0be4a6d862904d607443eb88850855045e0788de881370524117811702de123403280630772026a08bc48d00ca47944ac8117261905260c5806502921dc4032822f091a133c8f285c111ca13ec2e2883f11aa50142a18959031611a49bf85c7010e1b647518fad0e323eaa117c22f0317062c0328489099e0bfc03284890896133c9ff883f2bc2170447292410b2622b401c88d508da210c46680f7041a069c32785e6829303c403284690292) (q (ReplayFast.packedGroup 6 0x4bf4365425191f209440fd45f980361a3a2f3c16d0036231a2dac347040e04cc11e4537827e14dc14141ab9f2a06aa29bc059091213943289029064a4b8c08080f30656013c8fc801b036a1a3c16a929f0eda4d92244c34f0a6d115eb7182d50d950a0e09f818705050e8ebcf8acf07460ec458e428380b2115c81f80cf009e47e416a828288af0164067804f23f214dc272865120524bb42728059019e013c8fc8537048a122422b453786862f5a244d0e925e2343222bc4e500b204fc067804f23f2115c16a93650ca203f424487bb0b661ed42da8537097611e623c858a8913016416a84e50ca240a411c84890c92552a244c3892e25115e09f8161235d0d067c580f515f22c7c1d28b28857f5b6c5be41f3829a07ca09fc13f0ca2139420b904c82670d240998278827f016409f84e50ca240a4192830925c6013c0c58223068104fe15f813e86c3115c7d0413f80b21394328902906c2013c244826d04de04fc1ae830f2e0d04fe036813e8913013cb41823d0046081c081814f25c90d862728651205201641b0804f2d0612222e6c4311f8a103c9b243d3ab7208f215fc34506a6016420282be81c72ac45598ac7156a0f4c3b380e2882f106c20b86ca857f013c13c92f1047a008cb61810303de0afa2adc56f0ab6477a2dec56f08fd167e814957d0872444c099cfe9026504fe0668555027e57d4092436180b2013c067810323f2411a18ecac315622afc55a872706c20c74450889f1226251c7f08ac10c6643a456287e72bb1122611e8023040e12222ccc5f52ef5164e72d8f0525923e9a2c4c1830302383a29bc68f247241e2299d78500b114c629a94e88a3b060c0c08e16875715442e143a187422f341d58c07074a303224cc56f29551236067804f23f20d04244d2ed020511ae387883e88a3307c3858c1909321f6461043f5a4860d721f2d2d70d1d0e8620e83a117990d96b5385648683033c192932d25ae4b8c2b2868e856f05d41fa42178b92582202cc4b300b1084e8ad956b0735071632886e31296465a0d3c1b30f7e16f202cc0e7038a026c02c8fb480b70654af24059838a0164a508fa080b3071472a81c5056e37840e280591d6a0a749628057108e20fc4158ff7259d016615b8275038a08bc0d3809b2c460a7489c88431072211c43e8f29007e147493a800b00b2016c10b836527c647b42a882c11e7e2b9417a841f06810716073821308d6071422882b71b2e4b142d88551107e37b47fb864907ca4dca109c1c508d6084c2e385c90b8a00dc24685310912134c02b8267258a0a7494e8847107e210c27b8f291fee20e417e91e30e0a01fa298c48f250a13ec02b929c89f74e84737448d9e963a043248267053a015c160902f09ee4a6a109c2b7042609d413385d515cd084e0e2846b056e09d424694a11d4616c413382131f5912360d3848f250a12347408ced053a2b7a246c48f2de210d4370826704263b02244d4a11d4511ae8ac8450877716d424243378a9e155419b41c588a245640e242138ba62b9a0e2c45108d652847218e010912515402b848f0062398471185c710ba565c9c794971c222394473819d038a071c45d88cb107248d4ab496f908ba020c1c58e3704260eea244c48909ca39842ea85510b8e4bcc9a244898bc250d2235c2b71b09114615b846b08a2115413a826704fd11ae04d8dd888a3026ca508f98886b3504a1642b7a6560ada217d341010d10ae24d950888170a74b3342b7a6820ada202c06d217d099613296b887b7010c0c542bf8ac2477a15bc09b1f6a0f6c04d8087056e3ab4073828d058e0afc6048e4c857f00dc96285cd107e3f047fb82bf26c10ade04d8ead01360fe41ed80870ca23e0c16384210c5e0adc57a908f15f10fc616383f087f30a341478f5287b711dc9a083da87eb47bc47f84b687cb0b040ce9360866f139423e87210dc6178488983370e010f6e04d8fb501363934073809b1d5a026c2d883c7976a3f021dec047094214ccb65439382ae508a1c8c5db09d219443718c470f6a0e4412c8f1905a90dce090835c865b45a406a8028854f0c541c982a7065a210a1b4c24f04e50d9e243920a86ab0ac4ab8433f8d160cee2a3907485a314b4736428389d24d94132d15b2b39075e01b80351db904de01a969a823b0d24a51411ba4fa535a08bc2dd25aa046c41f40ff836624ea04dc4b301fe026c0028117078e5d843888efe81ff026c00284b3022e303c7d040c9819253aa04dc005023a03fc243865b0136001423496291d6a3e8413280e705224b1442388451e5220ac43981d72a8a3cfc0bc84290b9604dc0ed8043033a3bfc8ee852d05825cec9184265807200146a68d5102aa011414894d7108e21147948873026e075e9ae8fcc826f3cfc0bc806706aa10a42e581db0e5a075a07fc0ff000a047619f8eb481ff196c04d80050d3211a47d08039250a3bfc07f8de1094a017494480e70522535c85582dd257220fc42185250a56098c2fa88d510723b34b4e899708e6049c2a185850b12174c49b40ff800a196c04d8fa1250a3ad407f811d01ce0a4496290ab108614942958527119a21c407385fb0bea4b1442388bf1e5200141488eff0072027432881371f160adc0c1868f0ef609947e69545000a3cfc210948306cd09961b492bd1e7d04de962884510e6211c4158f29000a) (ReplayFast.packedGroup 6 0x5ac00b8023047e300c2a8877e82230164328868d098a038c27280f9176e427c099837707060e141a3808d2072083432d81df0746456c1cd86cb08a21c2437e82d50a3a150403980c102c204420efcf8b1f221b8408ecb7b16f21f7459d40e3811a139402c80e30356016407c808d023a139407181e503d207b40ef8337250e05b48ad94e483d3016427280f9011a038c0f28337250e4aba08ec11d00b2139407c808d01c607940f481e1066e08e4943830102d907a608e8059011a07e402c808d01c6103421e83750b51047602c84e501f2023407181e503d2047219bc0e3063b1944341851a83e32be43ee8b0683d3016427280f9011a038c0d481e5888238240cd8ab504363c8c0d58ac707622ac46538ac50fba3d2a0d5c6810cfe0cec11c40e3811a03e427280e3035607a46c181e503e20dfc2e691b283d306ac07c808d01c607a40ef81ed23690c36109877507325b8c38141e981f2060470541ab81f2023407184e500b206ac0f481e1061a0b4c24a430da06e1944347830d129a0dd42e6430d8eae4bc40b682130eea10242fd41e9835603e404684e500b208340f490930e5e08e4345818115222ac456291610a8e251c91c889f18562ae20f4c1ab01f2023427280590ca21a3434784c5051607a40fcc16702d20c043ab41e981c6105c0f4843d07020c340c08ba2835703e404680e3035204720d1d6e321761b2a08ec5d503f5046623d847881c71104704819b1c15023604680e309ca03e4371805924de011408c808f00da477c0ab8e090336158455b93db157e2b0c55e8ab909ee0d8208cc08d00da0164022923c811b038c37184e50ca202348238383213e0d3c099408d81f21b8c071811d09ca194481481a303ca10c421c903f176e4b8c04687f508ad023602c86e3023a10c40f28d83035617e408c808c835701643288bb70931068e02c80f90dc6038c08e8651034607b40ef81ab198608e434591ba83571b8c40f881b194e1edc3d887572e3d068e02c86e30be613940d18bb70c11068e07c86e301c60474272865120522edc2f0881f03f2187c2b6877e823b38240cd9127023a382a088d46f0639038e5da80e301f201640cd8bb70dc617cc272860881c70164bc280590dc61a3c32884e5205203e407186210222089c1148349213e068c0d5834f0b6906ae8748390834719440fe8bb70b3d044631084e501f2038c02c86e30ca240a42f9820d0cb606ac19b81a303c210c421c8bb725c6044465385690eae1dfc432411183861a6440a839122b61ec4121877f0c6615742a787130e2a18a41b7969d02222dca1b7cb2f153a2dc45b78b6115a20dbc3a08dc3175d0446b4e8b5516ee2b4c54f811116e918a6574969d15d5068e27286510dc640a40fd881f082e068c2b4875d0efe2edc1ae433781f206ac31084e501c60164371865120521c841c88ca725e2477c07c84e500b2038c2f98bb7066d0e4640f881503c2456c0b69637061e444a0d5c62109ca03e407186e30ca240a40fe843108722edc0d583908c43139407c85e101c70164371868f0ca2196c704819b15222b0c5db80e31556174c55e8621156e441c2ba8ac88c4301f427b8de081c71f0c10682270452427ca2585b501c643a44d2461f9036207c3db918e8c33005c9eb449580b2139424a833f2dd9125602c875702d90606b69849503023842304c65120521e4c3c6821311d9156ea468f8a89e713948fc816d22b6084c365839905a91266a7c81670b3e1d5a186cfad1bda3f342478f0b1f5a5724730413f9f5a123c6f641118222182207cc0f9029a03e40c3813e829730d41868d1b167904fe202813f0dc603e402c814b064a12640fa948103f9126602c814b064a1264279807704f246b2279c4e5082618cc13c855b251d1266244813e8317013c0c5442b95e223cc5774413890a158c24043f589ca0f4e35b842a829710140a543bb851e3e421a0c0392c25052e07c818702950cae27286b70775052e02c804f01f2052c84f83d283e72d343e28b5082970cac3288059009e091407c813f0dc600ac0a5823d207207ca0a5c04f0046081c0a5432b81f206cc02c95f50ca2091407c813f0056013c06791f9239d09963a7960281f3101407c424589ca58546bb40f9827e0164122832501f201dc13c8489235903e609f824500b20cac01580f906ae099482680f3020205b41cc929e84cb03e41ab813f048a0164195802b0ca2106c209917b020246ec33f8779253d03e609f824500b20c94015804f09ca1944132903f1aee413407980f923f20fd2132c059064a099427286511aee00ac192804f019e47e4b894265805613949f18f950d72494a122c13f00b2091424493ee848b186402c804f0ca20d0406791f9208e091424c82650a350d0630c909f00b2013c09f86e30882194430f80cf0a3647e425d867f208e0b5483c84f3093205841d183411f22171c59b8b1305c62bfa30fc02b09ca0164b0a93e30d72237464184850aba091230cc059027e16a611c84898d064b2a09fc405027d0e9624483a528e9122658e83ad16510a0e2d48154827f04fc27286510506122407985368bcf2cec59e87cd168114de20b816d0732084a244c2830ca2139420b909f00b2013c11e80230f7e1b2c208816c85070164244813f09ca1944814853705060c9407992e30bcd094612896e30bf7))) (q (ReplayFast.packedGroup 6 0x1efc2e1411d8efe1394814835d11ee4d6c361845681f313945ae84c901a60234342805905620c841f584e50ca219ec8148bb70c2a17d403280f9072e53a207cc823288215c4071813f03ca164a071c11d01c61f843f38b7e81c72cf43ec8b3e81a71754032c5a3011a0164069833d035a01940688443081a24ea068c37d06a901960698059011a2edc89a82b100ca19fc068970103e10346272832127de46c435b83f32d71019602c808d0562034c5db91350be61394328868f0f321e4438985570efe16ec20b971309ca44d402c808d09922edc06982b10d1e1e642f987910e26155c3bf81ad067a07a4262839d041a196c1aa8321208e4fbc2c3847f0a4a148424380e301a207940328fa701f242aa0d6c08d01a62edc89a81ad01fe07b40f8c4e525c615442dd832b0b7107b602c82b109ca0d54190903327de0cac88141e9926e07b411c41ad80b20234069833d09922edc89a84c505620e742f984e5041a1a3c3cc879103461c4c2ab877f0b76069c0d6835d06aa0c84219904727de07f42c3847f02de149424380d11cc257847d640d181a22d945bc87e91675034606887eb0fca2cf2069c059011a2edc15884e50ca219ec0f48bf1022215443bf938105aa034a0f4c6850cf601640468bb7226a0ac427286510aa21dfc2dd841707e60c84112823506e507967a58fad088e3c2a0f1c9012db6343c3f48b8083c32b1c55e87e3156906be94391ad0b7a148a0d1c9370ebe08e209fc13f1f9906060f88b0482c7427c1a482791fd2093436740f985220192069c0d32eed03ce655977705c20bbc58b40d381a62bb41708b1681c714d429140d385de0b9456d40d196ce41f4591408d80b240f402c84e5011a034402280f30302038c02c811900b219e433e86e308825e1498a80d281c71394068865101f22fc402c806d0232038a07cc4e500b20344022818102c603e20c0c06d2b8215b424d847e82c7016408cc04523a503e6079805901a20234704819b0a664c540368045041a126c04a822b156a2ab45588ac5075a41f2079c40501a1038e022843b22ee57ba069c6e307ea07ea068c08d01a219ec96540d180b2023430984e50ca2038c06980f917e203445db819b210a04440f081df207e06bc0b640d181c603e432884e517e25244069808d00b2013cbd680f305a603440c040f380b2038c069865109ca03e402797ad022203cc5f89029011a0d9402c80e301a6194427280f9009e5eb408880f323f22fc4a489029011a08dc084801f0a622fc40c384410f621b2c3bc816125f903ce07981de81f3038c272865120520164046860701f2058cb558ec881f3016404680f903461594039861306620d141a39315194e139432880e3033606bc03984e50ca205b407e81e3023103e607c808d09ca1944071860701a60e840b08163207e14dc0d7d15b08ad03e602c808d09ca194481481a3176e038c30380d301f2079440d87b103d23b240d741e996661c020f2c5e1033506be02c84e50ca240a440d87b1254a53a20d1c0d301c6016402797ad034603cc02c832509ca1944814808d0aca14dc97141a3811a068c06981af0742016402781e501c506be06980e3011a03e40d78059009e079632880cf02c240fc27941afa30a0164027959b02be47e4b7290bb0c91060602c804f09ca194481486850a8e033c2988108827b2cec2d28b7a81c7034c071813d0ca213945db8111030206ba0efc0172cb906be5568ac305de2aaa09ec0e301a6060409e41a38d0a4b2a09ed17d1559038e0698059009e5eb407140d1864a19442728bf1087604f481481af25c6184c06888f903460942068c65109ca2fc481483250ca24b8c21e856501a231f4a744111a13e0df409940f99f163e440ef86e118962cec58182ed15d9038e272865120524cb424640d3811a1a24965408d81c60164022808d01f2034c18681e5043a044410f806d0506534c65384e504ca15dc1fa81e906025c420f2c1e500b10c3607c80d301c60164022808d061a08fc19b821d063907ee0a581fa863b0c7419dc67f0b450c7602c8045047e008c34b831d04710cde036849b012615b4241431d80b209bc18e87a508810c7602c84e507a607a2186c48901a507a60a581e881a7038c036805901f2034c14194d303ca1a3a141c04504de0de404841e580da0114113923c81a71394071806d04ca016402280f90ca2034c11f802307ca066c14181a909e5034e02c80e3008a03e40f280d3043b474c0cd40d380b20874137804509ca01b4132865101a64864b3b830d082e05a20f2c05901c60446022806d2479038e08880e30cfe4b2a071c0e30ca2139407c8bb7213e04cc0f2819b0352175481941f98bce07e43f387d51701091617883ad164908b62c48f8a83f32de43e88b7c83cb038c32884e500b22edc84f813306ee04442d1868b0c324b5a088c111011a038c0f6903900b219440f281f922b6058c8dd814b0d0607ec1bb822d2dbe09e20fdcf9107762be4b298b0683f303e40f2819b02220234071909f20720d2402c8bb709ca1944122831d035205b400b8023047e0ddc6018fe911ee1c842b1856b03f50796088808d01c607b481c80f900b207a40a5915b03c907a67c8851d03d22ad4563822707622ac20f6d0e90efe15a439041e99f22147455a8ac707662ab20f2d09f0692016432882450912) (q (ReplayFast.packedGroup 6 0x1cdc07e408f8136019411a808b989a34c200cc06500b21944274801901161b8c3da8bf12efa0cf422b893d0ba60712045c5a30116006402c808f0122031e03392bd2c7e1104068844281230164047808b008a00642748065018e1a0c069809108820344221840d03b2158c49d409189d201642ea913501fe0c84a61809081a7016403284e90032022c022808f018e1a0c069844101a25b4422190cd0812103418683d702d1034e047808b00b201942748019008a031c34183912da1031e3288bf10d1e2534158957d066d0246ac69676811f016404580450032019410e86890e961efc3dd94e90442023c1418067257a110c1bf8090811f0884022822506ea178c904408b8b46006427480590ca2022c069837d011e19ec34180f902c606c406340d38116006402c80d30cf61a0c11c91ad06ea58fc22181b10baa031c92640d380ca13142528059035e026c1b28065098a129402c81af0d1209fc57d82ef1695022e03284c5094a01640d7801909d2083432d869901160df4047820f213e0d2413c8b4f168e3fa4121871f03c9023e32881108117019426284a500b206bc00c809b0116083c3418239126e0c040f981f08117019426284a500b206bc00c84e9013619445f8808b0d1e0ac422b95510239022e03284c5094a01640d780190136184c684811c803300643719778803300640ef805905da194411a888900ca026c7e0808b0b461a0c04787490e960b8a047c26d04de019cb1f84e92cee0dc40da85530d7a170a045c09b00ca077c00c92bd00b2194411a88891f82019c274808b0d2a0a2c194408b813601940ef801900b2194411a888905da10fc7e080672c7e1b44274868301161d2c132408b80ce4af404582d30651022e34b8147250e019c0df835527460d7200cc5a303be0ce400c808b011e0164136826f01360194328823511120bb427486831f820c740c0814b0e961efc35b87bb06ba5ac42a982d3036e16ec092856f01aa034a18ec9370ad215ec18e85b90b760fcc8ad40198032168a114c2290e250066176868300b2077c19c826d04de026c0328fc10032052c3a587bf028e45a4973401980b2077c19c826d0ca208d402284e900ca026c3a48937063a08fcabd85f100320cac367439189d2055c2ea913501fe433c2a99676867308d40ef863b0b46019432882ed09d2016411a81df008a35dc04d88890da21a0c34b91ad01220994195c7bf028d0bb604d806509d20164328823511121a3c14582ed03be019c95e8fc10653393479b81fb06560ce2176c0590ca213a40ef806501363f04176826d01fa18e407186ff0ebd0bb604d806500b2194411a8fc109d2077c0228337126e038a11ac2350cf6168a11ac05900ca026c274865120525df43dd94e9104612cc30a85f504690b8e5ef8c8c845309bc1369677298645a47fa855901aa04920efc06505c6016403281af0136077c7e08b35085207b60438f3483bf08a4176832903be07b434185a683db06c484f84e90ca24ed41c881ed06ee1af497d439180b24fbcabb86bd06e50d9634782b106c90dce2ea924c86cb3f047c1832b0f0a3092194c1df065219ec2d3432980b201940d7809b1f822d2c59a87e1169d077e03281df05c7528425241df80b201940d7809b0ca20bb4114820f11122cd45a781df15f60ac47e087e308460ca20efc05900ca06bc59a84e9041a194432d81df05c607b20efcb3503be0b8e35e82e31621083e33d80590c2601940d7820d0136196c107422985da016403281af09d2026c32883650d1e08a4113909f023a16d4874436585da016403281af0136312c08e42ed80b2249c03281af09d219441b2827f166a0bb41b7c68309790bb61768afa86cb06bc196420f899a083a1b0ce351ef64a147734337a5e21d5c11e8737040e03f2198c1af094a0cb659a8ae305e62d2a141d39f05050886022826f04420cb4b3b432b8dc23ed2194cf8b1c6a3a641f8855a8643011433a4265808a08e4b6891ad126e121c927814b04c90c761d088111f050c36328823f21620f82169c28f052238d2141d0650ca212c433d80fc84fb29fc36642659f76394c7cf84351e7909460428f7a846b39347cc92c91df1087632884b10cf65df2107c1f1126e34240ef41fb8b8e3ed20f9c05900ca06bc34786bd16222bec13e8b2a818f103c3a584ed0d1e1af406392fb06fa46b20f8c1ad1f8107b61bb816283d315d492f41e5ad3a2d220efcb4f16422d4459a87630f96083a0d7c487124e58a20d6c1f3169d04765a78b4d16961f647e040f988b2427c1be8fe91d5103ce5f8845680cb4d0403240d38e260ca43cc873e811b01b424d905a80cb19448dd8059011a03cc19e806501a2034c221855103b1019602c808d176e0ac407980650be6139432880f9023a06b433f85510efe09e411c91ad0652099438983972d5506b632890290d1e1e64731411d856213942ab877f04f206ba07cc059011a03cc03282b109ca0c849f780f90cfe154420986b707e6170a07cc0f300b20234158832127de0d2c5db80650be6139434787990f221c4c2ab847f0ade5102079c6512376019427286510cf603cc5f880f90baa110c3ff8b3881f319442728059011a2edc0888bf100ca0ac419081df075216cc0dd845681e719ec07c855100b202345db84e50ca206b43bf82790562047407941ad882e) (ReplayFast.packedGroup 6 0x55c0e7422da74208b2168d3a1061a3c0a0c1cfa505a23e5a09cd2bd26820c8419482d90baa055c0e1807b03060e7421b832f1cae37fc72c86d5059a04e2197c2d906620b2409c86d5061a3ada09ccbff17f62e3c2e7836b121604e44628fea83070ca495e82d9057a060c72b8bb91cb1060e7c58183065d0cc67e78fb917da3ae20d5c44b03550cbe1509341257a3f2c051883f1fee211c87981291d6e44f47db432d9e063bdc73680e11ddd0cae7d18f9717da3a82194d2bd26822ed4190cfd11f76396c5f68eba863b1b647d5430d859a136432582910e623f74426826e860714b489442ff800a3e62176c29d01c10b4689e8ea081ff08b47c58e5505423ed49ff883f1fee0bb41a082d1227a03fa176c313227a3ad2171c197072506560a6819503f9017e79489331fee017a16ac6251ff50afe4588e9e855b00cc35242a7821e365a141c0051d5909fe300965126ad01e61a8834f00f21522005c8df1242002cb4740f781ee3aaa13ec31106c509be000901883eb515c114411f82ae17847a781f503fa10c48b492090976047cb3b426585ba093e17480dc848f581474f42438f422dea11ad2ed176506ae0d5913c84634244472822b800e4d3a0c3c18703e908a60028fbc844b58147564221853e3d7210fd5a918ee0ffa10ec0051c99084e08d8eb6841f09d456c41fbae7a3adc934818302fe3e3432e8f0083e70a44a94415f84ea2bb205fc4a11fca40d4825804d00ce4634857822b201a50ac127815f017d05f60be82a683e31b7c0c1830283d3124c7f28d15190617ac90e41e5a5322db20efc4d31161076691395650a81073636f829f0c0207320e2c2cd260106fe42385c1095212ac87988e517ca48c202fc2a50daa18fc16684d92786309c80c90f7227a4514a9f86a9048e537c02f8407115506d612f8f6a8357215447041818f46188c30b846682d30a943228f85058e5a4488e41638b3a117a0aac3bd0c2218ea0a3c2c905221cc47c441338066123c488413185b22c5a092c26705fd048601b840a823b0f3427f411180263f2a07dc6e101f503fe2968f0281fb304415f40fb8dae3f2a07ccfb901f23e9200cccab01f65ce400c40fb96760b9c58b40f99cb2303c75c40f3800a3f0206dc0051f050356a108dea811f1c7404740d395ee08c2068c5dd0bdd031ea50838e81371d1c47840918076036a047c131185d022e0098d0680df1d1435d40658c8a321202cc35b06ae0b541e1401985d22c3a009c09b00ca022c02c86510032004c371808f0fea01bc0298615012213b4363843f2ec217c40888c3a80df0244009809b00ca022c00c808f0fea1e5c37180590ca213b44a590292efa1b1c2f8806f008a0554b0f843a80df0194009809b0116006404787f50ca21b8c27696e30d8e18e402c977d01a240a44a581af022201bc7cc8e4d250a3be2048c013013601940458019011e1fd4371865109d203ca047c0130dc6402c02c8091011e09b4022809b00ca022c00c80130dc619443a487ef018e13b44a5806726ca1b1cb3b85f102424bf2063c09b00ca022c00c80130fde200c32886e309d21924aa38456811f024402c80130dc6026c032808b0032034c06380910ca2427c04d80650116004c371808f09da04cc1bb80190f2e01643c68213035e12941d38f82811f026c032808b0032004c371809101a601640d78651011e034406384a5166a2d2c7da8d371a763e647568e4d1bb24a141788ade81a7427c1a487ef070a43a47f4824d0d990246048935d0025031e92f80d3124d024604d80650116006402c80130dc6023c04880c700b2004c3718065035e0cc4196925f01a715bc9d740c7811e026c032808b0032004c3cb86e300b219443a487ef018e011406984ed12965b8c36385f10c7208f40378ca681a7016404780c701360194045801900261b8c048c0910d16168a063c0650026016437181af066207a4196401380b240f407d809b00ca022c00c80590ca2031c262925f00a6185400984ed0a8e0ab491c80fd0d020f64069823f2a8a17c475440138136019402c80c70c2a03ec045801900261a0431d80d38c2a014cbb09093047208fc1be80ff0692427c9814013855a004c383876d206e18e413e40c781f6026c032808b0032016406980d5018e03e207ec68104720f640d540d381f6026c032808b0032016427480fd008a035408e826d01a61a040a383d9061a1d2c0929768828f1a04717909d12b641d41864125808a1e643c883d9085a0cbc114411d81aa13a419d811c81fb026c0328059035e3f042528f991f6a39340fd86e1086a2d142ea808681ab1944342851a81a70df406a82b11c5e55f420780d30d99035632880d524ae0f645f8843c81f7016481e84e90136019407c80fb257a019c7e08e4d05220ca207dc09b00ca022c00c833b01f213a404d80650116006402c8651024a09b407d82b101fa034e06990b681f7016407c812504da026c032808b0032023c27480fb0ca240a402280d5043e3f040fc87bf0aed049602c809b00ca022c00c808f09d203e408ec04501220ac4328833f066d03ee328906121460d141aa80fb08ad03e604d806500b206bc07c40ff86960d6c13c40f99f6a37647e08e4d03f61b84280802d2b29035692b8651047e17c407e40d38dfe1c1c3cf40d18992488a048c0450ca2495c94391ad0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d040e74037806e08b404f4037801a1b4404f8037012e004c036808da6820a0a036c06d008a023412f829101e5025e01b809f000a025c08c8eac812f003401b809f008a1b448e984d300722c9c0ef4037813e00dc0098005012e4d047564097a68201b600286b51f7d00de222800d0dda037c36880050bc200dc04b802b00d900de9a08036812f08a48208096806f036c0028bdd043a08a48a58039006e424204fcfa1013e03dc23b810e81ef03dc23b809e81c3003406f82e3008200ac0c980e081ef03dc00686ed01be027c01580f9831201048b384b1096a029c6bb811e81ef003406f809f00820b8c15c8189014d037e37880130ddd017e423805f107d027e04f80df257a3904009832881bf395404f8013001a1bbc2f080df02ae003414886d128be211c79492912cda0d9c12f82fd083a4ec206fce55013e4d0406f40f3a8be079442340df9d6a004c60786b51f71027e00686ed013e043c7d0409f813e046400686f1005601b472a800d0da2037c7d0406d80da126c8ef874f0aaa1c8488985e10a9e1394240886902ae448c119875d04e6026206fcf571f16517c42390f31f924a64ad4409f9caa0cac04f80f31d6d027e0b48fb4812f4a645b08037a532058c9ba400da6820034b9e8096801b00dc04f8013001a03ec06f409f813e025cb9e8eb4813f00dc04b843f006e025c1f48e5502224be47da913d109a17040eb92c5013e05fc76e4097806e004c00692bd012e1b8406fc00505b22c5c16382c91d61025e95e8eb5006e025c81e8e55207a4af418680f8812f025c23b8036812f00dc95e80131caa03dc7d08fb501ce0bb47e54037812e48cc00680370dc203f404b80df0272003401b80fd012e1b84b9e80051c9e3abc26985c729ce0db477d4139801a00dc37080fd012e04e406fcb5f01bd04e6006803701fa025cb9e80051c9e3abc2d88f64806f03f47db8097027203f404b803703f6395a01bc0fd012e3db472b80372e7a084a0b4cbed1d6903f600680970f86055c250938502d2428c14985d501f905a600686dd2d6d03f63e1858d0a721e6c3b68be729ba03f209ac0051c55037e3e187a11f1a1e145bd4097812e037c0fa8194812f0654006809729ea05a204bc00d01be065404b81f3257a04d20acc7811f0904d6a2b86e11d3e171c3c084cf026a056427c4135a8ae04d474f41f3a8ae07ca098c395026107ce00280b10b8e091a04bd4570dc2025a0f2cf2903e5077ea4e8a9a832b037c13f80df032a00149a08f98839f134c0588005057d06569a081952656037cb2780051f0237f20cac0df26564d0400281df1d5905a63e187a101be1e043708b7a81ff05fc3c091f70b56211425696c881bf3f2400686dd01fe055c0ca878102d23bbc0e781972a820a2c06f85d503f9073e3c086dd039d05a607f800d0f02055c36e804103ca05a45bd41e58f863e2c3d0842318365c3418093ce832b03fc006824329ea1b740f241698082064c053815707c60f740838103032a15bc7c340ff81fe4af475a40ffa68203fc72a800d0dba1e040b44243801a1b747c58783039f1f0c12140df839e0f748498b8b173a037c5e841cf972a2fac5e080df07aa302a07fce571f4603ce6078fb6814b1e84b39879a801b03fc00680a528ae03ca07fc5db01fe00320c1c0051f7d025e0f28228801b029400680130306073c0238005257a055c9a0843f0942394c7598fc7012e3da20e7d2bd268200140098fc71ca63e7c35a8eb2830702940068c4d03061284262804708c6182cb6585db02ae316c92487b30f1a205440d875d086245a48574183a68202940c1821c812f0b3436c92c5205e20fc12f8ff7012e015480c4183814a00140068013257a4e84128818303e2073c9428e9e839f134c00282512326055c2ed960b0352073c150836084a3001477e92bd1cd61ad477641f18db23efa0c1c0a5000a003400992bd05a20c34756400d814a09fc0528183000a1b7c95e9341191637f472984d3176a394431f82cd05b20a4cb0289ff001a16544484183814a060c00292bd2682077c75981f106423a620c1d3a1014a060c00293411df63e6c727949d2509060e05292bd2682060c0028312830717549a08157014a4e8495e81830352073a0c1c0051c9a2ed436f8bdd000a060c128836083070a9436f9119095a060a189ce5303be3aca168c3131f3909fe0028db6845b4d0410e4183800a3ef400287890306347474f800d1f39060e00284491daa3efa052c0a51f9904e637b8402826f00fc13f40a5814a176c07fc15727490386053811f0571029672a80a50272004c95e80e11d7605fc16840e1845a176c21b816f234d029609c8013257a029475d830d1fa502960528139257a176c3cb84372d2e206c3d980e1268205546989269195d038607080a502724af49a08eb500263f2c3cb80ff0562166434740ff81fe20fc7fb913d1f6903fe9ff92c51eb5038614880e0814b04e41978f8b00264af49a080ff008e10fc31d84a10bea5b2c292813703ae0a84052883f1fee060c89e8e8f02fa39b20c1c1d71dee05f47b0413783ae3dbc0be8f0281ff4d047c582a100264af41968137107e3fdc07f8182865f3e2c15080e086533a841868fa481c304e497c93410272004c95e80e124ce060a070d341257a03e49a092bd1d6a03847da40f9802603e2190c5db0352) (q (ReplayFast.packedGroup 6 0x36940e6852d1b7e03c46e482af03b20b641498bc880c3084c00282cd014e1b6400d95ab0e8a0184a2c8c54838b52ac90a80550c4a406499081c4842702ac277810f0036365a099c4d1242a52ac312813326424c02099c01d00aa4bac0b340a7815637a400dc0f7015613bc087813318a2123c01984d10db25004a3e88e71072239446590d1162a149422a81290a5a006c1cf83b6803701240c68213019e46dc053805502d6006c1e58e88826713bc0878b151d79018616686d9000a1344224947d077258ecad588e9000201844998911280243dc2fe85f70c5a146490040f7815603dc6c286b50156045627782a681ef2c54277810f05a23802078c2a30f1224b4b2440ab81e200146ec80ab09de004c08a40ab81ee5d7412880f709de40f407886d90992004c1c682d90266121ca558015015619ccb4441338db2134427e88e5079204ca128d4ad09c601cc2a884850c4a121c36c84d109fa209447441a1a032209442941339b7a113c6c7411581e237aa07bc4ef002603c46f580f11b0a00e436c84d1057e121c16a921481e303dc08a80f1091e13bc00981331aae094409984c92a46123c36c8d57010e0014223815b1db504ce09984ef0026060a099c087000a123c36c947d11d23ca409982b3088e43ecb5a8ee681e3045407b80050066123cb5281a109a21b6458a80f12802355c2968e6a8343045407b8005091e13bc0098eb1207a56847b340f1822a5a94019848f0cb6112426886d928fa03c417e4133800a00cc247865b0892134436c947d0266500447288e912660fe4176411581ee06840028033091e13bc0098e5109a21b64a3e8b15280223a46fe852d1e52383408a808704f653c471a427b89de004c00286c51ca1045600280f70342123c27780131ca2134401986d9280214b4afd40f7834203dc13d82a9055a0c4c9f3804b1aae13bc009828d02290ab626886d9091e00cca008b15055209ec29682ad1aae4f9c025815b1cc90ab624784d100661b64a00852d0a4a2c54154827b034237d4aac8b1504f6068436c815b1bf10aa613d80f701e213bc00982a90516068419590fb207a0452154c26705360aa474e82e5055904562478e95022a3b8a154d17105363a72078c1a10066123c26886d9162a5004296828b01e243ec1478e6684f70bbc19780f7091e13bc009827b1aae132458d828d2a460cb213dc03304f60bbc07b828b0342123c2778013066238cc1548e1510ba14b471383292bb90aa6277801327c60c041544331851a03da194c5c5036246d213dc2ef065e0684194827a865f0bbc07b84ef00260a3c7c7432d9e36111c771432b89de004c1478e3a8603139c27780132062591a154c07309ce33ec9f1804f286e4644b6c40f785520c0407b43219fee335a07bd45909de004c0d08e5f207a123c19080f7267649acad08ee281ef13bc009865b01ee111c739432189de004c0d094691cbd09ee0d0848f09de004c13d84a909ea397c15a8d572bee507c0b781bb0c9909ee37086d10342123c2778013064217d413d82b51aae1a3c3cb8f51088e3c42194cb1b06250c86019848f08ba2334473937d1e910c4e277827a860300cc247865b0892134436c947d05fb04cca0088e511d224cc176c88b0c1a0bb2177c48f28fa23a449984d10db201cc273855118f21212176c7250c960bb428c84ae85db222c1648c3705c5068600284ef002606841688fbe83430aa4168829103410b86019848f09a60bb499e82ad11c60b84b8242ed85ca0bbcb4591da8343123c89c8033107e3fdc421883905da595c0d08c5285db13bc0098ebe85c70b8c32384af0d561aa43b485e5115d0b8e3a187450d590b4624782bf89a21c6a154c4ef00e6139c009943885434e846d2429585525a4a13fc4c909d61d4c0dd975f235e4c4c062427b8026397a128c005010e111c77e4247a5321172121c189273508ce74084471cdd084e02495b48403123c7a68447271e4d3478641e9852a080492a945e830b196c0f4417d809a131c2728493030a3f9423e817c83fb0a6488e41fb8f66206a0fad63d227107ce208819482c757340b141e5a2f212120efc4932d79075e0028ddc82fb185c8c4411f823e05f20e7c64b17f906561cd877709790616249827a82fb124c27194af0aa2175490a847d00ee18dc38391b50b7206cc3e09655028a447a0b4c6252429031e26280c682c746bc8ad837282af004c1144139a5ba498208fc4e5092611f408cc4930e4213942ea8551242a069c3188145030a1a6a088c493295e3f9490a807724b903f62498d151fca131c90a83fd1a0903e67f28d150e72131c272847d0cd103de74180131d0903ceae58f9881c31344a928f2c81b7067480040b589a6015c05a819d127d027e36a8129059a24ac44d911680d71024206956880d32154b7a4037806a05f2006c037001a037c01584a102ae178462d847100d601a40d49156812f036c74f408585923afa036c0131f7d00de01b96a5006e515c03682ff013d01b601b8477001a1b4401b80df05c601b4376809f005603e45ee8097007a14b4a00852d2cfa527404286012a0e4d5a04bc0051df101b682184b5096200343768d7701c100de95e809f006e01b400296ce80db027c01b8005012e01b401b830d1f55036e1868f9c80db027c01b800500da025e9a08e9e80db00dc009809f1f52) (ReplayFast.packedGroup 6 0x18400b80a723c2170447288471e5200b4152808f0dbe4f8cb2395cb0d721afc361960b0a0252e489b85c51f5a1dec42b40a7811e029c00b8e42811f018405d802d016a023c0028b271d5902ee053808f043902d6030808f014e0014726802d29723f049ae8017000a01840538e4d23c2170447286df09d600b4a5c8fc10ba6211c8798d391a7a196c27786ed1f7e0394a2391811a8a0b047c1877b0d3e10dc40d81b1103e1ee43ae92fa811f031cad680bb00c2478441f8ff7005a023ca5c849309ca11f408c8cb3016a35ba063c4ef00c2196c36f95ad01c102ee04780a7192a047a047c08f2b5a029c030813101e623942e091e11f023802047c0c700a6083405d80a700c21b7c32d84ef011e029c03080f1005a388c6608e0081e3029c03080f1020a2c9c711410599820182078c0a700c21b7c7008e81054a0284ae285c902f206fa070c6ed05b20412047c48700e6139cb0a903f27c6521c6418cfb04b2048c658951d058203845768c03208e43a41be8b2515422de459d907d011e0ebc12294fd1c45038603e8aa106fe0e1c1bc8b3b16f22c9483e83af17aa058456140c7814e018432d80aa814f005c00280c71f32038426980c7014e001409280f10d823e0c08a85c7078d049605880c7000a018434f822481c3031c0028ead2d4a031c00280610dbe196c277869f01c22f7408a8f8281c30384078c0c7000a018436f865b09de508420180e703da00c407885f5052d03c626380c7000a018436f8fe524a2121c77c812d0265031ea2c80c701e2005c0308cc11e59031e06380f1002e3a8a078c0c701e20494053813100c23e0465a8cb3023104c68cd8060824b03c406384871fca17d4092813100aa5e3408f4131818e121c7f285f501e204940868cb3023d043603086df0219049603086df1d02015c086c4d311bd03c606386b301e203cc47290d1021a018436f8ede821b01847c08e9a81e7018436f90f481e3029c272848708fa070c05d80fc818f52c40638061002e1b7c79685c901e23df4151813081e3005c0638f2d2c2a01cc00280610dbe196c0788125021a3bc409680f30267522487a410d8096348c086909f019e47e411a412580c2005c06380a71e5a03c414982af0b9201cc272865b04be04347788175025a06445cd8b850ace15f423f410d855e58e40cc83270412043411c40f180c2039ca1086df2c9a1132063c0c700e65e340be80a681c3131ca9140c7830a0182053c017000a03847cc80e1018e049409980a70d8200140308d371d5a03c47c14125800a0184092942101ce088475640c781c204cc06396a5014f005c00284ef03da083426880610dbe549447288e921a2222c49980a6818f031c099c18301c3006c0888133002e018436f8ea300ae0b349e584870389006ead6801b0266005c03086df2962083407088e511d24344445893300c2134400b86df000a029a099c0171f55006e27780610cb61bb436f801a826345240bd8e7e824b001403086df1d623d9c02b84d30249029e8038f850e3e1a8ca328203014d045603086df11fa23946a190d1043d039636f8687054a07d48f0884721e6460438f89331e52001436f930105ee098c053caa90c59018600280611bb200140308fbd000a018427780131f7e029c81e80c6814f13bc009800500c23efc05380e5124e121c0028061057e3932072c4ef002600140308fbf018f098407340a780c2005c00284ef1c7e029c7ac80131f3a134436c81af1c922b5a053c4ef002600141308f9c80c3039403080c7014d03e627f8d4501ef134c6cd40e580c237a2053c0171ba1018603080a7189a124c07c80610222029e05380f71d7a134c66b80e5109904160428b1681ef029c277801305b201842498927284209d456d8085858e0212072ce5d019b170495540ab97c60aeca10820e814f56b4030c061002e3ea2030c061207a005c05380ab1c8a351c75282c708d644e2055c017014e13bc00980ab0db204c41ca82d909c6390c1488af50ce60dba055c3951d4e391c02b945d005a1daa053c0171f52005c27780131f56029c00b80cd09a2121c64180ab1c85033600b84d10e36390a055c625005a3fea053c4ef0026005c18e4061802e3ea400b84ef00260b14073401ba842057a00bc0a700c2006c00b8cc11b69029e27780a728b24a0a053c0611f02006a030c0ab002e37a200dc0ab022a005e05580a70036005c030848f00ae134ca978033091e134c00286df0dc2080406682e91d8a2f3c41c819d11ce51b4072855126e63f5a066c05709a6438405b8ff711c651b47a381c927e50186055801b091e3e0403040a78036123c05580171f0200147de84ef1aaa175499d94c90a4a11542a880611faa069c3bf8d65028a470c2c381930092041408380cd06f60d72030d33b2992357c6b18e5d0a5a0b8456f401b803602ac0538c510dbe13bc087848f1d02039c03090f5046638042e488e52c86350c86891f51d35029e055945909de043c14140618dbe00cc247884923c1006e05584ef0c69005e00b80a70036018424381c50d3e5812030c01700363e04053401b815613bc08780a70db2006c07b84d10d323634a92914911ca3644868954d03220b247c282d90b362aba00bc0a7015613bc087801b01ee1a6422a8213059a00149d081a90312059c00b802301ae0184243813318aa))) (q (ReplayFast.packedGroup 6 0x2fb479b4297898a0b6a13dc2e715cd01ae02480cf00d606347bf42298f7e12d426f80cf037a09ec11485070d950a26163936922fd0a1e9b593671b010a0e44a82f684172b5456582f31599022e105808b04a609ee85d957b02d9032614980c884e306441578b9884df0efc059c4b50dce175c3da894101665c6a130c4290f0223ea12cd2e926a901a6af388db00d216fa128c4e90a890916426888b22fd08fe8b483da846b49a408f42339aae1512118c84d203108be26e84bc845b1364167910b05323fca0e7c1cf01cd08ae95883350e7a3442114d1732ad1060630680e680a7014c0c041cf89b2073a0fac1f52791089680d8012844307d42d3421f83ea168a10ed4490025085e37280128427151c3cd420f8476499411f420985b22c4a100cffd03d9046635a811883eb130400941f188420a6c17a41df8062015c13392a083af018c7fe950f109e1e9c46c94730b710016002822e81eb001407a41cd800a2f0a0e4c00516a5071e0028c5c838b00147e741bf800a3f2a0d8c0051ab106be0028f8a832700146474185800a395a0c1c0051a65059e0028f4282c300146ad415f800a38820abc0051cb504fe0028efe827700146ae4135800a3f22099c0051bc504c60028fb6824b00147a04123800a3c02090c0051b9d047e0028f96823b00147d04119800a3caa08ac0051e0504460028da6821b00147074105800a3b3a07ec005198d03e60028fa481ef00146f240f3800a3782078c0051e7d03ae0028fcc81cb00146a840e1800a3ee2069c0051ded031e0028dd6817f00147b040bb800a3ed205ac0051c95029e0028d34814300146f3408f800a36ca046c00518bd021e0028dc080db001478b4061800a3b7202fc0051c59006e0028f6e802f001472a4011800a3242003ceb5000b001c9958007011a001c9a0800500360c340039341000e023c00280170022018436c804509a6549422793e71f0500460088007268200142778017002607c2008c011000e4d040364011811e134c0088007010e017c20293bf0e51017e043808f000a134c008805f294e3d62043c08709a604742e4808e810f001c0439341000e0104047800509a6005ca9288e927ce3ca4b5a8f52810f001c9a0813480bf0484962829d108e20fc7948ff700bd01b6002801b89de01b400bc017003608a202fc2cd228a072c17c401b89de001c00d810f268213bc003800d010e001402f401b800e4d0417f8011800e4d04277801b002600147de80072682001c05084ef001a004404340a1800e087405f80051d5a001c9a080a109de055c00d40a19982023e2778007001a10ba030c22d000d004636f82a50021006e00d932b000d006e00d806109de0034003406180c2005c04780a1000a1a7c0438e990db204ec6a240a1811e021c26880050db2028404e82d32b89028604384d1000a1b64a9288e51116023c05080a7016a113c7a9923f1dcd02d6002844f1c69029e00280a68143021c26880050db254944718ff711d23ca447280891a86023c34f800702ea028405a843f02ea3d4c16690190842486c000800905f2149407540b5810e134400286d92a4a2394445808f014f08341fc91fc8143036404380050db238d40cd82cd2a7a2af41388e2a811f1a7c04384d1011e001465686d90142506cbab8e8d01a639aa050c007181237f2047c08709a21b64a9288e31fee023c10e826f0e51023e604800680cb05542bc8791050d018600384ef002e0184006808680c3172400b800500c23ac4b028fc280c300142e48017000e018475786d91a8a0b3447288e911c617040448f291fee451480c819d00aa000400493a71c9e4eac77d81750942486c29280e9024e071c892825f05f50186002801700bf3304756401b802e060a008d5430b8223942e484ff095212ac0084017a682001a008c007008e550c0bc865e800f001c00b801b1ba1001e00d80051bb2001ca2c801109a6029c00d95ad295e363400a8179002212ac25480a700c20a9436f82aa8023006c0028dd90022001ea2c80070036515410b40118022017c030801b014e424401a93a11162362a02fc0a700c20a9400d86df2b8a22c46c6401180c2029c47e88e5111617049f182c100c9001e00d8011000e134407b40078022001c053800500c20a9400d86df011e315462c81d71b2a24b402f863f0cda1684051408f8022028405a849300360184047811e816b02842498011014e0184152801b0dbe0714ae28d8c8143006c63780a1023e36e2050c0612b8e029a008c007014e001400d80a1016a077c008817f0541004603080a7054a028c42390f3105620fc0088288816b001c0ef869e8143006c00295ad1bb9001e00d8007014256b4b0840a1814e018415286df11fa02d447284ad0b824344336859b0145001e0538061054a006c36f80f911ca170486880a10146001c06394991b36134c05d40c7895a479a05dc061054a006c36f80f911ca170411580a0816b0184053823111f9029e053800500363762005c2c70016401a053d5ad0036029c6bc80612c0a006cad680a7187a172408f8d7a814f029c24994ab1fca01542fa810c814f044400d8c41188603f2047c1c51881006e00b8005011e3e6400b8061014e478441f8ff70036023c7519443033a314c1668fab005a0a9436f965709de15449b994b9027d006e00d84e700e6) (q (ReplayFast.packedGroup 6 0x24240378919223a22b43b289388167303c0244083843e020c7cc8049010602cc07a8dd3022f00b408d40f597da0122041c01f01664e84024808301ea3ef408b804881eb03d46ec814123c2250c41f84b51fee0a7465f408380921294b148b4b017604d40798083054a093a0a7d15d001902ce5e580b282830a8c79b4117828220fca168f4681eb0a64a2f8141107d02ce02480bb17da04d2024c0492742007a035c013026901a626182048093012400f80692e8a390a034c11d009313a40248013042e130471c4049803e01a4024806b026902be163937880d701ac00f8057031a033c9d5816b033a0e2c144406b803e0124035408b81ce1bd46ec40498ba2130c024882309d20634067851b04a25e3cafc816b2256461c1e5853d236d01ae00f80b101661114035813325320a82035c0cf031a05acafc804902a24afc081808b00d65c74aad80f5026a4a6405740f58ba61ed440c40af835e03d43c48c1681174eac0de80cf031a05ac02484e927d20f2c05784b5011635dc11f40b3803e0634afc80f309d216bc25a93ab036e06f4067818d02d601240a884532e16053c95f806b2e3a02cc06f85d30f6a4504b3040b3a05259dc1ae916904ae0954447825c810303d40ec4069816601a404040c98ba213a4155408180f64ff4222827528422ba2034c4e9002e174489580b300f6007c0278b190192045c7268e5d1c46033c02b84e929b201a441a88c922da39840c780808167397471180b327fa111415d8be3160102ce27480b1003e005c2e8912b028a02cc37387a1088205644948d8882b300ac27485d122560984067882302a2501c28f951304da08a4b3b40b38166005a0a2c04f019e5d1c0c796f92e163404185838b033a5b8414340c98ba2208c27484970191045e2e8882309d2121c2458e4d01931544b7092150b721d6c31891a281672f2c6c240818882380a025c37706d1007e10f801e8047121c775401f803e3ea400f8ef10046012c00f811d17da502c41f8ff7108e43cc02b864505323e6424b826f242e3eb2025c0b30046007c2ea808100960aa406484d71f31032699b86d100ae032420e82428167008c00f8081023a174426182bf1e5a130c7cc84e9022e121c1df80b2822f5864b8b40b386663eb2040c01f1c85012e08e801f803e3c1c025801f0046045c0599285016639742ec803300ae49ac469883d0102049c9d240b3a8b202ca08bc04b003e008c08b928501663d1c2a890f9108a42a4b308873033a54e47eb41178096007c0118e5d09860afc059811726623ce208bd32f1e8d02ce2458fbc809704d400fc0b3028a070c00f80230096045ca2c8ef8822f00cc26b848b28760a946648ccd022d012e70882a91df2384490880e7009645520a2c0b3003e13a42e8814502b20aac77c415982b202740348ed112aa07f20acc4870a263b4437389551e150516059801f0046056426182bf1df205140348ed106663c2a0acc01f1c2105162458e11058a3be2059c13f003f02cc0ac82710ba2008c274805700f614b4a0592c9250a05cc41f85f52532121c7fb826f05361544a55872108fa069c00a801f00ea2c641ae814517c2162c1bd823c853703fc7e0415984e2008c05985d109d2015c296940b250a05fc41f8845090e122c7fb902304de0a6c79b933f1f8102ce1388023016651642e884e905aa49ac46890f305b6130c99b89430da205cc0ac8fc085b713a40b98e4c85ab121c245944d1c9902ce13885d109d2008c05982ab892e0a6e2a882aa816702cc99884e902e63cda059c52d090e122c79b8e4d025a05d426183bf01663f02138c02304e251642a8852d01e204b40ba9661016603aa138c02300f658a413885d5017613a40b94271a66203c2130c1b72b1905ce245926b11922354a07854309ae015cb0640ff854a03fa059c5cb04c1008e0118dd1004637a401180b302e6303c6ec4173804602cc6ec80231b5205cc138802309be174414d80690c8a0a4c6f684cb24d50a6e261913e84e3008c6c241418ba2137ca6c8487028105ce079802380463ea4059802302e6544408e417382e604742518bed12aa0b4c7cf4173823a533c721402382e6008c059827122ba0a6a138c0b3004605cc1388fbd09460a8c169c6e7296d0a8e4aa8fc084e3303c01141418ba2137c59684b5028105ce01180b3181e02ea011c0230166533c72e915d1c462f2c36886e702e639320a0c06309ae3fdc46a93551ffa0674160814082e70b1c14989b908523982011c017026a04fc059802302e604dc05f4173804605ca0ecd1c1035d05ce94c866523dd008e011800d01e1008e05d8041004606bc0b984210546018c26b864524b619dc426825f0f12434444588bb0cde4d241e085f520a1008e0208191055e0a4c9b3838b0a5a05d40b582710046035c0ec42d1aa6e430a156c21b17b50a86222800504ea2ba209bc52d026d02ce15682a1268237446f484972d0e20fc7fb85d1295601540598da9054a14b46f680ff8dba03fa059c6e701650ab61509341092e361426182ac858b130c15fc497055b2cb490a86b10a350aae80b92148553130c2ef94bc854f1b4400542a1a68203ca0fdc78f03f507f67308fad250a3c2a02dc015003a016c97140cd8c8a07f2059c0b3289d020e01980570106033441b429da9aa2502034c4df0f6a175c034429b9e8e) (ReplayFast.packedGroup 6 0x624616838b00ca45fc09940658312025c966828b25fe021a013c02700ca122c9d080d280cb015c04884d92406213c46c8065109a232c44582cd006653447b9845d08b6097c2fa852b0a4e03749d081890cc203f461692870c8e0e2c145828481bb4e840304091a7420452013c02701c2135c245926b06422322013c057089213641669203109a214c42788cb126649ac2458027017e077c1338090804f434418380270c7e1b548b191cd0f4e06bc0cb80dd2a3d045e9d0813e8227044c03bc4c300ed044e0988053023600cc0e18011003e045c426884f119620e446c94591c9a0b54a3889971ee6116c935811304d24a2a09dc01f1cbd04c600f80111cbd046e8ae80b3803e3612029c0b328a2014a08bc01f0bd1014e059801f00a5040600f8016816702cc08e40d780ae0b34a8740b381ae130c05940f58e0e016c09840d780ee02ce00f8e42812f062487e866080ef06248b2866080eb125c90a401f861a007a037c4e3075500de0518ff12301007e008801f1f7e05042e884dd006e125c2a8921508fa553c01590a90b72106cb2a90670b16054c784405b892e52ac03b84dd08fa15442e890a90b72106c3e0965525da447a00fc141006e04ec00f805b00de3eaa02dc141006e016c253849d01ea3c3202dc05b003e050403a93a9107e174426e8faf01ea121ca6c40758282174402d801f0916050426e8f712859016e02d801f803e37aa02dc05b028200dc09d8faa80b7025c7a480371e1205042e880b3003e050424b94ab00ee48542e88551029a162c92e914d0a4a137423e8455013a4404874805b1faa4f14073405b8aa205342c5914d295601d403b805b25e206cc0809461126d025e08b8fbe80df122c03782a504c9012e18780d70a7d007e00f86b50095007e04b804b0072115400f811b1f7d025e202804b0d6a115400f809681f310a47d6404b861a004401b8155022a012c07c4155ae2a00440aa8faf26822fb47ce4155802200dc09dc4a71e11012e0a8804306da5cdc250853b003a02640258108812f3c2401bc011006e025c26d80d90aa2174485485b90273106c098c4972956005490a855109b611f488080ff2caa1c348338582824321049d340ffa65211fa059c49709b613042864097802202cc04b8f4901fe025c09080b31b6202cc0088db9062e502a090c011012e02cc7a48037012e5c54059822d1e8d046625f849d165902d625f96f2812f02d405880110232025c01a93a7107e3fdc7fe8011016a02c41ca8119a8a200da064c5ed249102d616386b521f220fc7fb8ffd08aa007c7df4037819200dc059811902e202d435a8234816b032435a80b5006e4d0409040c9802200dc07c80b501ee303c9a080e080cb1d143a384750305011e17381d4806f02d40648037087e03ca01bc1cf016a032400880b302ce058409d80f702e218ec21f84a1008e05542fa801b2d96149401b81af052e15e41cb806501c216dc2258063027102d605a8011240606fa064c011016603240e2812521f220fc7fb813082af00440e28131a4060b340998ffd268204c2064c22d028102ce0648011016606fa0a0c011037d0326a2880c881bb06a4b5c40c98282037400880b1072a03220a0c0dd09ba00446858faa81bb0374059c0b301ff4e64a0540f58982533206ec01101664a1424594591f7d032605984d923b602d642685c1281502ce059800d801a03ca059d15d016602d424e8dd0816b02ccac884bf1ba102ce35a80b308aa007c8ae81be8167115400f8dea815f4e7400e8162814f1b5417c931f22c5023604680a281431b540ad408d8102211a041c3cf235d020616486d521e63ca4415900905ee403c2fa966880f3099c018883910f6086493a40598daa04a4b1996b48023007c008805909be342a02cc0130022007c8f9805928b201e40918711026101e600885d509d213c42a18bb528b2016400f91f30d3201e48f0883f1fee496c05d4079801a071c0468111018e0284152943d09ae018c36e80ff0b5620fc29785290c82190c7fb88d5127202dc23a8919059618aa02fc4930175016600f801100a74e3400b4011803e51440788013026a014c02c801112aa0a94aa1883f1fee03acb308cbf0aa2067405780c680b34d0405d80538022004c0298bed0249014e1fb8011803e51440788013003e004402f84c70d6640d41fe81af0572014c02c830906160d0c1a6843b07450166263851b0cae0ff40be80a700b1017e0088013030a02d42a896610666055a008c0b10022004c00f8469002e013426386b3206a01e428d83fd0cae0ae402c874f036259840404059a4924b845e94011a682007c00881cd016a029c26380828023135c008801f098e12847f285f500b224c40414059802602c40d882a700b100460c980110026061400f84a1008e0ccc322819f02ae017cb308cbf0aa606f41da40838942011c28d846107fa4c9a035c12d08524662024c0d30dea018200fc01f2742012202dd341009e2c642a885d5029a453490a94ab0b16595429e907300b61d7415e81a28093020c064806b0092020c078895528aa03aa041c0b31f3201240598083042e2fb47d440b38106085c3688049016603d43738fbd007203747e040f5816602ea06ec781019901be03184d700721124152943b2156209c06e883f0e4a17dc16588d5060a11b4a3891ff0a2e)))) (q (q (ReplayFast.packedGroup 6 0x3af2023c0011d01009e2608cb6803f13844ae401189c246a2005ce4309163932000c0570092000426e801f0986011c3a985d1004e002c02a913d10a221cc42788d900c60b34008822f012e08cc31e912b0a86503ca498487165a1b44015950f00b61e9c7d68ef10b7e172c06d40578092000426e801f0986011c3a994cf0ba2009c0058055227a214c499884d1196222c6a1844b0cb60b3426c801118c631a46328ded0b961b5c11780970466194c02d854d1b521c4c6e88175096e47bc38a860d010d012600f8001299e13740138055227a21344658047098646e4243849d0092374493582331b51012602a800b004e011c00091b9090e127426e913d109e236441c884d00c6136400f84c325a208cc7788cc900910156023800b0002007c26184dd299e01548dc80d1090e12746ec8f991dd608cc77c4055803e0004a67802700ae37646f686d700a9015e01382cd0016000400f84c32406214c794893300de3f0421486d705f62494133828f00ad01be00085d1004e136400f84c301650156000802709b2125c03a94ab0c4a01540d040478162011c045800100223ef46b0806e811702c402380010116009c901884f11b2357c00585dd016e3e34210883910a63ca442684d92aea012436881191f5102de000801f098602dc11795230c7a067c07340b7804e022c901885312661364000801f09863ef4059d00300ea1b4463c408b803e0004a678de8808f011c045409f8986548c0734047804e18fc36a80d70f4e0b7c31293770016027c00085dd003e130c26e80750b72150c023805781ce548c7c140478002007c261822f09ba009c901884f11b220e402b800b281e039c2d795231dd219c47be812d005e011c03f408b803e0004a6780270016027c6e5801f0002533c00884c32ede548c037808a8163000400f80110ba21bac668409b825a03a202dc4c3093a02ca013c0010136129c02d84d7004e004400f80b11f5600cc245934d179d02c6013800109ba026c03d8011003e130c2d780d48137016c013800b0022000400f84c3013605d4096932f016e3eac117804780021274000801f09862cb401584dd0ba244ac31e84d70896002c00880b11a2a02cc2a3800d0eee0b645d595ed0ac206749aa8259109a21440f38873008e2e4a05bc00b00b6009c02b809b005e04b403f927b106902ce02684630192345204dc0111e11025e26e822f277600342dc405b80223efc02d8000804f00440138dea80db099c0f8400d8ee612f2005c01f001a002a032c31501cd002e005809b00da01940138db502d20b7a005c027012e002c6da8f3709163cb2005c01f009a0004261809b08c617d4036806509b2002a04bc09b00da019426c80270002007c2618097009a118c2fa800a813701b403280270002121c24e80979e5a000400f84c3012236d4901884d21a2548c0948f2281235a14073408f89865332036c06d07a2007a036c0e700ca01b42ff920280db009c6da406580223d22013c01f299e0002005c6d50015007e013806d0002007c05a8e42804f019401340878b1e0b8a032c06d00ca0044000801f1cba397c64b8c93193218fc16686d5013e13649a08e371c9a018c89e81ab2a1e2134429858f0b2243444658933263a1aa40738627028a38448f785fd0df222e4872901480df174426e84970aa246d407f85b9037a03d2013c01f004e388a036c00100da016e24b84db002217442a8921501fe440438391b50b72016c09c406d803e3934036806f0166007c0088e431cbe122c000863f059a1b5426e85d103ad01be032801f1cb901b6a28800080cb004409d80270002174426e84c10a221ba4058801f1c4639842e582cd04110126465844b0066122c0298c45281e265c32c845b0bca04ac04d40018202050400084d900de0192000c001009206bc006806d12423fdc04381571fee0504166809f26820802043c14100da24847fb92030266027c047406d828204a4032404980ca0034078806d010e4d040a0820d059a01240ba801101620242043c06d001a05049bb82cd002202c40478097022101b60068141059a0044058806d010e025e0ba809183224812043c31f00c101b60a0865b002202c403682af05b21bb45dc406f858e4eac9e7819d0716091405c4065800204d2029c48b08b900060298101004e05040329341000201bc426913d017501be15992cd00820b3c058801105b2222c465806f023e30240c681af01a60a3c29691ef201e2f242fa81ff041d01be078888b00824f9c03192cd0566010416784d90162004416c81af051e10848078677161e07fc12f823704761cec68b845321090006032934102820b3c26c8101004e024442680b7227a02e40008009023e07b405f819d181218349d581af111a034c0bd8859060501960328141020240f4043860d111601ba032c141059e02c400882d900f60194080406f8c960b3c26c884d125e02dc89e80b900aa031c0ce84e30aa212149d6806e80a702c400882d9020205041678065087e2c34029409191160602032d03d000a09d456d4053a68202ea013c00d02260402006c113002206fc0068113022d0036006920310a624cc42688cb059a136402980270aa2138c22485d524d6121c90a8625255212b4b9686ae801b044c0064027829e044c02985d50022009c07b80c700c608c407b82cd1116) (q (ReplayFast.packedGroup 6 0x4023803d000e085c37480c700da024402a403d81b6029c01e80070bae137424f403d8002011c00380a70172533c02a8049000e1b9c06380bf00f600f436894470c7e0a648fb80af2219029e05a80db014e000402380570172172c05f852d0b5a240c8a38007299e502c02a40b5816a001a05fc00702de05fca5480548157027403d80aa816f1714a3f40a780ae1e04024407581c203d403a80d2813f0a640aa4081823e142a010c0c70102015404f86d5028e027c06386d501020154152863f00224784423882b005a447488c80a7116a00849f640a7818e027c31f86d50102015400891e1054a211c879866b12663ca4016911d12ce246416486d50c7e029c17c82f709aa0b0a04fc049000e00040408055018e1374023809f0123180c02b4081818e01b40488048803b0c9c04040118022361400e8299017e02dc0008db5003a026c4aa81411bd902de6f580b7003a02fc064892b228e50f4a788da88193007436a863f0cda02fc05b839d000236d4a788da9287a05c4057c8471056051c057926d27da403c213841f2ae6080c441826a816f00046da801d1b9610840bb80a3108e3ca48f48dea803b37a405b801d01cd02de0088d85016e00046da809b0c06032424391b91bd903260008db5013648bc6e882911952211c41593ed07164a1405f96e51b5100760088d85017e02dc079801d24d902de05b8dea803b05e46da84e1016e05bc0d287df018a5d8c00e962b02c902de11080be8153087c097403f832a06e420880c4804b130c0c880a880230374008814501e500460128db501e6130c008810301d20404a91894304361e84220905f016e172c2e88c12804b03cc26180112d4a462c074401181ba37a400886b31ba200fc3008025090e03ea012cdd101e6130c0088205017e13840648db50266143436885c50ba600942968da8804b180414f9357004a234425690f3056e48946d74011817e0a7c0648db501e6130c06e820d002203dc6e886011852121c09986d101fa373431f92072a66368207ec6e70572111422082ac81f7594481040f781ba0834adf401181ba083400895bf1ba100463c480bf01e6130c07b85dd0022509c3688487052903de10680dd019236d4210878908aa18043d08441088a305a064c0f301ba549c07d96a50206032407b8b5f026e374207dc0f309860e7406e820d0572062405640dd813a09fc06e40af85220b240b3409f89821872000c0af02d202e404f80af0001027e057809f00da01540ad84c10bb2137485c850c813f02bc03b8055274205a40ad915d28b2027c07e80ff01f5027e15280b9013e234c8a391e1022d027e04f80bf0916034207fc161022203fa03bc07702b505a6a28815a82cf1cc41414163807200b46e84161a2ba040a0adc0af000d05662248843119a20fc01684d52a1a48320abc033091657fc94a847282ab191494b414f89721f7c0d2801d018a05b4208971e8203053c0438100829f01b408140eda35e06ec7028415018a03b416b40dd80da03720a2c4c309c206ec8d7975f03e603120a0c4e112d904ee3e081c1027504ce270942e81672104aeb402b8ba202cc26e802b0a2102ce059834f06862fe413c84c100560464261834d06a25ba464a96c71a4634e4944811101ce332c027967a8263127405c4117a3ee0322088c48b250901e627584dd000d0196264953300ca01b4b52811680cb01b4264806509c256bc24e87ad2069019604d84c900ca49442fa923f25ee121c009801f051e039c03c888d030206fa032c06d2656007c1ce903d045609d40028add00ca04fa00fc01f009a4f9c00f81af206a044403681af003e13842649556822319f4ad7401f82221944099975d003e01b481e84c91f1e372c07385d10261007e03694ff0ce6007a09dc419018904460888133835e2c6c6ab8117822e03c2039c07303c904c627085110da2056a088c4c900da138425e406d8966031c09982c901ce0444099869905b201b40988267051a09d45e2413380da4114003411180da04c405f406d80da01dc003409f81b649ac05c406d800e01b402384a3000e130ca9982b301ce001c03682b3056a0fec04f86e92a75027e34c82d9056a110410d80d705922fd418a80da80db027c15a82c90c1a409c05f804700da035a04fc2b301cd02460038087813e0834048829f0cb6021c2fa8fe5022100ee01d8267025a4d6402d409f813e04ca09cd42105ed04ce099805901ad04ce03b80468123121c24e8091017104c6a7f800682571cd4109411f897e02e208dc42901d5045e003813f2656047407981171dd5026e04d80f2822f121c94194ad000d0456149808080db224c03640cd8dba0332089c2a50146211c415934703fe43cc80394fd0bea06d2000c00109f5044600091f0820700046cc41018002366a07fc0011d5d03f60008ea481f7000473840f78002364207ac0011d1503a60008d8e81c3000473d40dd800235e206dc0011cdd035e0008e9a81ab000474b40d380023a9a068c0011d5903260008d8a818f000475f40bf8002365a05cc0011d4502de0008d9c8167000465940b18f1207da04dd32b000d025e0bf81c8811704d405d8f93037d021e30d900880eb05e4936406f81f6004c36e8134800f00040034063803a0054081405b805e026a02bc0011d8100de152803680ab000470040498002) (ReplayFast.packedGroup 6 0x57c01a8097013d01b63c086dd02ea172c04d8429025a01b40ee406b8b9601aa02bc0570002020a08ec34b06ae110a08dc2911c4504561ef8440820b00847c140e581d2008a06fc00f1cb903560078e2281a70e7404480a107020f541ee8a9315462a5c55282672db9005e00b94511c850316a10842a8173024ca108ae0816b01c403393ef235a0ddc09840a181f6110a045cf0b1cc24e1c7e0408981f602d203bc03d00c101be05c80c4809b192c34c8033015a397436a804d1a5d018602c80011c4501662e8805880bf097c09386a680b30164000807901fe5d6202cc0010916008479b404d8cb6003c22a804d00be393402e80011c46397c94c85f500f200cc77580591c2238dc0278327011604540a0405f8cb602a4069404d890e0354005401b814604c2007c077007a03c401e813500de03a401e809b01be006c037803d013602b4007802f037d003e0df809b04be034c08e8105009a1b54030848700be4b4441b883b0112222c79486a32d6a003c0ff81af055e5c9411b816f04f9017e04d805d00bd018636a825f01a60474263804d08c634542fa860f0dda03945db9325112a04ccb5a841d035e0abc0a1857303f64922017c2c90daa0bdc44a8897111620e476186a2803700f404d80ad0236006c05081be8037026c00d80610daa0b2401782f7112a225c445883912461a8a08dd4210135037e096810480df00f406981c3023a412c81a954b0236037c59d806f01d500960208024815b02b41498134815b0a4c5f1828b098602b414786fa829b01e403380c3025e011404a80c0829304bca3f414586ee089c13b414397162e241798b868233021408c414190764a8a045c04f0116029c11180ae827f0d1c1a282d6818701e403380c28277019c02180c10186025604a88dd002104ce36a82c905260be203dc07b02b904c603d8278812701ec13a40118126004204ac0950021026604c8010825f128c008412382a20042020c0410021010e0218010808b0114008406780ce004208fd28902ad044e0b78112811b0a44046405580aa564a041c08303350466000959c80a301e402840ed80f203b2087c079021d045e3f78dd48127019c049409580ce0252086c0790b7501a60348002820b000c09f40f58006048a068c00302190336001810480c3000c03040bb881e02d61be8442815755642b08bb28153125c06a408b809e59bc053400d801a043a028c5b30a960312018c14d0172061a002c21703e9000e00180bb000a034c07a811c800f0fbc1f68327057500160028017000602ec003804f002646840684007800200c408e8013000602ec04d80b500f6508413a95d7019a001c14880d5108e0b042b585631e520bd45498ae703a603c2018c00325ea02ea002c06501a6047486280bb000702a404584c724a214ecbc5848701560664b1284010516026c02e8003106e0922001c09b00f60014054808b098e49442fa805100ba112c43c80e70062000c41440ab8152198c04540a9823a034c032808b802e022c08e80d300f202a2045c09b022e022c05541178116045c04d408b800203c404d802d08d2046408f97610a761bb49d38847107e43cc0df81350116050c8c0859716ad047e08c820d000203c404d802d00ba01ec234811d01a6122c32d84a502f24e9caf0883f1086149446a8839119a265c0ab81bf024e150c30185850ba603aa08cc00101e2004c09a895501d203aa08bc05d25ee039c243929c80ab01e402a850e80e7070c10d844115c1001e0398006807f00fc00340ed81da001a087c13b000d040e21280068203053c00340ffae86001a054c0a9000d009e01380068107020c00340fd8422001a07dc861000d03de3ef800681eb56b400340f3a702001a074d35d000d038667d800681bb5b9400340dba6b6001a06bc281000d0356b5e800681a7043c00340d1a86e001a066d3e3000d03267ca80068187030c003407180e2001a05ec0bd000d019e0338006818b031400340c18182001a063c515000d02fe0e080068173069400340b589ce001a058ca99166a01f457040a7814e001a057c007047a4bc41038424814f5b648d684248147001c038824d0a2902461a383530885021e04080858376001a040d03f000d01d6a78800680af226400340558af61142024c57b03f1011e5508a9905e62a4a01ec145000d008e1e2800680435ba4003401d854a1242003c023000e0074ba28054803b00740248021007a031a010c0070d32008400e97150091007600e80570f02008c00384a7017200e4066403d8292001a00ec01d000e1774024821d0dd254ec010401d800e007402a80870986177487180c6803b001c01e84a30046010c8ae85dd094e011c0708179054a028c42390f3010201d40698129003a0352040c00709be1b9c04040478072001c01e84a3004605448ae8047274e0a944238f2905a652dc04c86d104be021417b403d800e177401184a7002200840b186e700020b4caa784870262254c02380d101ce05e49d382a525a65784423884305ba17d429288bf1072097c4cb812728f20c4419380b101ad008e00080470046004401e8bcb000d008e01e80db000e046405c809100aa130c0118b2c8123001c08c80b92e963374068403d81b600040238175007a0044096803d0042085c00386e70da2012402b8781197201b64378f84807b))) (q (ReplayFast.packedGroup 6 0xc64131889d114e00846a44023a8a203e4006401580063eb2006c00101e200a41ce8015001a388a00ad4511e5a01640018015098204bc0114015802a0a4406182c100f2019c060802b28a2009466f8f2f025e025409d80451d963c547ff91f6804b04bc00a829100f2019c06080c3005600946798095027601141688ed2804b0054148807900ce0304061802b004a00d40228cef012900d6015807919b204ec1688ec6804b005406182c10c8a07a200ac029004a01e403380c1018600aca288c811c3a04bc00a8095027638940228e07026e3862014c0f10ba2000c0148f4a8063000c7a54029804e5144796802919a20182014c6e90dce3c8c03b824128a23cbc79881291256451c89c80d4804f01e403380850181008e59686e91e9500560018067002a01e401580c30982030459686e919f238a40208094802b01940af401381664a02006c01f001d00161c084428007000c03c800d0516004c05684c1000a005403380c301c2464401180990afe0522011c001002a00d406140158f86000c00680ad0982008c0098015000201e4013808900ae0312013c7c30006003405684c10046004c00a814b00d615ec2bf8093284202c457887cb15e50056009800d0516000c0138015015a130434a865502010056001802900620054063803580260034145800300f21f0c05684c1000a008c09f80a1029500c60138013001a0a2c0018079015a001405380a3006100a6013800d0516000c3e18051126e08e2013c00d0516000c00980790f8602b426080050c26008c01a8027002a031c081813f005203dc04840298f86425c01440358f86000c00680ad0982008c009828b000a01e4051875f0206019c00d837d0295009e00180790026003414580ad000a13043e180270206469449b803506ea11bc03780a0806b1f0c00180230053004c0a54027800601e400680ad0982184c038835b040e012c0144013801a0a2c0018079002602b401a80c90146009c01f80a6804f1f0c01a834720c20004048800301460d6400680ad0982008c013828b00264114022804f00f607e40f185090106388a01fc0790c0d00d600680ad00f20a2c00986070063089405a8102804f0a440064013801a02b40018013098204bca66401380260004006811b0006172c04994210ba22b9a009c00300f2003405684c10a8e000414587c31fde465400f8015022a33541ce80c7251a0e92006c003001a177c0188042801b00d400187c3001a1304011802700261a040244013804e1f0c001800d0982008c00980550a1201aa013c7c30006003426080230086004401a80790882022402b80bb05620312006c00d0006010c01a802b00f21f0c013954b01f6024408e92ed00c6035a013c00d0026010c01a87c3001e009c3d083e7019a033c0f740278086004c007800d006a00fc2ba8581019e026a006c013006a1f0c49b8027001a55b401fc0030f86038c0a58505004500363e18035001a009e1ea8440801b000c01384c10f8624dc01a8079007e0f8c071814b042e003201fc003098201e401f8118804f00f400140138006023c0018043006a01e43e1809f00ae004c036857f00d6009c289406d8086000c03c809f0f86015c00980cf006a01b45968513098215c403e809b819a042203ec0030086004401a87c32ada026c051814480db010c00180790022027c3e18057002600d43688051016210a4711802700d615c449b80430006033c0088107021205bc00a804f1a7e031c42382c11e5204e2013c72b0d020292009c7c3000601e404f80570086004401a80270ba2004c036805100fa02bc2b680bf021902be02887490056514403c92ed01921f0415d825b064e013c057407d80065144058842900c24f745a78aa500fa2bc204fc0430f86000c04f801300ea01b615e8034804f17440368026813f000c021803500f21f0c04f80bb03c607e410a81eb0d02141c067812b0216033602782ba81770f74220409f8006010c0088035005601e43e181ad029603ec2208091023a0224976809f085500460978010813304bc04c409f80fa034c553409b8136027a02bc3810141010e01a80bb0086015a024c0030092564a05dc03500061f0c05d85d1004d01260248b2c8177000c01e87c300021104704819b000617440f0409f827a2bc41798b3e813704f43f087c71681025e00782bc810710a40584027a11a009c3d0406d87c60f9c06d802b0e96004c3b6810f0f3603243df87350e660d7415d8107070633f2035c06b16822cfc3e48b3680d701ac5c187e316d501ae3e587d716d1010e15a800e8023048c021801080a3028c0158749070a006c0a68272806b000c0288b0900d62be43ea87cb0fae1f445818b0715fe2c148ea857f0a1200d2035c0511612000400180790f860284044837f070200d458287cd0f9e2c0c2848afe80a3000c3e180230002000c03c87c300a22c0c282806b15f202ec050837f006901ae00180511606141c57f84c10fd21f8c0354051800613040288af90fce1f84035cb05022e2c1a028c001000601e43e1855f017602841bf8b05006a1f942818afe806b2a5456c8afb00fa0262011c079001a01443df86052b25004e03c84c1001a014410e40038006004c0114003801e000c0c280f50002026c03581248007003c00180d112aa000406640038dba003c001800100da) (q (ReplayFast.packedGroup 5 0x4600d8010806b00d400840038006022a024c0610021006605b801080170064005404780f203fa022c2d30021001e0038146808701e407d40418982004201fc00703b500f600383c0807700647d540158032005201cc0031ed100de2e88010805f177400840258006004406f802f004a01747eb85dd2bae20fc42188d51072233408f854301e500be0438fbc804b3ea400cd4510023039400180ea801b02e4003c0e50006001c0754009a8be210c4668839005a122c4cb82dd241a017c95c400780120034003821b00320094004800d000e086c034802900060024006800704360064193801128a200b49d388431072233401580211f5900ae0018fc0804300b40098053132e017c90640198006001ca288fad01ce000c00c80090022001c01092891f81009605580fc8037000c24b8fc08033000c004800d000e086c0348e60800f00643748007001a002421080751f19001e00d82c1001a002400880190dce1ba421086d1083a00948f0884721e6001c7c7863f00564602003c011054a47844238f2905ee5084027882b21e6027432282851f0a044c1c5877b000d009600480190dce1ba40089451007a397c0548e430016013200dc00d0012006437386e90842006c01e9451002200840128fa91f7a39740198121132d0096010802500ea38da012c01128a200b49d38179108620e40128fab132e3efa012c0110c7e00dc012802ba8a204140ac8f7c804b0a940179421009e0c9c046401b804a00340e9800900221774589801b04f50096006812700321ba4004801128a210743ae802b07120c8c1928421004900ae3ae8377001200340e985dd01b2108402140198bba002406c800d084200ac0a9875d007e0bac01c801906ee01040e98c0100762fda020cb9100762e3201cc009007e0bc42ee841d00561d7440f8153001a108406c8039154601140208142808b0ddc01d8a9680730034210800901b2074c01c837700872d9c01d8b22807f00240158153001a177455081d316c900ae0048011005604c404980710496062a01dc0032a5500ae004841d0bba59c4015800d0076207400c8419007207440e9803f008a02f40218046808b00340e5841d0415010e077825325d90106ac780dc807f1074705403b801a177420e803903a652dc2c0804680732b9c1798b648033107400c40098012177400480e901d900d626086e92b2500967c68093088a5084a0c8ae8801300342108009004a003c014c0031cc10096001801f1cc1008e0018f0a8013000c011800d083e10842138291004e3c2c001942d1086216441c81790072504429690c3025a5d2c01d805b08ca0024065872700fe) (ReplayFast.packedGroup 4 0x27000600540438001000a4784423802d000e000c004965b0071002600280072512039a003c087000a002400380030056000c08880228013000c00a40078002001415280030cb6001c82f87a1012e2c1a003c327010e000400282a5000600ac0048014800b000432d800f0052000e0018007000a005a003c001000a03a4003803a800b000400591e110862334002800d008a021c00094212532004c00e8fbe801b00cc0008487048d0016074800b013a01240bc800d0002478442188cd1072211c45f82a5002200140108311064e3e3c3c4803c8023021c0088000801b021c000800b001a00467df80078daa001a006c111000a3c22005c0010cb6003c043800b009200bc77580471c21001600091e1108e43cc31f81592301000e000865b001d000600f80250082006c0068001006200a4aeb8179108a21cc001801100560064040819d007d000e00f800d0002009400d80292bae210c4668839107e23540188033000a11a402e848b132e4834001811f024e14940108543006e4d42006c02500360052002c0250126508400d8001001a1104021800508860dfc1ba839d15de0d7c5498add22c21c744a3889f063604b4018401f804a007c81e839d2842024c00d8073000200c200dc02f0069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41244 : (runProg 6 (evenMask 217) (s41244,get4 s41244 0) p41244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h47 h52 h72 h77 h85 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u111 (R u101 (R u77 Z2317 77) 101) 111)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s41244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3301,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4408,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),Z5569,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,(R (R Z6897 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R Z163 u8 8),Z3508,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4704,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1814,Z6044,Z1814,Z1814⟩,⟨Z2794,(R (R Z7078 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z504,Z3747,Z504,Z504⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4807 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6369,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z7269,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z690 46),(R (R Z4012 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1427 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2269 108),Z6722,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3172 46),Z7697,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4480,Z913,Z913⟩,⟨(R u24 Z1620 24),Z5751,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2592,Z6938,Z2592,Z2592⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3568,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1109 24),(R (R Z4747 u8 8) u72 72),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 Z1859 108),Z6100,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2815,Z7129,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),Z3810,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1344,(R (R Z4828 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u121 Z2100 121),Z6538,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),Z7435,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z747 u13 13) u47 47),Z4084,(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨Z1502,Z5127,Z1502,Z1502⟩,⟨(R u46 Z2345 46),Z6753,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R Z3208 u110 110),(R (R Z7744 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z4564,Z935,Z935⟩,⟨(R Z1656 u88 88),Z5958,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u37 Z2706 37),Z6993,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3613,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1148,(R (R Z4763 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1934 101),Z6194,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2847,(R (R Z7169 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u108 Z595 108),Z3841,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1377 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2168 u110 110),Z6591,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7465,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u111 Z770 111),Z4228,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1526,Z5188,Z1526,Z1526⟩,⟨(R u111 Z2433 111),Z6798,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3259,(R (R Z7793 u52 52) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z990 24),Z4636,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1760,Z6000,Z1760,Z1760⟩,⟨Z2764,(R (R Z7033 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R u24 Z1202 24),(R (R Z4788 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1988 101),Z6313,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u24 Z2879 24),Z7212,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u77 Z647 77),Z3879,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1395 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2253 108),(R (R Z6690 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩,⟨⟨Z806,Z4316,Z806,Z806⟩,⟨Z1543,Z5462,Z1543,Z1543⟩,⟨(R u108 Z2480 108),(R (R Z6859 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z4424,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5632,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2567 u52 52),Z6906,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3517,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4720,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1819,Z6064,Z1819,Z1819⟩,⟨Z2798,Z7084,Z2798,Z2798⟩⟩,⟨⟨Z509,Z3763,Z509,Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4812 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2054,(R (R Z6388 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u121 Z2940 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z699 77),(R (R Z4028 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1446,Z4955,Z1446,Z1446⟩,⟨(R u108 Z2273 108),Z6730,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u46 Z3178 46),Z7704,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4516,Z921,Z921⟩,⟨(R u24 Z1626 24),Z5849,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2613,Z6945,Z2613,Z2613⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3574,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1113,(R (R Z4751 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1879 37),Z6130,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2829,Z7136,Z2829,Z2829⟩⟩,⟨⟨Z566,Z3816,Z566,Z566⟩,⟨Z1351,(R (R Z4838 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u46 Z2124 46),Z6562,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u57 Z2956 57),Z7444,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u111 (R u77 Z754 77) 111),Z4108,(R u111 (R u77 Z754 77) 111),(R u111 (R u77 Z754 77) 111)⟩,⟨Z1507,Z5155,Z1507,Z1507⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6760 u52 52) u116 116),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3232 u47 47),(R (R Z7763 u52 52) u116 116),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z954 27),Z4580,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5963,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),Z7000,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3632,Z406,Z406⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R Z4767 u8 8) u72 72),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1941 101),(R (R Z6217 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2855,Z7191,Z2855,Z2855⟩⟩,⟨⟨Z602,Z3860,Z602,Z602⟩,⟨(R u91 Z1381 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z6599,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7484 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z784,Z4260,Z784,Z784⟩,⟨Z1530,Z5422,Z1530,Z1530⟩,⟨(R u46 Z2450 46),Z6830,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3267,(R (R Z7812 u52 52) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1006 24),Z4656,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1765,(R (R Z6016 u52 52) u116 116),Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z7043,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z481,Z3694,Z481,Z481⟩,⟨(R u24 Z1208 24),(R (R Z4793 u8 8) u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6333 u52 52) u116 116),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨Z2899,(R (R Z7244 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z3883,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u27 Z1399 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2257 108),(R (R Z6694 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3117 57),Z7538,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z813,Z4340,Z813,Z813⟩,⟨Z1547,Z5503,Z1547,Z1547⟩,⟨(R u57 Z2497 57),(R (R Z6878 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4444,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5735,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R (R Z6913 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨(R Z188 u72 72),Z3525,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z4733 u8 8) u72 72),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z1845,Z6072,Z1845,Z1845⟩,⟨Z2802,(R (R Z7091 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u27 Z518 27),Z3778,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,(R (R Z4816 u8 8) u72 72),Z1307,Z1307⟩,⟨(R Z2061 u72 72),Z6497,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2944 121),Z7292,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 Z705 77),(R (R Z4044 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R Z1470 u13 13),Z4976,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6737,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3193,(R (R Z7729 u52 52) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4532,Z926,Z926⟩,⟨Z1642,Z5871,Z1642,Z1642⟩,⟨Z2632,Z6956,Z2632,Z2632⟩⟩,⟨⟨Z300,Z3579,Z300,Z300⟩,⟨Z1139,(R (R Z4755 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1889 101),(R (R Z6153 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2833,Z7143,Z2833,Z2833⟩⟩,⟨⟨Z582,Z3823,Z582,Z582⟩,⟨Z1356,(R (R Z4845 u8 8) u72 72),Z1356,Z1356⟩,⟨(R Z2141 u44 44),Z6570,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2976 121),Z7451,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u111 Z759 111),Z4132,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1513,Z5163,Z1513,Z1513⟩,⟨(R u111 Z2415 111),Z6784,(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨Z3239,Z7767,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z971 91),Z4596,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5986,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2729 101),Z7007,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3639,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1193,(R (R Z4778 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1961 37),Z6222,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2859,(R (R Z7198 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u108 Z606 108),Z3864,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1385 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u108 Z2201 108) 111),(R (R Z6616 u52 52) u116 116),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,⟨Z3052,Z7488,Z3052,Z3052⟩⟩,⟨⟨Z793,Z4280,Z793,Z793⟩,⟨Z1535,Z5439,Z1535,Z1535⟩,⟨(R u111 (R u108 Z2466 108) 111),(R (R Z6844 u52 52) u116 116),(R u111 (R u108 Z2466 108) 111),(R u111 (R u108 Z2466 108) 111)⟩,⟨Z3271,Z7816,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z4672,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1788,Z6023,Z1788,Z1788⟩,⟨(R Z2779 u38 38),Z7050,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z488,Z3718,Z488,Z488⟩,⟨(R u24 Z1216 24),(R (R Z4797 u8 8) u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2016,Z6338,Z2016,Z2016⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7253 u52 52) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z682,(R (R Z3980 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1403 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2261 108),(R (R Z6699 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),(R (R Z7561 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z822,Z4364,Z822,Z822⟩,⟨Z1551,Z5507,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z6882,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z4464,Z906,Z906⟩,⟨(R u91 Z1597 91),Z5747,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u116 116),Z6932,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3550,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1105 21),(R (R Z4740 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1851,(R (R Z6088 u52 52) u116 116),Z1851,Z1851⟩,⟨Z2806,Z7119,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3786,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,(R (R Z4823 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u57 Z2070 57),(R (R Z6518 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2948 57),(R (R Z7407 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z714,Z4064,Z714,Z714⟩,⟨(R u77 Z1489 77),Z5093,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u46 Z2336 46),Z6745,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3202,(R (R Z7737 u52 52) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z4548,Z931,Z931⟩,⟨Z1651,Z5943,Z1651,Z1651⟩,⟨(R Z2644 u116 116),Z6989,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3596,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z4759 u8 8) u72 72),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1896 101),Z6162,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,Z7150,Z2839,Z2839⟩⟩,⟨⟨(R Z590 u44 44),Z3835,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z4853 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),Z7458,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u77 Z764 77),Z4163,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1520,Z5175,Z1520,Z1520⟩,⟨(R u111 (R Z2429 u109 109) 111),Z6791,(R u111 (R Z2429 u109 109) 111),(R u111 (R Z2429 u109 109) 111)⟩,⟨(R u111 Z3247 111),Z7774,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3415,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1733 u38 38),Z5995,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2740 101),Z7014,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z459,Z3645,Z459,Z459⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z4784 u8 8) u72 72),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z6296,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u24 Z2869 24),Z7205,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u108 Z610 108),Z3874,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1390 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2209 111),Z6620,(R u111 Z2209 111),(R u111 Z2209 111)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7522,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z800,Z4300,Z800,Z800⟩,⟨Z1539,Z5454,Z1539,Z1539⟩,⟨(R u111 Z2470 111),(R (R Z6852 u52 52) u116 116),(R u111 Z2470 111),(R u111 Z2470 111)⟩,⟨Z3275,(R (R Z7851 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z139,Z3489,Z139,Z139⟩,⟨(R (R Z1040 u88 88) u116 116),Z4688,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1801,Z6034,Z1801,Z1801⟩,⟨Z2790,Z7071,Z2790,Z2790⟩⟩,⟨⟨Z497,Z3724,Z497,Z497⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z4802 u8 8) u72 72),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2032 u38 38),Z6348,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2929 57),(R (R Z7261 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z3996 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1423 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2265 108),Z6713,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3155 u109 109),Z7565,(R Z3155 u109 109),(R Z3155 u109 109)⟩⟩,⟨⟨(R Z827 u72 72),Z4384,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5521,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2548,Z6887,Z2548,Z2548⟩,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3302,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4412,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1570 27),Z5587,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2562 u52 52),Z6898,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z164 u8 8),Z3509,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4708,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1815,Z6046,Z1815,Z1815⟩,⟨Z2795,Z7079,Z2795,Z2795⟩⟩,⟨⟨Z506,Z3749,Z506,Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4809 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2048,(R (R Z6385 u52 52) u116 116),Z2048,Z2048⟩,⟨(R u121 Z2935 121),Z7270,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4016 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1428 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2270 108),Z6723,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3173,(R (R Z7701 u52 52) u116 116),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,Z4492,Z914,Z914⟩,⟨(R u24 Z1621 24),Z5752,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2593 u116 116),(R (R Z6942 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3569,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1110 24),(R (R Z4748 u8 8) u72 72),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u108 Z1862 108),Z6110,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2824,(R (R Z7133 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3811,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1345,(R (R Z4831 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2112 u109 109),(R (R Z6554 u52 52) u116 116),(R Z2112 u109 109),(R Z2112 u109 109)⟩,⟨(R u57 Z2953 57),(R (R Z7440 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z751 77),Z4088,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1504,Z5129,Z1504,Z1504⟩,⟨(R u46 Z2348 46),Z6754,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3209 u110 110),Z7745,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z4568,Z936,Z936⟩,⟨(R Z1657 u88 88),Z5960,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u37 Z2708 37),(R (R Z6997 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3616,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R (R Z4764 u8 8) u72 72),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1935 101),Z6197,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2850,Z7171,Z2850,Z2850⟩⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨(R u91 Z1378 91),(R (R Z4859 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z6594,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7466,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,Z4232,Z777,Z777⟩,⟨Z1527,Z5190,Z1527,Z1527⟩,⟨(R u111 (R Z2434 u109 109) 111),(R (R Z6802 u52 52) u116 116),(R u111 (R Z2434 u109 109) 111),(R u111 (R Z2434 u109 109) 111)⟩,⟨Z3264,Z7794,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3436,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z995 24),Z4644,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1761,(R (R Z6013 u52 52) u116 116),Z1761,Z1761⟩,⟨Z2766,Z7035,Z2766,Z2766⟩⟩,⟨⟨Z475,Z3689,Z475,Z475⟩,⟨(R u24 Z1203 24),(R (R Z4789 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6314,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,⟨Z2887,Z7213,Z2887,Z2887⟩⟩,⟨⟨(R u77 Z650 77),Z3880,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u27 Z1396 27),(R (R Z4884 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2254 108),(R (R Z6691 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),(R (R Z7535 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z807,Z4320,Z807,Z807⟩,⟨Z1544,Z5463,Z1544,Z1544⟩,⟨Z2481,Z6860,Z2481,Z2481⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z4428,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1584 91),Z5648,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z6907,Z2573,Z2573⟩⟩,⟨⟨Z177,Z3519,Z177,Z177⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨Z1822,Z6065,Z1822,Z1822⟩,⟨Z2799,Z7085,Z2799,Z2799⟩⟩,⟨⟨Z510,Z3764,Z510,Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4813 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2058,Z6390,Z2058,Z2058⟩,⟨(R u121 Z2941 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z700 77),(R (R Z4032 u8 8) u72 72),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1447,Z4962,Z1447,Z1447⟩,⟨(R u108 Z2274 108),Z6731,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,(R (R Z7708 u52 52) u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨Z922,Z4520,Z922,Z922⟩,⟨Z1629,Z5851,Z1629,Z1629⟩,⟨(R Z2616 u52 52),Z6950,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3575,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1114,(R (R Z4752 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1880 37),Z6134,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2830,Z7137,Z2830,Z2830⟩⟩,⟨⟨Z570,Z3817,Z570,Z570⟩,⟨Z1353,(R (R Z4839 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u46 Z2134 46),Z6566,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2973 121),Z7445,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,⟨Z1509,Z5158,Z1509,Z1509⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6761,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3233,(R (R Z7764 u52 52) u116 116),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),Z4584,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5969,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7001,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3633,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1154 24),(R (R Z4768 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1957 u110 110),(R (R Z6218 u52 52) u116 116),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨Z2856,Z7192,Z2856,Z2856⟩⟩,⟨⟨Z603,Z3861,Z603,Z603⟩,⟨(R u91 Z1382 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2195 u44 44) u47 47),(R (R Z6613 u52 52) u116 116),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7485 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z787,Z4264,Z787,Z787⟩,⟨Z1531,Z5427,Z1531,Z1531⟩,⟨(R u46 Z2451 46),(R (R Z6835 u52 52) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3268,(R (R Z7813 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1013 u52 52),Z4660,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1773,Z6018,Z1773,Z1773⟩,⟨(R Z2776 u38 38),Z7044,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,⟨(R u24 Z1210 24),(R (R Z4794 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z6334 u52 52) u116 116),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7245,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z3886,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u27 Z1400 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2258 108),(R (R Z6696 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),(R (R Z7542 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z815,Z4348,Z815,Z815⟩,⟨Z1548,Z5504,Z1548,Z1548⟩,⟨(R u121 Z2516 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3310,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4448,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5736,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6914,Z2585,Z2585⟩⟩,⟨⟨(R Z189 u72 72),Z3545,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z4735 u8 8) u72 72),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u108 Z1846 108),(R (R Z6085 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2803,Z7092,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z522 27),Z3780,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1319,(R (R Z4819 u8 8) u72 72),Z1319,Z1319⟩,⟨(R Z2062 u72 72),Z6498,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2945 121),Z7400,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,(R (R Z4048 u8 8) u72 72),Z708,Z708⟩,⟨(R u77 Z1476 77),Z4977,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u46 Z2330 46),Z6738,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3195,Z7730,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z4536,Z927,Z927⟩,⟨Z1644,Z5872,Z1644,Z1644⟩,⟨Z2639,Z6957,Z2639,Z2639⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3589,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1140,(R (R Z4756 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1890 101),(R (R Z6154 u52 52) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,Z7144,Z2834,Z2834⟩⟩,⟨⟨(R Z587 u44 44),Z3824,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1357,(R (R Z4847 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u108 Z2145 108),Z6571,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2977 121),Z7452,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u111 Z760 111),Z4136,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1515,Z5165,Z1515,Z1515⟩,⟨(R u111 Z2418 111),Z6785,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨(R u111 Z3240 111),Z7768,(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z973 91),Z4600,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5990,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2732 101),Z7008,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3641,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1194,(R (R Z4779 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1962 37),Z6224,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2862,Z7199,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z607 108),Z3866,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1387 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6617,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7513,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z796,Z4288,Z796,Z796⟩,⟨Z1536,Z5441,Z1536,Z1536⟩,⟨(R u111 (R u108 Z2467 108) 111),Z6845,(R u111 (R u108 Z2467 108) 111),(R u111 (R u108 Z2467 108) 111)⟩,⟨Z3272,Z7817,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4676,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1789,Z6025,Z1789,Z1789⟩,⟨Z2783,Z7051,Z2783,Z2783⟩⟩,⟨⟨Z491,Z3719,Z491,Z491⟩,⟨(R u24 Z1219 24),(R (R Z4798 u8 8) u72 72),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2017,Z6340,Z2017,Z2017⟩,⟨(R u57 Z2917 57),Z7254,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z683,(R (R Z3984 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1404 27),(R (R Z4894 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2262 108),(R (R Z6700 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),(R (R Z7562 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4368,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,Z5508,Z1552,Z1552⟩,⟨Z2537,Z6883,Z2537,Z2537⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3314,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4468,Z908,Z908⟩,⟨(R u91 Z1598 91),Z5748,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2589 u116 116),Z6935,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3551,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1106 24),(R (R Z4741 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u108 Z1853 108),Z6090,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2807,(R (R Z7124 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u91 Z544 91),Z3787,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1330,(R (R Z4824 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u57 Z2074 57),Z6522,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2949 57),Z7409,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z723 u110 110),Z4068,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1495 u85 85),Z5095,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2339 46),Z6746,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R Z3205 u110 110),Z7738,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4552,Z932,Z932⟩,⟨(R Z1653 u88 88),Z5953,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2646,Z6990,Z2646,Z2646⟩⟩,⟨⟨(R Z326 u5 5),Z3599,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z4760 u8 8) u72 72),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1899 101),Z6166,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2840,Z7151,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u44 44),Z3837,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1368 27),(R (R Z4855 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2158 108),(R (R Z6587 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2981 121),Z7459,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u111 (R u77 Z765 77) 111),Z4180,(R u111 (R u77 Z765 77) 111),(R u111 (R u77 Z765 77) 111)⟩,⟨Z1521,Z5176,Z1521,Z1521⟩,⟨(R u111 (R Z2430 u109 109) 111),Z6792,(R u111 (R Z2430 u109 109) 111),(R u111 (R Z2430 u109 109) 111)⟩,⟨(R u111 Z3251 111),Z7775,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z982 91),Z4620,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),Z5996,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2753,Z7015,Z2753,Z2753⟩⟩,⟨⟨Z462,Z3651,Z462,Z462⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z4785 u8 8) u72 72),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z6309,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2873,Z7206,Z2873,Z2873⟩⟩,⟨⟨(R u108 Z611 108),Z3875,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1391 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2250 108),Z6622,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3094 108),Z7523,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z801 u8 8),Z4304,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z5458,Z1540,Z1540⟩,⟨(R u111 Z2471 111),Z6853,(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3276⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R (R Z1041 u88 88) u116 116),Z4692,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1811,Z6041,Z1811,Z1811⟩,⟨Z2791,Z7072,Z2791,Z2791⟩⟩,⟨⟨Z498,Z3743,Z498,Z498⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z4803 u8 8) u72 72),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6358,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),Z7262,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 Z687 46),(R (R Z4000 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1424 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2266 108),Z6716,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3158,Z7688,Z3158,Z3158⟩⟩,⟨⟨(R Z828 u72 72),Z4396,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5538,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2551,Z6890,Z2551,Z2551⟩,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3303,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4416,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2563 u52 52),Z6899,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z165,Z3510,Z165,Z165⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4712,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1817,Z6058,Z1817,Z1817⟩,⟨Z2796,Z7080,Z2796,Z2796⟩⟩,⟨⟨Z507,Z3756,Z507,Z507⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4810 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2049,(R (R Z6386 u52 52) u116 116),Z2049,Z2049⟩,⟨(R u121 Z2938 121),Z7271,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z692 u13 13),(R (R Z4020 u8 8) u72 72),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u91 Z1429 91),Z4906,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2271 108),(R (R Z6727 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u46 Z3174 46),Z7702,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z918,Z4500,Z918,Z918⟩,⟨Z1622,Z5784,Z1622,Z1622⟩,⟨Z2594,Z6943,Z2594,Z2594⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3570,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 Z1111 24),(R (R Z4749 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1867 u116 116),Z6114,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2827,Z7134,Z2827,Z2827⟩⟩,⟨⟨Z560,Z3813,Z560,Z560⟩,⟨Z1347,(R (R Z4834 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2117,(R (R Z6556 u52 52) u116 116),Z2117,Z2117⟩,⟨(R u57 Z2954 57),Z7441,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u77 Z752 77),Z4096,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6755,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R Z3210 u110 110),Z7746,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4572,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1658 u88 88),Z5961,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6998,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3619,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R Z4765 u8 8) u72 72),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1937 101),Z6200,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2852,Z7172,Z2852,Z2852⟩⟩,⟨⟨(R u108 Z598 108),Z3858,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2191 u44 44) u47 47),Z6596,(R (R Z2191 u44 44) u47 47),(R (R Z2191 u44 44) u47 47)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7467,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,Z4252,Z778,Z778⟩,⟨Z1528,Z5313,Z1528,Z1528⟩,⟨Z2435,Z6803,Z2435,Z2435⟩,⟨Z3265,Z7795,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1000 24),Z4648,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1762,(R (R Z6014 u52 52) u116 116),Z1762,Z1762⟩,⟨Z2768,Z7039,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,⟨(R u24 Z1205 24),(R (R Z4791 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u101 Z1996 101),Z6317,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2888,Z7238,Z2888,Z2888⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3881,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1397 27),(R (R Z4885 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2255 108),(R (R Z6692 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3111 57),Z7536,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z809,Z4324,Z809,Z809⟩,⟨Z1545,Z5488,Z1545,Z1545⟩,⟨(R u57 Z2490 57),Z6861,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z4432,Z883,Z883⟩,⟨(R u91 Z1585 91),Z5661,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z6908,Z2574,Z2574⟩⟩,⟨⟨Z181,Z3521,Z181,Z181⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4728,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨Z1825,Z6068,Z1825,Z1825⟩,⟨Z2800,Z7086,Z2800,Z2800⟩⟩,⟨⟨Z511,Z3775,Z511,Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4814 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2059 u72 72),Z6394,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2942 121),Z7290,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z702 77),(R (R Z4036 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u21 Z1449 21),Z4966,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2275 108),Z6733,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3186,(R (R Z7727 u52 52) u116 116),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z4524,Z923,Z923⟩,⟨Z1635,Z5869,Z1635,Z1635⟩,⟨(R Z2618 u52 52),Z6951,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3577,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1115,(R (R Z4753 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z6136,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2831,(R (R Z7141 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z576,Z3818,Z576,Z576⟩,⟨Z1354,(R (R Z4842 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u46 Z2135 46),Z6568,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2974 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u111 Z757 111),Z4116,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1511,Z5159,Z1511,Z1511⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6762,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3234 u47 47),(R (R Z7765 u52 52) u116 116),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z4588,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5970,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7005 u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3635,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1158 24),(R (R Z4773 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1958,(R (R Z6219 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2857,Z7193,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z604 108),Z3862,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1383 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R Z6614 u52 52) u116 116),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7486,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z789,Z4272,Z789,Z789⟩,⟨Z1533,Z5431,Z1533,Z1533⟩,⟨Z2455,Z6837,Z2455,Z2455⟩,⟨Z3269,(R (R Z7814 u52 52) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨Z1786,Z6021,Z1786,Z1786⟩,⟨(R Z2777 u38 38),Z7045,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z485,Z3708,Z485,Z485⟩,⟨(R u24 Z1212 24),(R (R Z4795 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2000 101),(R (R Z6335 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7248,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),Z3888,(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u27 Z1401 27),(R (R Z4890 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2259 108),(R (R Z6697 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),Z7543,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z816,Z4352,Z816,Z816⟩,⟨Z1549,Z5505,Z1549,Z1549⟩,⟨(R u121 Z2519 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3311,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,Z4456,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5737,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z6915,Z2586,Z2586⟩⟩,⟨⟨(R Z190 u72 72),Z3546,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1101 21),(R (R Z4736 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1848,(R (R Z6086 u52 52) u116 116),Z1848,Z1848⟩,⟨Z2804,Z7093,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z528 27),Z3783,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1324,(R (R Z4820 u8 8) u72 72),Z1324,Z1324⟩,⟨(R Z2063 u72 72),Z6501,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨Z709,Z4052,Z709,Z709⟩,⟨Z1477,Z5052,Z1477,Z1477⟩,⟨(R u46 Z2332 46),Z6739,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3197,Z7731,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,Z4540,Z929,Z929⟩,⟨Z1645,Z5918,Z1645,Z1645⟩,⟨(R Z2641 u116 116),Z6983,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3591,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1141,(R (R Z4757 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1892 101),(R (R Z6156 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2836,(R (R Z7148 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R Z588 u44 44),Z3830,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1358,(R (R Z4849 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u108 Z2147 108),Z6572,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2978 121),Z7453,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 Z761 77),Z4156,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1516,Z5172,Z1516,Z1516⟩,⟨(R u111 Z2427 111),(R (R Z6789 u52 52) u116 116),(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨(R u111 Z3245 111),(R (R Z7772 u52 52) u116 116),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨(R u91 Z977 91),Z4604,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5993,Z1712,Z1712⟩,⟨(R u101 Z2734 101),(R (R Z7012 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3642,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z4780 u8 8) u72 72),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z6230,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u24 Z2863 24),Z7200,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z608,Z3868,Z608,Z608⟩,⟨(R u91 Z1388 91),(R (R Z4871 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z6618,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3074 u52 52),(R (R Z7518 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z798 u8 8),Z4292,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,Z5443,Z1537,Z1537⟩,⟨(R u111 (R u108 Z2468 108) 111),Z6847,(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3273,(R (R Z7849 u52 52) u116 116),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3475,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4680,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1791,Z6027,Z1791,Z1791⟩,⟨Z2784,Z7052,Z2784,Z2784⟩⟩,⟨⟨Z495,Z3721,Z495,Z495⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4799 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2019,Z6341,Z2019,Z2019⟩,⟨(R u57 Z2924 57),Z7256,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u46 Z684 46),(R (R Z3988 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1421 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2263 108),Z6706,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3144 121),(R (R Z7563 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4372,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z5510,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z6884,Z2541,Z2541⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z4472,Z910,Z910⟩,⟨Z1606,Z5749,Z1606,Z1606⟩,⟨(R Z2590 u116 116),Z6936,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z247,Z3563,Z247,Z247⟩,⟨(R u24 Z1107 24),(R (R Z4745 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z1855 108),Z6094,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2811,Z7126,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z546 91),Z3789,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1331,(R (R Z4826 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u57 Z2076 57),Z6533,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2950 57),Z7410,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z724,Z4072,Z724,Z724⟩,⟨Z1500,Z5098,Z1500,Z1500⟩,⟨(R u46 Z2341 46),Z6747,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3206,Z7739,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z4556,Z933,Z933⟩,⟨(R Z1654 u88 88),Z5954,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,Z6991,Z2700,Z2700⟩⟩,⟨⟨Z343,Z3602,Z343,Z343⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z4761 u8 8) u72 72),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),Z6174,(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,⟨Z2841,(R (R Z7167 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z592,Z3839,Z592,Z592⟩,⟨(R u27 Z1371 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2159 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2982 121),Z7460,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u111 (R u77 Z766 77) 111),Z4216,(R u111 (R u77 Z766 77) 111),(R u111 (R u77 Z766 77) 111)⟩,⟨Z1524,Z5179,Z1524,Z1524⟩,⟨(R u111 (R Z2431 u109 109) 111),Z6795,(R u111 (R Z2431 u109 109) 111),(R u111 (R Z2431 u109 109) 111)⟩,⟨(R u111 Z3253 111),(R (R Z7791 u52 52) u116 116),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3420,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z4624,Z985,Z985⟩,⟨(R Z1735 u38 38),Z5997,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2755,(R (R Z7031 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨(R Z1199 u88 88),(R (R Z4786 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6310,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨(R u24 Z2874 24),Z7207,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,⟨(R u91 Z1393 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2251 108),Z6624,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3097 108),(R (R Z7527 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z803 u8 8),Z4308,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,Z5460,Z1541,Z1541⟩,⟨(R u108 Z2478 108),Z6854,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3277⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨(R u21 Z1044 21),Z4696,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1812,Z6042,Z1812,Z1812⟩,⟨Z2792,Z7073,Z2792,Z2792⟩⟩,⟨⟨Z499,Z3745,Z499,Z499⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z4804 u8 8) u72 72),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6362,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),Z7263,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z688,(R (R Z4004 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1425 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2267 108),Z6717,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u46 Z3166 46),(R (R Z7693 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R Z829 u72 72),Z4400,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z5540,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2558,Z6892,Z2558,Z2558⟩,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3304,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z859 65),Z4420,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5606,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2565 u52 52),Z6902,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3512,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4716,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨Z2797,Z7081,Z2797,Z2797⟩⟩,⟨⟨Z508,Z3760,Z508,Z508⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4811 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2051,(R (R Z6387 u52 52) u116 116),Z2051,Z2051⟩,⟨(R u121 Z2939 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 Z698 77),(R (R Z4024 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1430 91),Z4937,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2272 108),Z6729,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u46 Z3175 46),Z7703,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z920,Z4512,Z920,Z920⟩,⟨(R u24 Z1623 24),Z5803,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2606,Z6944,Z2606,Z2606⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3572,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1112,(R (R Z4750 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1878 37),Z6126,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2828,Z7135,Z2828,Z2828⟩⟩,⟨⟨Z565,Z3814,Z565,Z565⟩,⟨Z1350,(R (R Z4836 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u46 Z2122 46),Z6558,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2955 57),Z7442,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z753 77),Z4100,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1506,Z5146,Z1506,Z1506⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6756,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3211,Z7747,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),Z4576,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨(R u37 Z2712 37),Z6999,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3620,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z4766 u8 8) u72 72),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1938 101),Z6201,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2853,Z7188,Z2853,Z2853⟩⟩,⟨⟨(R u108 Z600 108),Z3859,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6598,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7483 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z783,Z4256,Z783,Z783⟩,⟨Z1529,Z5314,Z1529,Z1529⟩,⟨(R u46 Z2449 46),Z6804,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3266,Z7796,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1001 24),Z4652,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1763,(R (R Z6015 u52 52) u116 116),Z1763,Z1763⟩,⟨Z2771,Z7042,Z2771,Z2771⟩⟩,⟨⟨Z480,Z3691,Z480,Z480⟩,⟨(R u24 Z1206 24),(R (R Z4792 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1997 101),Z6318,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2893,Z7239,Z2893,Z2893⟩⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z3882,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u27 Z1398 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2256 108),(R (R Z6693 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),Z7537,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4328,Z810,Z810⟩,⟨Z1546,Z5490,Z1546,Z1546⟩,⟨(R u57 Z2493 57),Z6862,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3308,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z4436,Z894,Z894⟩,⟨(R u91 Z1586 91),Z5732,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2577,Z6909,Z2577,Z2577⟩⟩,⟨⟨Z187,Z3524,Z187,Z187⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4732,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨Z1831,Z6070,Z1831,Z1831⟩,⟨Z2801,Z7087,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z515 27),Z3776,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4815 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2060 u72 72),Z6494,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2943 121),Z7291,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z703 77),(R (R Z4040 u8 8) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u21 Z1456 21),Z4975,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6734,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3188,(R (R Z7728 u52 52) u116 116),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z4528,Z924,Z924⟩,⟨Z1636,Z5870,Z1636,Z1636⟩,⟨(R Z2619 u52 52),(R (R Z6955 u52 52) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3578,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1138,(R (R Z4754 u8 8) u72 72),Z1138,Z1138⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6138,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2832,Z7142,Z2832,Z2832⟩⟩,⟨⟨Z577,Z3820,Z577,Z577⟩,⟨Z1355,(R (R Z4843 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u46 Z2136 46),Z6569,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z2975 121),Z7450,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z758,Z4120,Z758,Z758⟩,⟨Z1512,Z5162,Z1512,Z1512⟩,⟨(R u111 Z2414 111),Z6763,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨(R Z3236 u47 47),Z7766,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),Z4592,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5974,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7006,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3637,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u21 Z1164 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1959 37),(R (R Z6220 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7194,Z2858,Z2858⟩⟩,⟨⟨Z605,Z3863,Z605,Z605⟩,⟨(R u91 Z1384 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),(R (R Z6615 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7487,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z790,Z4276,Z790,Z790⟩,⟨Z1534,Z5432,Z1534,Z1534⟩,⟨(R (R Z2460 u44 44) u47 47),Z6840,(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨Z3270,Z7815,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1029,Z4668,Z1029,Z1029⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨(R Z2778 u38 38),(R (R Z7049 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z486,Z3716,Z486,Z486⟩,⟨(R u24 Z1214 24),(R (R Z4796 u8 8) u72 72),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2011,(R (R Z6336 u52 52) u116 116),Z2011,Z2011⟩,⟨(R (R Z2910 u88 88) u116 116),Z7249,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z671,(R (R Z3976 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1402 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2260 108),(R (R Z6698 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),Z7544,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z819,Z4356,Z819,Z819⟩,⟨Z1550,Z5506,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z6881,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z4460,Z904,Z904⟩,⟨(R u91 Z1596 91),Z5741,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,Z6916,Z2587,Z2587⟩⟩,⟨⟨Z191,Z3547,Z191,Z191⟩,⟨(R u21 Z1102 21),(R (R Z4738 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z1849 108),(R (R Z6087 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2805,Z7118,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z531 27),Z3784,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1326,(R (R Z4822 u8 8) u72 72),Z1326,Z1326⟩,⟨(R u57 Z2067 57),(R (R Z6517 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),Z7403,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,Z4060,Z711,Z711⟩,⟨(R u77 Z1483 77),Z5088,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u46 Z2335 46),(R (R Z6744 u52 52) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3199,Z7733,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4544,Z930,Z930⟩,⟨Z1648,(R (R Z5938 u52 52) u116 116),Z1648,Z1648⟩,⟨(R Z2642 u116 116),(R (R Z6988 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3593,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z4758 u8 8) u72 72),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1894 101),Z6158,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2837,Z7149,Z2837,Z2837⟩⟩,⟨⟨(R Z589 u44 44),Z3833,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1364 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2152,(R (R Z6585 u52 52) u116 116),Z2152,Z2152⟩,⟨(R u121 Z2979 121),(R (R Z7457 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u111 (R u77 Z763 77) 111),Z4160,(R u111 (R u77 Z763 77) 111),(R u111 (R u77 Z763 77) 111)⟩,⟨Z1518,Z5174,Z1518,Z1518⟩,⟨(R u111 Z2428 111),Z6790,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3246,Z7773,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),Z4608,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5994,Z1726,Z1726⟩,⟨(R u101 Z2738 101),Z7013,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3644,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4782 u8 8) u72 72),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z6294,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u24 Z2868 24),Z7201,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u108 Z609 108),Z3873,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1389 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2207 111),Z6619,(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7519,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z799 u8 8),Z4296,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1538,Z5452,Z1538,Z1538⟩,⟨(R u111 Z2469 111),Z6848,(R u111 Z2469 111),(R u111 Z2469 111)⟩,⟨Z3274,(R (R Z7850 u52 52) u116 116),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1039 u116 116),Z4684,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨Z2788,Z7068,Z2788,Z2788⟩⟩,⟨⟨Z496,Z3722,Z496,Z496⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z4800 u8 8) u72 72),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2028,Z6343,Z2028,Z2028⟩,⟨(R u57 Z2926 57),Z7257,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z685,(R (R Z3992 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1422 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2264 108),Z6712,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3149 121),Z7564,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z826,Z4380,Z826,Z826⟩,⟨(R u27 Z1558 27),Z5514,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z6886,Z2547,Z2547⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4476,Z911,Z911⟩,⟨(R u24 Z1614 24),Z5750,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2591 u116 116),Z6937,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3564,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1108 24),(R (R Z4746 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z6098,Z1857,Z1857⟩,⟨Z2813,Z7128,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z550 91),Z3791,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1332,(R (R Z4827 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u121 Z2093 121),Z6534,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z7434,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z729,Z4080,Z729,Z729⟩,⟨Z1501,Z5120,Z1501,Z1501⟩,⟨(R u46 Z2342 46),Z6750,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R Z3207 u110 110),Z7740,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4560,Z934,Z934⟩,⟨Z1655,Z5955,Z1655,Z1655⟩,⟨(R u37 Z2703 37),Z6992,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3603,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1147 u88 88),(R (R Z4762 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1932 101),Z6178,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2845,(R (R Z7168 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨Z593,Z3840,Z593,Z593⟩,⟨(R u27 Z1372 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2163,Z6590,Z2163,Z2163⟩,⟨Z2998,(R (R Z7464 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u111 Z768 111),Z4220,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1525,Z5187,Z1525,Z1525⟩,⟨(R u111 (R Z2432 u109 109) 111),Z6797,(R u111 (R Z2432 u109 109) 111),(R u111 (R Z2432 u109 109) 111)⟩,⟨(R u111 Z3257 111),(R (R Z7792 u52 52) u116 116),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z4628,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5999,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2758,(R (R Z7032 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨(R Z1200 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),Z6312,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u24 Z2875 24),(R (R Z7211 u52 52) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u77 Z645 77),Z3877,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1394,(R (R Z4881 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2252 108),(R (R Z6689 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3100 u116 116),Z7528,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z804,Z4312,Z804,Z804⟩,⟨Z1542,Z5461,Z1542,Z1542⟩,⟨(R u108 Z2479 108),Z6855,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3278⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3496,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1046 21),Z4700,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1813,Z6043,Z1813,Z1813⟩,⟨Z2793,Z7074,Z2793,Z2793⟩⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,⟨Z1254,(R (R Z4806 u8 8) u72 72),Z1254,Z1254⟩,⟨(R (R Z2035 u8 8) u38 38),Z6366,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7268 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 Z689 46),(R (R Z4008 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1426 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2268 108),Z6721,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3167,Z7696,Z3167,Z3167⟩⟩,⟨⟨Z830,Z4407,Z830,Z830⟩,⟨(R u27 Z1565 27),Z5568,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2559,Z6893,Z2559,Z2559⟩,Z3300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41244 ok41244)
