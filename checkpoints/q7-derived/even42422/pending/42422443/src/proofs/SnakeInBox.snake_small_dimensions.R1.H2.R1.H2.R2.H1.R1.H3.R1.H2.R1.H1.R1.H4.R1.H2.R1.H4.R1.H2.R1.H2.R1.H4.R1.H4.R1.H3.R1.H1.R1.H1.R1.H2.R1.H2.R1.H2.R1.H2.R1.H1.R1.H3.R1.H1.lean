import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41572 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16175079617) (lf 8781532969282489057306) (lf 90119)) (node (lf 1008911880453079192) (lf 1144021519011135528) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95509714830349899516968988) (lf 9372081013107238862932) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040483) (lf 1112519963803762768) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3211569) (lf 7231970443788607258660) (lf 221195)) (node (lf 10920724719606218129416) (lf 139649520484396) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115557105825) (lf 76973800472588) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040943843) (lf 7231916385199915925512) (lf 16040943843) (lf 16040943843))) (node (node (lf 18143619768329) (lf 3211615) (lf 1071960072789737532) (lf 18143619768329)) (node (lf 1450033) (lf 9297915703657241051164) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 10738393120) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 8781388846397831544844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18144022454287) (lf 10604339230) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466535) (lf 9297942726354516951070) (lf 1466535) (lf 1466535)) (node (lf 1007707) (lf 14898937907) (lf 1007707) (lf 1007707)) (node (lf 2023655) (lf 122055320911886) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 3211529) (lf 8191093047033168429088) (lf 1597575)) (node (lf 55528894341157) (lf 1144021520219095098) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472861) (lf 693629112828510216) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789637) (lf 8707493781512778776584) (lf 15369789637) (lf 15369789637))) (node (node (lf 1215988393071165446) (lf 3178813) (lf 107763951239216) (lf 1215988393071165446)) (node (lf 1417261) (lf 12885884992) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 738668407637180430) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 1062924286098456584) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12416393353) (lf 3506535) (lf 8707863116264642429008) (lf 12416393353)) (node (lf 106114751783081) (lf 8855220867485170778140) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670280) (lf 1112503467907874848) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16174948529) (lf 8781496932788888633356) (lf 16174948529) (lf 16174948529))) (node (node (lf 88521357615247) (lf 14227767307) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639529) (lf 7084360464600666636328) (lf 8120639529) (lf 8120639529)) (node (lf 8389402709) (lf 135801497763888) (lf 8389402709) (lf 8389402709)) (node (lf 16980599003) (lf 8781532962685419290638) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221798021) (lf 3358995) (lf 7231970441589584003104) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 92369446043676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 936823494652878856) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 6493947543058389352456) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10403111059) (lf 3293509) (lf 130855037943876) (lf 10403111059)) (node (lf 130304007577741) (lf 131956697071716) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 936826795805245454) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574827) (lf 8190993956846249820172) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 120407194837147) (lf 3539313) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482931) (lf 8265096193911231774748) (lf 1482931) (lf 1482931)) (node (lf 1745107) (lf 846775147242684452) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 6051225688587089690638) (lf 2007219) (lf 2007219))) (node (node (lf 8191075032088930599054) (lf 983107) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11585104751532957909018) (lf 1008898683561574440) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 1062952878165819452) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599021) (lf 90170288537626) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1122313) (lf 3440927) (lf 8781713116566119088160) (lf 1122313)) (node (lf 15503515811) (lf 94569274638376) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 1112479277309526028) (lf 1581121) (lf 1581121)) (node (lf 131956832239816) (lf 8781370829800298774536) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1677910035) (lf 3342673) (lf 8191237171017337569328) (lf 1677910035)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794255) (lf 1112496870435356698) (lf 1794255) (lf 1794255)) (node (lf 140203773452463) (lf 6493974566855176880140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214830093) (lf 3391869) (lf 2214830093) (lf 2214830093)) (node (lf 466995) (lf 8486529180390187106332) (lf 466995) (lf 466995)) (node (lf 15101255881) (lf 11812134960) (lf 15101255881) (lf 15101255881)) (node (lf 7852564565) (lf 8707583856803861233678) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625612834976808796184) (lf 1080949679992627228) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860085) (lf 864793391090106426) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 114357195898950) (lf 6510338129) (lf 6510338129)) (node (lf 17114816703) (lf 130852219371546) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 286739) (lf 1144052859925168320) (lf 1071941381092065306) (lf 286739)) (node (lf 6644080675) (lf 1008913530458210348) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472891) (lf 9372081028500401651824) (lf 139101174472891) (lf 139101174472891)) (node (lf 106993846205060452603936802) (lf 1071978765091717214) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1155085) (lf 3391797) (lf 8781532974780047196196) (lf 1155085)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 12953526449) (lf 936825696293617676) (lf 12953526449) (lf 12953526449)) (node (lf 68727060930667) (lf 8781442887394336833544) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1261038683667218440) (lf 3375457) (lf 8191291225207982391364) (lf 1261038683667218440)) (node (lf 62125695688745) (lf 7822194192156302082076) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972559) (lf 1112485875721568288) (lf 14966972559) (lf 14966972559)) (node (lf 16175194289) (lf 9395814412) (lf 16175194289) (lf 16175194289))) (node (node (lf 52229017165847) (lf 13087604776) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023615) (lf 9298239963929923944478) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 15838576691) (lf 14967070931) (lf 14967070931)) (node (lf 1693419988264583224) (lf 792711604440793102) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597587) (lf 3178765) (lf 103364830920736) (lf 1597587)) (node (lf 95119098552483) (lf 131954818023435) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905906333) (lf 738665113665699848) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 6051171642093026263048) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 3326269) (lf 129754184122416) (lf 783713206178758790)) (node (lf 33538393350157) (lf 15034024032) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377247941) (lf 12013649934) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091565) (lf 8707863076682223829000) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780617) (lf 3178861) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607913) (lf 7822257242551085383708) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933395) (lf 1062937480976498720) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 8707745985290935238668) (lf 958547) (lf 958547))) (node (node (lf 122606352326807) (lf 14362894422) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622745) (lf 7084387486198430908456) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489043028) (lf 1062946277069520944) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 17114816699) (lf 1071934784022298638) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617319431) (lf 3490067) (lf 7674728328156437577760) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 102265050841116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 1071931485487259656) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 7674539163777948139528) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147990675) (lf 3227975) (lf 15972810822) (lf 12147990675)) (node (lf 130304812884109) (lf 16107110512) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712329) (lf 1062927585371848718) (lf 1712329) (lf 1712329)) (node (lf 69826572574767) (lf 6051225687487578062860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043492070650799079562) (lf 3539315) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482805) (lf 9298113862040845713436) (lf 1482805) (lf 1482805)) (node (lf 2007253) (lf 98417297113124) (lf 2007253) (lf 2007253)) (node (lf 2056371) (lf 7231817309306648477710) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140077751713934) (lf 17046683659) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295844221082) (lf 9372080988917983051816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 107764152582212) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980549821) (lf 738675005982015514) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 145138219417609) (lf 3326241) (lf 11006427172) (lf 145138219417609)) (node (lf 8486285992611741450374) (lf 13423149096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 792710503654096908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131956832010408) (lf 7674584199774221926408) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 5838725143) (lf 3408215) (lf 999895880608301104) (lf 5838725143)) (node (lf 131403519221927) (lf 711654511084814364) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925315) (lf 936833390257528858) (lf 1925315) (lf 1925315)) (node (lf 8855513644349823500462) (lf 7674566187574735667212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 417831) (lf 9371972895929856196636) (lf 417831) (lf 417831)) (node (lf 15101239449) (lf 12617441340) (lf 15101239449) (lf 15101239449)) (node (lf 16980549845) (lf 6936714440123032567822) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625756967207516209176) (lf 783713201077731358) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 9298239979323086733370) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585320401457250336) (lf 129754385449030) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 140204578824415) (lf 7674638252865355120666) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 8707863086577828479002) (lf 1106053)) (node (lf 1017911383462019235) (lf 107213927415852) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 103916399599773) (lf 2023475) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069))) (node (node (lf 1206988891270258698) (lf 3424567) (lf 1071946878650204196) (lf 1206988891270258698)) (node (lf 11879653541) (lf 105565196386356) (lf 11879653541) (lf 11879653541)) (node (lf 1597507) (lf 1062947927746248716) (lf 1597507) (lf 1597507)) (node (lf 68726792478765) (lf 8707709954294892953608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893321) (lf 3375461) (lf 8781650085962545086532) (lf 10268893321)) (node (lf 62126769446957) (lf 8855211860285916020764) (lf 62126769446957) (lf 62126769446957)) (node (lf 22549364817) (lf 882793492458659872) (lf 22549364817) (lf 22549364817)) (node (lf 1974509) (lf 130851279847436) (lf 1974509) (lf 1974509))) (node (node (lf 17044242358287) (lf 12080734260) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361316282518) (lf 7822194198753371848744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 15972810803) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 7231970431693979353102) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1122437) (lf 3293453) (lf 122056528871456) (lf 1122437)) (node (lf 99517413531813) (lf 1080989267981631588) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 16577003528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574514024582) (lf 3440961) (lf 114361826410556) (lf 7600842271574514024582)) (node (lf 59927477723173) (lf 16913072252) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670170696942895236) (lf 1112492471583473678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368016167116) (lf 5903597691702104670220) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17044376608787) (lf 3342701) (lf 17044376608787) (lf 17044376608787)) (node (lf 1080969475564880044) (lf 837755300651417628) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698602707) (lf 1112519960582537248) (lf 14698602707) (lf 14698602707)) (node (lf 1007699) (lf 1062926485121712140) (lf 1007699) (lf 1007699))) (node (node (lf 87421577519247) (lf 15301959780) (lf 87421577519247) (lf 87421577519247)) (node (lf 864792845361676440) (lf 9297996775047603634216) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1567320846488993820) (lf 882808893070671932) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 2072701) (lf 8781713106670514438158) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3473689) (lf 936836688792567840) (lf 4764852231)) (node (lf 3154452519) (lf 117658213859356) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 806222408020246540) (lf 12953575583) (lf 12953575583)) (node (lf 15504023721) (lf 87970057289736) (lf 15504023721) (lf 15504023721))) (node (node (lf 14295670937) (lf 3244363) (lf 129757271130206) (lf 14295670937)) (node (lf 1062952877965025420) (lf 139654889193596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876635) (lf 806234503587856410) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 7231817308207136849932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 9298122869240100470812) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 936838890433151012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 8707556835206096961550) (lf 2007157) (lf 2007157))) (node (node (lf 53328528793629) (lf 878294296783290396) (lf 53328528793629) (lf 53328528793629)) (node (lf 1126004372998078618) (lf 954857687056285740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 1062957271447273523) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 8781388854094412939290) (lf 2089087) (lf 2089087)))) (node (node (node (lf 756688309476966532) (lf 3375401) (lf 130852890460196) (lf 756688309476966532)) (node (lf 26940786663433) (lf 105564659515436) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208974138999439392) (lf 846775145632071692) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7315742819) (lf 96766150443016) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429659287) (lf 3539287) (lf 8707800048277673082928) (lf 14429659287)) (node (lf 131403384938639) (lf 6641584557038233780252) (lf 131403384938639) (lf 131403384938639)) (node (lf 8634058124478226382986) (lf 1062947928685772826) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 103914386186381) (lf 3473791) (lf 103914386186381) (lf 103914386186381)) (node (lf 974871) (lf 9298239962830412316700) (lf 974871) (lf 974871)) (node (lf 1008923978503880856) (lf 573491) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443416757) (lf 8191093037137563779086) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454623) (lf 878297596123529256) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311917) (lf 1026937276695609428) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321425) (lf 130849870561350) (lf 15101321425) (lf 15101321425)) (node (lf 17114833121) (lf 7231970438291049119770) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 6493992592248802672672) (lf 1597573)) (node (lf 55528357404707) (lf 1080959577409585198) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557138589) (lf 806221308240166920) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162274341) (lf 7231754255613330292744) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 918828892453707914) (lf 3359035) (lf 8707863092075386617892) (lf 918828892453707914)) (node (lf 12416589993) (lf 125356808634426) (lf 12416589993) (lf 12416589993)) (node (lf 811075) (lf 1071933685114978316) (lf 811075) (lf 811075)) (node (lf 68726792429613) (lf 8707745983091911983112) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893321) (lf 3359079) (lf 1071971067906097222) (lf 10268893321)) (node (lf 11216124835161333678124) (lf 6862972507520915324956) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8855446076609906966728) (lf 87965628260384) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177905) (lf 8191147079233580695564) (lf 16175177905) (lf 16175177905))) (node (node (lf 52228882882575) (lf 12886040640) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543145) (lf 7084333443002902364200) (lf 4362543145) (lf 4362543145)) (node (lf 6510305309) (lf 1112496871911751728) (lf 6510305309) (lf 6510305309)) (node (lf 8523833403) (lf 882783596988366862) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 7674638256163890004000) (lf 11074117765)) (node (lf 125906229469349) (lf 1144052853146370172) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 74771488727048) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 8707502788712033533960) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10109185075051814371347) (lf 3178821) (lf 13153910852) (lf 10109185075051814371347)) (node (lf 97318390243469) (lf 131956428636256) (lf 97318390243469) (lf 97318390243469)) (node (lf 1468229558381068294) (lf 98415820718094) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9298226494919463764140) (lf 6936615359831718608908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590957989897477251082) (lf 3309935) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434227) (lf 954873082634993692) (lf 434227) (lf 434227)) (node (lf 5704933445) (lf 16577232932) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 8781587004781436207116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122608365592731) (lf 16107266160) (lf 122608365592731) (lf 122608365592731)) (node (lf 67624059232283) (lf 9371810772940340330536) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332690001951) (lf 103366106071100) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389566573) (lf 6936696432321592819738) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11208302727) (lf 3195163) (lf 8707800039481580060704) (lf 11208302727)) (node (lf 11745435815) (lf 10469965852) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 720652909616037900) (lf 17114325179) (lf 17114325179)) (node (lf 16175112393) (lf 720650711867850760) (lf 16175112393) (lf 16175112393))) (node (node (lf 954862087519273106) (lf 3211601) (lf 8707709976285125509168) (lf 954862087519273106)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794253) (lf 792718200235491354) (lf 1794253) (lf 1794253)) (node (lf 132507192058031) (lf 8707556834106585333772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 33537051025421) (lf 3539321) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058213) (lf 8855446047466539712540) (lf 12685058213) (lf 12685058213)) (node (lf 14967038103) (lf 1062939679999754276) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 6936696425724523053070) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342732825) (lf 954848892238331932) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026781) (lf 8855301942174068244526) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 1071964475467087940) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14093884496544902398014) (lf 10335338522) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 900812294652502150) (lf 3506473) (lf 7674638258362913259556) (lf 900812294652502150)) (node (lf 31339370061833) (lf 125355869110316) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575601) (lf 882782500765073420) (lf 12953575601) (lf 12953575601)) (node (lf 13355992209000642732130) (lf 114358336749576) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 14429708439) (lf 3277149) (lf 8781713125362212110384) (lf 14429708439)) (node (lf 1071953480082833550) (lf 8264898035527627112476) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480325) (lf 738678307805233184) (lf 15906480325) (lf 15906480325)) (node (lf 62129722499121) (lf 738667309400621068) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12684861581) (lf 10201686040) (lf 12684861581) (lf 12684861581)) (node (lf 1515687) (lf 9372080982320913285148) (lf 1515687) (lf 1515687)) (node (lf 123159531028632) (lf 13959299123) (lf 123159531028632) (lf 123159531028632)) (node (lf 1040503) (lf 103363622961166) (lf 1040503) (lf 1040503))) (node (node (lf 864779649745649816) (lf 1080971124227833896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570745373) (lf 1080980466855444564) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101206689) (lf 1062963873282097232) (lf 15101206689) (lf 15101206689)) (node (lf 17114603713) (lf 882790194058133530) (lf 17114603713) (lf 17114603713)))))) (node (node (node (node (node (lf 155655) (lf 139654890127584) (lf 936833390257684506) (lf 155655)) (node (lf 1008911880453062808) (lf 783720902490964012) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557187765) (lf 1135033558257041510) (lf 106115557187765) (lf 106115557187765)) (node (lf 7181475939) (lf 1062971569863491678) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3244337) (lf 8707709969688055742500) (lf 1155211)) (node (lf 97318121824421) (lf 102266258800686) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953559217) (lf 135799081844748) (lf 12953559217) (lf 12953559217)) (node (lf 16846282987) (lf 792708305905909768) (lf 16846282987) (lf 16846282987))) (node (node (lf 31338296188937) (lf 3277151) (lf 8707863105269526151228) (lf 31338296188937)) (node (lf 26941189365801) (lf 9371702679952213475356) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 16577200160) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 96766418878476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636831121435) (lf 13087522846) (lf 34636831121435) (lf 34636831121435)) (node (lf 1466519) (lf 8855392005370522796062) (lf 1466519) (lf 1466519)) (node (lf 745499) (lf 14899634270) (lf 745499) (lf 745499)) (node (lf 2023639) (lf 129751902421006) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335435) (lf 3227913) (lf 8707601881097975398432) (lf 1335435)) (node (lf 10773132750418941878306) (lf 1026927930309902400) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 103915996946589) (lf 806229004821676040) (lf 103915996946589) (lf 103915996946589)) (node (lf 15369789605) (lf 8781280757807751200776) (lf 15369789605) (lf 15369789605))) (node (node (lf 1215997189164187654) (lf 3195197) (lf 11811733552) (lf 1215997189164187654)) (node (lf 33538393350181) (lf 138551351017536) (lf 33538393350181) (lf 33538393350181)) (node (lf 1459221260487139394) (lf 806234502782550030) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788193594314358828) (lf 8191291192222633558024) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1253513) (lf 3539303) (lf 8781650092559614853200) (lf 1253513)) (node (lf 132504104607919) (lf 783712105122873372) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 999887084515123232) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16174948529) (lf 882782497476739084) (lf 16174948529) (lf 16174948529))) (node (node (lf 105014166282395) (lf 14228217940) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639513) (lf 8264952085320225423400) (lf 8120639513) (lf 8120639513)) (node (lf 6510256157) (lf 936845484885434416) (lf 6510256157) (lf 6510256157)) (node (lf 16980598971) (lf 936826793187917838) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3391763) (lf 846764695573987360) (lf 1105927)) (node (lf 8412526040113757855906) (lf 94568469331996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 936847137911209992) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238163494748198) (lf 6936669400828223897608) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161207443) (lf 3342661) (lf 13959299142) (lf 14161207443)) (node (lf 103915460010125) (lf 138553766936676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 999877190588547086) (lf 1646789) (lf 1646789)) (node (lf 62129856929839) (lf 8707502790911056789516) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532083) (lf 8412670146501176623132) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 846766897885577252) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 84671925010446) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843104918) (lf 1597560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 9298167911833444024360) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357932669026390) (lf 1062952874139287612) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 16980598973) (lf 6493992588950267789338) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1188972293469052934) (lf 3178785) (lf 96768029491236) (lf 1188972293469052934)) (node (lf 11745419399) (lf 95668786282536) (lf 11745419399) (lf 11745419399)) (node (lf 35738356260913) (lf 12013633548) (lf 35738356260913) (lf 35738356260913)) (node (lf 131956832239784) (lf 90169080578056) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 2080579607) (lf 3375445) (lf 8707746005082144538672) (lf 2080579607)) (node (lf 61027123585039) (lf 8264852999531353325596) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925327) (lf 84667093377050) (lf 1925327) (lf 1925327)) (node (lf 140203773255855) (lf 6936696424625011425292) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (node (lf 516153) (lf 8855464061865049227292) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 16577331248) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 8781370833098833657870) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756950164884652056) (lf 85771236081692) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 1135017069743407162) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338081) (lf 135803645329478) (lf 6510338081) (lf 6510338081)) (node (lf 17114718431) (lf 6936768489915630878746) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 548883) (lf 139654084690112) (lf 8191291202118238208026) (lf 548883)) (node (lf 10699552943005363372067) (lf 1026927928967725100) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 103916399665325) (lf 135799081689100) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 1112519964743286878) (lf 15504023779) (lf 15504023779))) (node (node (lf 147336437276682) (lf 3424565) (lf 936838887815823396) (lf 147336437276682)) (node (lf 11342766217) (lf 131953073193006) (lf 11342766217) (lf 11342766217)) (node (lf 12953526433) (lf 1112503466565697548) (lf 12953526433) (lf 12953526433)) (node (lf 62129722712109) (lf 7231970428395444469768) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 8707800059272789360708) (lf 10330428900450345598984)) (node (lf 62126769446959) (lf 8264916049926136627228) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714383) (lf 846764694902824992) (lf 16040714383) (lf 16040714383)) (node (lf 16175194321) (lf 114358605185036) (lf 16175194321) (lf 16175194321))) (node (node (lf 34636831121423) (lf 11543863340) (lf 34636831121423) (lf 34636831121423)) (node (lf 1368215) (lf 9372080983420424912926) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 15839158380) (lf 16846151899) (lf 16846151899)) (node (lf 206716307161144) (lf 7674638246268285353998) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 1597603) (lf 3195149) (lf 107762877497376) (lf 1597603)) (node (lf 99517145063587) (lf 116561319755860) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 9127223304) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676901) (lf 78074452492296) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3350935) (lf 130853695766576) (lf 927828394254614662)) (node (lf 59927477755949) (lf 15302459492) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 16577052686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127590605) (lf 8781650052977196253192) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12416458905) (lf 3195245) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544936) (lf 8264979100320919928860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 1112518861070893088) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 8781532961585907662860) (lf 958515) (lf 958515))) (node (node (lf 105014166282383) (lf 15033171979) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 7822257249148155150376) (lf 12953526441) (lf 12953526441)) (node (lf 1567305452923551772) (lf 1112518862144634928) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16846250171) (lf 8191291195521168441358) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764803079) (lf 3522835) (lf 8191237162221244547104) (lf 4764803079)) (node (lf 8412526040113757855876) (lf 105563585773596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 1071955126732570632) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 8707556831907562078216) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12147990681) (lf 3342663) (lf 122059750096976) (lf 12147990681)) (node (lf 846773498580074636) (lf 138554572243056) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399305) (lf 1112518859862933518) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324327) (lf 84671790792716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8043618172539944263818) (lf 3252619) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93091568025198314593337380) (lf 9371900838335818137628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 135800692457508) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 693632412638461966) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 17046790270) (lf 1318945) (lf 1318945)) (node (lf 1126004373065261234) (lf 6862999537914772619308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 936856486645727300) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980484285) (lf 7674584209669826576410) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 92919001325703) (lf 3359011) (lf 114360215797796) (lf 92919001325703)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568160) (lf 806241099718197260) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131956697792680) (lf 8191093033839028895752) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10268893331) (lf 3424599) (lf 1062946276331012144) (lf 10268893331)) (node (lf 105015240155279) (lf 9297870667660967264284) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925339) (lf 936847139119169562) (lf 1925339) (lf 1925339)) (node (lf 9372026984762365821102) (lf 8191075021639542636556) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 516135) (lf 1035913684256079900) (lf 516135) (lf 516135)) (node (lf 14295834777) (lf 16577429564) (lf 14295834777) (lf 14295834777)) (node (lf 16980549813) (lf 7231862345302922264590) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357631641) (lf 774711504212951080) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221977629) (lf 1008916280579457088) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321425) (lf 129750358917190) (lf 15101321425) (lf 15101321425)) (node (lf 140203773386943) (lf 8191147086930162090010) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 8781650062872800903194) (lf 1138821)) (node (lf 1351717) (lf 1135014320024813612) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 12013461574) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520133) (lf 76974940848136) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 774704907278172292) (lf 3473719) (lf 8191291207615796346916) (lf 774704907278172292)) (node (lf 101716168319113) (lf 138550545711156) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 1112518859728715788) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 8781496930589865377800) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253527) (lf 3391845) (lf 8781713136357328388164) (lf 1253527)) (node (lf 62126769446953) (lf 774704905868115996) (lf 62126769446953) (lf 62126769446953)) (node (lf 22549495889) (lf 882803943993278496) (lf 22549495889) (lf 22549495889)) (node (lf 16175177937) (lf 7231916387398939181068) (lf 16175177937) (lf 16175177937))) (node (node (lf 52228882915351) (lf 13087703092) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362543157) (lf 9371720700947792756776) (lf 4362543157) (lf 4362543157)) (node (lf 1126021967331868826) (lf 15973376110) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615707) (lf 846754799969337358) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 129753110380576) (lf 11074084997)) (node (lf 95119098552453) (lf 1135032463510175844) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298010295745849426076) (lf 846775145363636232) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079461) (lf 639585918575034376) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3506497) (lf 122058407919676) (lf 1204243)) (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 882803942785318926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007368016167084) (lf 6051171644292049518604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 32437673631771) (lf 3162479) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564880040) (lf 9297996768450533867548) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698569875) (lf 11006271524) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 1071933684510670860) (lf 1007667) (lf 1007667))) (node (node (lf 122606218076311) (lf 15302418532) (lf 122606218076311) (lf 122606218076311)) (node (lf 1531963) (lf 9371783751342576058408) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 882808889044140092) (lf 1826911) (lf 1826911)) (node (lf 8389615725) (lf 6051252716781923729434) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 1062937480237989920) (lf 4765048839)) (node (lf 6912548903) (lf 123155772080156) (lf 6912548903) (lf 6912548903)) (node (lf 17114341567) (lf 639588120886624268) (lf 17114341567) (lf 17114341567)) (node (lf 16175128777) (lf 6493974564656153624584) (lf 16175128777) (lf 16175128777))) (node (node (lf 14295670941) (lf 3293515) (lf 130856782774366) (lf 14295670941)) (node (lf 1062952877763625100) (lf 6346382606463792283672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1486246157188874250) (lf 10335182874) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 13503584177088541573222) (lf 693631313126834188) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 18143888236557) (lf 3449251) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685090997) (lf 9371909845535072895004) (lf 12685090997) (lf 12685090997)) (node (lf 12618104419007622332438) (lf 1112503468176310308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 6051252710184853962766) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749209) (lf 878296495806578716) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 9371900847131911159852) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 1062957276212330564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 69827243663455) (lf 96767358402586) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 900803497552822404) (lf 3408169) (lf 6936768495413189017636) (lf 900803497552822404)) (node (lf 31339370061861) (lf 13423181868) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421873) (lf 1112492471449255948) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255283307) (lf 103363220307976) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671546515) (lf 3178845) (lf 8781587024572645507120) (lf 10671546515)) (node (lf 131404458745999) (lf 6862945485923151052828) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432133) (lf 1071955127940530202) (lf 14027432133) (lf 14027432133)) (node (lf 62129856946257) (lf 6493992581253686394892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805813389) (lf 3506559) (lf 10805813389) (lf 10805813389)) (node (lf 93696104730989123072213014) (lf 9372026939125384740892) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123159665344664) (lf 1466438) (lf 123159665344664) (lf 123159665344664)) (node (lf 1135041811574325428) (lf 8707601871202370748430) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 106113677893785) (lf 864783491727163403) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311901) (lf 1135023667752697940) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025113761) (lf 999913478498795600) (lf 123710025113761) (lf 123710025113761)) (node (lf 17114833089) (lf 846761397039104026) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 6936714450018637217824) (lf 1138823)) (node (lf 29140078370853) (lf 1026927929504596020) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 630578722608611336) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328208785445) (lf 630578719320277000) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7527046286980775231620) (lf 3391803) (lf 8781650068370359042084) (lf 7527046286980775231620)) (node (lf 11879653513) (lf 12483231802) (lf 11879653513) (lf 11879653513)) (node (lf 1614019) (lf 1112519959240359948) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 8781532959386884407304) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10805780617) (lf 3408231) (lf 1062971565098647622) (lf 10805780617)) (node (lf 11216124835161333661736) (lf 7822203199355556839452) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008921229322191048) (lf 936836688792412192) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 8707655913298387664908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52231030431759) (lf 13087801408) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543129) (lf 7822203205952626606120) (lf 4362543129) (lf 4362543129)) (node (lf 8389353557) (lf 96761721282608) (lf 8389353557) (lf 8389353557)) (node (lf 8255266875) (lf 7674728318260832927758) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 8191147090228696973344) (lf 13221601413)) (node (lf 99517413499013) (lf 1144052856904466556) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 98415418064904) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8781289765007005958152) (lf 1892455) (lf 1892455))) (node (node (lf 1237139) (lf 3195205) (lf 114362363281476) (lf 1237139)) (node (lf 130304007577765) (lf 15033368672) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504384708614) (lf 78073312100366) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007367613317292) (lf 7231763265011608305676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85232590957988797898440714) (lf 3441009) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 483379) (lf 1008916278163537948) (lf 483379) (lf 483379)) (node (lf 7852433477) (lf 792723697793630244) (lf 7852433477) (lf 7852433477)) (node (lf 2023669) (lf 8707863078881247084556) (lf 2023669) (lf 2023669))) (node (node (lf 122606218043535) (lf 16107724912) (lf 122606218043535) (lf 122606218043535)) (node (lf 11585104751533025091634) (lf 8486457129393218813992) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701855) (lf 103362079539260) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389566525) (lf 7231844337501482516506) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 10134610055) (lf 3277083) (lf 8781587015776552484896) (lf 10134610055)) (node (lf 11342766215) (lf 138548935098396) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 720652914179440652) (lf 12819226783) (lf 12819226783)) (node (lf 16175112361) (lf 7674566185375712411656) (lf 16175112361) (lf 16175112361))) (node (node (lf 954862087250788484) (lf 3244369) (lf 8781496952580097933360) (lf 954862087250788484)) (node (lf 34637904994319) (lf 6420178592157042720796) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925325) (lf 1112485875318915098) (lf 1925325) (lf 1925325)) (node (lf 140203907735727) (lf 8781343810401557757964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946378253) (lf 3187075) (lf 1946378253) (lf 1946378253)) (node (lf 16443220149) (lf 1008892086491807772) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553951382) (lf 1071955128611618852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 7231844330904412749838) (lf 8389566565) (lf 8389566565))) (node (node (lf 53328528777241) (lf 954870333855924252) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311931) (lf 8855446057362144362542) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 1112519962998456388) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14093884494345342271550) (lf 114359544709146) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 900812294652502148) (lf 3440943) (lf 8191147092427720228900) (lf 900812294652502148)) (node (lf 10920724719606218145828) (lf 131952938975276) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953575585) (lf 1112496869495832588) (lf 12953575585) (lf 12953575585)) (node (lf 16040960235) (lf 122054918258696) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3293533) (lf 882808885755805756) (lf 14429642887)) (node (lf 1071961176731410574) (lf 8412471988117571960860) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13758931085) (lf 1112479278651703328) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662171696) (lf 7674584201973245181964) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 846764701413228684) (lf 13087473688) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515671) (lf 9297915704756752678942) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 13960110160) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 107761669537806) (lf 974951) (lf 974951))) (node (node (lf 1008894837821505688) (lf 92367030124555) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 95507501207548606221221916) (lf 9298239993616737894484) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843361) (lf 1062963869255565392) (lf 1843361) (lf 1843361)) (node (lf 16980517089) (lf 7674728324857902694426) (lf 16980517089) (lf 16980517089)))))) (node (node (node (node (node (lf 286727) (lf 139654890127552) (lf 999883785980395546) (lf 286727)) (node (lf 1335331) (lf 878300894926897196) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 9372081023002843512934) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806307) (lf 1112518865231642718) (lf 6778806307) (lf 6778806307))) (node (node (lf 1171595) (lf 3309873) (lf 8191237164420267802660) (lf 1171595)) (node (lf 92919941079177) (lf 13423198254) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953559201) (lf 936825693676134412) (lf 12953559201) (lf 12953559201)) (node (lf 1941613) (lf 8191147077034557440008) (lf 1941613) (lf 1941613))) (node (node (lf 1261025489527685128) (lf 3318163) (lf 936856480001867844) (lf 1261025489527685128)) (node (lf 62125695688749) (lf 6420241642551826022428) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448463) (lf 792721498770374688) (lf 14027448463) (lf 14027448463)) (node (lf 1974511) (lf 103363488743436) (lf 1974511) (lf 1974511))) (node (node (lf 52229017165851) (lf 11274616843) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564839) (lf 9298113863140357341214) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 14899142750) (lf 8255168603) (lf 8255168603)) (node (lf 206716307161204) (lf 130851414065166) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1597579) (lf 3293449) (lf 8781388857392947822624) (lf 1597579)) (node (lf 10773348923201055662114) (lf 116561655455828) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139100905971885) (lf 720650710592782344) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 5682236760618164142088) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1215997190170861578) (lf 3277117) (lf 114361021104176) (lf 1215997190170861578)) (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 178126521409602) (lf 738668412200583182) (lf 178126521409602) (lf 178126521409602)) (node (lf 139104127639781) (lf 8707800026287440527368) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1515673) (lf 3391851) (lf 8781713142954398154832) (lf 1515673)) (node (lf 106114751766697) (lf 9297942725255005323292) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 1112511164489383968) (lf 1728595) (lf 1728595)) (node (lf 1007733) (lf 7674728317161321299980) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326811) (lf 14228676692) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526453) (lf 810740299956912168) (lf 12953526453) (lf 12953526453)) (node (lf 8389402653) (lf 1112503468981616688) (lf 8389402653) (lf 8389402653)) (node (lf 17114816747) (lf 999877188910628878) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1006706695) (lf 3424531) (lf 8707709967489032486944) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 95667980976156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 999873890375589896) (lf 8523341883) (lf 8523341883)) (node (lf 16040911075) (lf 7231817306008113594376) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161240211) (lf 3162439) (lf 14898937926) (lf 14161240211)) (node (lf 130304812884133) (lf 139653278580836) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 1062927584633184270) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574823) (lf 8781289767206029213708) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 8855392004271011168284) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 882803944261713956) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 6493947546356924235790) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104910) (lf 16912572540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001394393243) (lf 1134999473396580392) (lf 138001394393243) (lf 138001394393243)) (node (lf 12913153249393756520478) (lf 1112518862949941308) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139105067180221) (lf 6936714446720102334490) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 145137145552902) (lf 3211553) (lf 103365099356196) (lf 145137145552902)) (node (lf 15503581351) (lf 102265856147496) (lf 15503581351) (lf 15503581351)) (node (lf 35738222010401) (lf 9396215820) (lf 35738222010401) (lf 35738222010401)) (node (lf 1080990369708572840) (lf 6493992579054663139336) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 5838675991) (lf 3391829) (lf 8781532981377116962864) (lf 5838675991)) (node (lf 11142328850567662002214) (lf 8412426952121298173980) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695883) (lf 98416626024474) (lf 1695883) (lf 1695883)) (node (lf 9372026984762366017742) (lf 7231844329804901122060) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4093878285) (lf 3441021) (lf 4093878285) (lf 4093878285)) (node (lf 466983) (lf 1026906485001322524) (lf 466983) (lf 466983)) (node (lf 14430052505) (lf 12616958003) (lf 14430052505) (lf 14430052505)) (node (lf 7852433461) (lf 90169483231246) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756967207516225564) (lf 107212853674012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 8855392020763685584954) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 122052099489843) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114718399) (lf 7231916395095520575514) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 548899) (lf 138554573062336) (lf 8707800036183045177370) (lf 548899)) (node (lf 11208532131) (lf 1080958477897957420) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 135800021213210) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 5239505895649074839560) (lf 15504007331) (lf 15504007331))) (node (node (lf 147337511018506) (lf 3359031) (lf 999889283538534436) (lf 147337511018506)) (node (lf 101716705222821) (lf 11677925422) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953460897) (lf 999897532962947084) (lf 12953460897) (lf 12953460897)) (node (lf 68726792478821) (lf 846751501434454024) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1261038684137005064) (lf 3539297) (lf 8781587035567761784900) (lf 1261038684137005064)) (node (lf 35737416605737) (lf 8412490002516081475612) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 846764698862321696) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 122055186694156) (lf 16175194289) (lf 16175194289))) (node (node (lf 52229017165839) (lf 13087637548) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023591) (lf 6420241649148895789096) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 15838666860) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 8191147080333092323342) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 10737991712) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1135023663659057236) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 12013600776) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443547845) (lf 6493893499862860808200) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190347636870) (lf 3375425) (lf 107764756545596) (lf 927837190347636870)) (node (lf 59926672416781) (lf 16107765872) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 792711603165724686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127590573) (lf 8781713103371979554824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393353) (lf 3244397) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497320616) (lf 8412553052910864777244) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150867) (lf 1071944679626792992) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 936825693676290060) (lf 974947) (lf 974947))) (node (node (lf 122606352326799) (lf 15033524320) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526425) (lf 8264979106917989695528) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846489042972) (lf 1112519961656279088) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16846119099) (lf 8707800029585975410702) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 8707745996286051516448) (lf 1543626759)) (node (lf 1368103) (lf 13423050780) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 1071931486091722760) (lf 12953575611) (lf 12953575611)) (node (lf 16175128805) (lf 8781343808202534502408) (lf 16175128805) (lf 16175128805))) (node (node (lf 14295474329) (lf 3162443) (lf 129756331606096) (lf 14295474329)) (node (lf 1062952877965025444) (lf 139654083887216) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399305) (lf 1071955127135223822) (lf 14027399305) (lf 14027399305)) (node (lf 61030076833839) (lf 6493947545257412608012) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11363716799950966136882) (lf 8265105201110486532124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470535) (lf 936838887815667748) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 7674539167076483022862) (lf 1728691) (lf 1728691))) (node (node (lf 18144022470681) (lf 17047249022) (lf 18144022470681) (lf 18144022470681)) (node (lf 9224227824150620029082) (lf 7822257251347178405932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 999906881429028932) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 8191093043734633545754) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 110511187370119) (lf 3195173) (lf 122056797306916) (lf 110511187370119)) (node (lf 26940786663461) (lf 98967589650476) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779502624) (lf 792710508217499660) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1925227) (lf 8707601867903835865096) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 3473751) (lf 1071953475719970864) (lf 10671562903)) (node (lf 131404458762415) (lf 9371657643955939688476) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794187) (lf 999883785980239898) (lf 1794187) (lf 1794187)) (node (lf 9372026984762097385646) (lf 8707583855704349605900) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537361549) (lf 3408255) (lf 10537361549) (lf 10537361549)) (node (lf 516119) (lf 9298194926834138529820) (lf 516119) (lf 516119)) (node (lf 15101141145) (lf 13154803780) (lf 15101141145) (lf 15101141145)) (node (lf 16443547861) (lf 738668408912248846) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910173) (lf 878296496611885096) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311925) (lf 109964048662592) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 135805524607046) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 8707655920994969059354) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8781713113267584204826) (lf 1204357)) (node (lf 24741763391523) (lf 1144021519279570988) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100906021021) (lf 135804584968243) (lf 139100906021021) (lf 139100906021021)) (node (lf 55531981545509) (lf 6493884492663606050824) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 918820095354028164) (lf 3506487) (lf 8707800041680603316260) (lf 918820095354028164)) (node (lf 12416524453) (lf 105565599039546) (lf 12416524453) (lf 12416524453)) (node (lf 581699) (lf 1071933684510515212) (lf 581699) (lf 581699)) (node (lf 62129722662957) (lf 882780298453483528) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 88520954929289) (lf 3457381) (lf 999913472794427462) (lf 88520954929289)) (node (lf 11215908654132681343016) (lf 9297933718055750565916) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 184725470445649) (lf 882793495881351200) (lf 184725470445649) (lf 184725470445649)) (node (lf 16175177905) (lf 792710504929165324) (lf 16175177905) (lf 16175177905))) (node (node (lf 34636696870927) (lf 12483387450) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825639449) (lf 6641611585233067819048) (lf 3825639449) (lf 3825639449)) (node (lf 6510305365) (lf 15972884590) (lf 6510305365) (lf 6510305365)) (node (lf 8389615675) (lf 8191201123528620867598) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 130852622024736) (lf 13221568645)) (node (lf 125905692598437) (lf 1135039060579942512) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 1112492471180820488) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497435301) (lf 7674485120582419595272) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812127763) (lf 3522881) (lf 129754989428796) (lf 1812127763)) (node (lf 59927477723149) (lf 125358553464916) (lf 59927477723149) (lf 59927477723149)) (node (lf 1468229559387742274) (lf 1112496869630050318) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8855504637150434525356) (lf 78074720927756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50029859659795) (lf 3211631) (lf 50029859659795) (lf 50029859659795)) (node (lf 1080969475564863656) (lf 9371783744745506291740) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8043744303020015894674) (lf 12013830180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 8191291194421656813580) (lf 811091) (lf 811091))) (node (node (lf 105014032031887) (lf 15436636262) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399003) (lf 864783495485456424) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 1112496872717058108) (lf 53332690034775) (lf 53332690034775)) (node (lf 68727732019261) (lf 87971265249306) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 1071944679626948640) (lf 9597689991)) (node (lf 6912598055) (lf 125354795368476) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 1112467182681440268) (lf 12819325103) (lf 12819325103)) (node (lf 16175128745) (lf 6936696422425988169736) (lf 16175128745) (lf 16175128745))) (node (node (lf 810733705035399300) (lf 3342667) (lf 130857722298476) (lf 810733705035399300)) (node (lf 8707709976289488437388) (lf 8855220865286147522584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695949) (lf 12013748250) (lf 1695949) (lf 1695949)) (node (lf 13503521126143666995246) (lf 7674539165976971395084) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 33537319477275) (lf 3473785) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622757) (lf 8412724189696705167388) (lf 12416622757) (lf 12416622757)) (node (lf 14967038163) (lf 1062939679261089828) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 87970459942926) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793625) (lf 783712106397941788) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 8855446056262632734764) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 1062957272185798724) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 69827243532351) (lf 103364428267546) (lf 69827243532351) (lf 69827243532351)))) (node (node (node (lf 900812293645844612) (lf 3424553) (lf 7231916400593078714404) (lf 900812293645844612)) (node (lf 26940786647049) (lf 116559775957036) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 882782497342382092) (lf 12953575613) (lf 12953575613)) (node (lf 7449960547) (lf 107761266884616) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429642899) (lf 3195229) (lf 8707863098672456384560) (lf 14429642899)) (node (lf 855780697969049742) (lf 7084306414808068325404) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906513101) (lf 1071941381696372762) (lf 15906513101) (lf 15906513101)) (node (lf 62129856946225) (lf 6936714439023520940044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (node (lf 1515699) (lf 1134992876326813724) (lf 1515699) (lf 1515699)) (node (lf 117661972889752) (lf 974918) (lf 117661972889752) (lf 117661972889752)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 123708011454621) (lf 864783491928686632) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 1135030264822464608) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321377) (lf 1112511167710609488) (lf 15101321377) (lf 15101321377)) (node (lf 17114734817) (lf 8707709964190497603610) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 7231862355198526914592) (lf 1204359)) (node (lf 55528357437477) (lf 1080971125033140276) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557073053) (lf 1112466082901360648) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382426148) (lf 7674476113383164837896) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1171471) (lf 3440955) (lf 8781713118765142343716) (lf 1171471)) (node (lf 12416524425) (lf 138550948364346) (lf 12416524425) (lf 12416524425)) (node (lf 1728707) (lf 693632411363393550) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 936823494653034504) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12416458905) (lf 3424615) (lf 1071978764487606342) (lf 12416458905)) (node (lf 97318524526761) (lf 8264925057125391384604) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360118984) (lf 936847139521822752) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974481) (lf 8781442889593360089100) (lf 1974481) (lf 1974481))) (node (node (lf 86441664369572614550798358) (lf 1638411) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120705081) (lf 9297942731852075089960) (lf 8120705081) (lf 8120705081)) (node (lf 6107602973) (lf 98418102419504) (lf 6107602973) (lf 6107602973)) (node (lf 17114833147) (lf 8191237152325639897102) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1351813) (lf 3293455) (lf 8707655924293503942688) (lf 1351813)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 74774777217032) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 6051225685288554807304) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269907) (lf 3227973) (lf 122058944790596) (lf 1269907)) (node (lf 103915728511117) (lf 138553498501216) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 135799216062478) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 639588117598289932) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897410068490) (lf 3457393) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 417827) (lf 1026930676673052700) (lf 417827) (lf 417827)) (node (lf 1531287650685304900) (lf 806241101328810020) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056437) (lf 8781650055176219508748) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592719) (lf 983051) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124558541550665754) (lf 9298113868637915480104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938719) (lf 999902483382517820) (lf 52232909938719) (lf 52232909938719)) (node (lf 8389500989) (lf 7674566195271317061658) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 11208351879) (lf 3326235) (lf 8707863089876363362336) (lf 11208351879)) (node (lf 15503532199) (lf 139648446742556) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 1112477078286237708) (lf 17114325167) (lf 17114325167)) (node (lf 15369576617) (lf 8191075019440519381000) (lf 15369576617) (lf 15369576617))) (node (node (lf 954862087519223940) (lf 3260753) (lf 882802288686039088) (lf 954862087519223940)) (node (lf 61027123601455) (lf 6862900449926877265948) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679499) (lf 846761396367941658) (lf 1679499) (lf 1679499)) (node (lf 140203773485231) (lf 6051252709085342334988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (node (lf 16443154597) (lf 9298167905236374257692) (lf 16443154597) (lf 16443154597)) (node (lf 14430150857) (lf 11811577904) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 720654010402734094) (lf 8389566549) (lf 8389566549))) (node (node (lf 53330676293661) (lf 1026927927893983260) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504365) (lf 1135002771931463726) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 114354578571315) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816751) (lf 122056126218266) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 106507) (lf 3522863) (lf 8707655926492527198244) (lf 106507)) (node (lf 10920688686960707141640) (lf 11543707692) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115557171377) (lf 76970511982604) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726115) (lf 129751499767816) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 8781532987974186729532) (lf 7895918115861830975622)) (node (lf 8781505959783715618958) (lf 8855193845887406506012) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 10737836064) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 8191093036038052151308) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 10470121500) (lf 1302559) (lf 1302559)) (node (lf 2023609) (lf 8855211861385427648542) (lf 2023609) (lf 2023609)) (node (lf 778331) (lf 13959618640) (lf 778331) (lf 778331)) (node (lf 974935) (lf 9530032142) (lf 974935) (lf 974935))) (node (node (lf 8265006124671624773784) (lf 92367030345768) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899919622172) (lf 9372026969911710318676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101206689) (lf 1112518864292118608) (lf 15101206689) (lf 15101206689)) (node (lf 16980517057) (lf 8191237158922709663770) (lf 16980517057) (lf 16980517057)))))) (node (node (node (node (node (lf 548871) (lf 139654889996480) (lf 1062934181703106586) (lf 548871)) (node (lf 2617548835) (lf 878304193461829676) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 1135039055815180400) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181492323) (lf 1071978769118249054) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3326257) (lf 8707745998485074772004) (lf 1269899)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 106115288670369) (lf 936847138179645452) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129722712165) (lf 8707655911099364409352) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1261038684137005078) (lf 3342687) (lf 999906875724578884) (lf 1261038684137005078)) (node (lf 35737416622121) (lf 6862963500321660567580) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 792721503333777440) (lf 16040845519) (lf 16040845519)) (node (lf 16175194321) (lf 107761535320076) (lf 16175194321) (lf 16175194321))) (node (node (lf 18144022421519) (lf 11275427880) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564823) (lf 9298194927933650157598) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 16577708126) (lf 6376087579) (lf 6376087579)) (node (lf 1693419988264583224) (lf 7231916388498450808846) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1335443) (lf 3326217) (lf 96767761055776) (lf 1335443)) (node (lf 10773348927599370608674) (lf 123158724870155) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 139100905971869) (lf 738665109102297096) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443613413) (lf 5903597689503081414664) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3309885) (lf 122057602613296) (lf 96217938911367)) (node (lf 59926672416805) (lf 14228717652) (lf 59926672416805) (lf 59926672416805)) (node (lf 178127595151426) (lf 9529876494) (lf 178127595151426) (lf 178127595151426)) (node (lf 139104396091621) (lf 8781587002582412951560) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3441003) (lf 8781713150650979549278) (lf 101715631349897)) (node (lf 132504104607917) (lf 9371729701549977747484) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1062937480237834272) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 8191237151226128269324) (lf 958563) (lf 958563))) (node (node (lf 88521357582479) (lf 14362001419) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 9297969753449839362088) (lf 12416622761) (lf 12416622761)) (node (lf 8389304349) (lf 1062946276330856496) (lf 8389304349) (lf 8389304349)) (node (lf 17114816731) (lf 1062927584633339918) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1543577607) (lf 3473683) (lf 8781496943784004911136) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 1062947927477813256) (lf 4228243487) (lf 4228243487)) (node (lf 15504007335) (lf 693629114103578632) (lf 15504007335) (lf 15504007335))) (node (node (lf 12147957907) (lf 3211591) (lf 15838576710) (lf 12147957907)) (node (lf 130303739076749) (lf 138553901154406) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 1062947927880466446) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897071) (lf 5903651734897633214476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6862900449933387776138) (lf 3473779) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466515) (lf 954848890963263516) (lf 1466515) (lf 1466515)) (node (lf 1745093) (lf 1112496871106445348) (lf 1745093) (lf 1745093)) (node (lf 2056419) (lf 6936669404126758780942) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843072142) (lf 16913031292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528610971) (lf 1144006672785539112) (lf 138001528610971) (lf 138001528610971)) (node (lf 12913288357932669026334) (lf 1071960077420576828) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 16980549869) (lf 7231862351899992031258) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 145138219294726) (lf 3277089) (lf 107763145932836) (lf 145138219294726)) (node (lf 15503515783) (lf 105564391079976) (lf 15503515783) (lf 15503515783)) (node (lf 35738221944865) (lf 16577036300) (lf 35738221944865) (lf 35738221944865)) (node (lf 126459139653800) (lf 6936714436824497684488) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 2080563219) (lf 3359063) (lf 936845484885590064) (lf 2080563219)) (node (lf 97318524477583) (lf 8855148809891132719132) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794243) (lf 135800021368858) (lf 1794243) (lf 1794243)) (node (lf 9372026984762366017710) (lf 720652910891106316) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10805813403) (lf 3473789) (lf 10805813403) (lf 10805813403)) (node (lf 466967) (lf 9298185919634883772444) (lf 466967) (lf 466967)) (node (lf 15101239497) (lf 12617932860) (lf 15101239497) (lf 15101239497)) (node (lf 16980549861) (lf 6493992582353198022670) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756967207516225560) (lf 878296495940796446) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860061) (lf 9298113878533520130106) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 122053777408070) (lf 6510223393) (lf 6510223393)) (node (lf 17114587327) (lf 792718201510559770) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 9518817198302440800262) (lf 3162371) (lf 8781587012478017601562) (lf 9518817198302440800262)) (node (lf 15235063971) (lf 1080971124496269356) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 135800423866400) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 5682227753418909384712) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1206988891270258698) (lf 3408183) (lf 1062939679261245476) (lf 1206988891270258698)) (node (lf 97318121808009) (lf 102266661453876) (lf 97318121808009) (lf 97318121808009)) (node (lf 7121298999747529801888) (lf 1112511163147206668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930565189677) (lf 8191201120230085984264) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10805780631) (lf 3342691) (lf 8707863109667572662340) (lf 10805780631)) (node (lf 62125695672361) (lf 8486276978811053899804) (lf 62125695672361) (lf 62125695672361)) (node (lf 184725470445649) (lf 1112492472791433248) (lf 184725470445649) (lf 184725470445649)) (node (lf 132507191877809) (lf 129751768203276) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52231030448159) (lf 13087653934) (lf 52231030448159) (lf 52231030448159)) (node (lf 2023575) (lf 7084324435803647606824) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 16577822828) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 8707655914397899292686) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 114359947362336) (lf 9463472261)) (node (lf 125906229436579) (lf 1135023667417153620) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 9127780360) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547813) (lf 6936615357632695353352) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310794) (lf 3408193) (lf 12617039932) (lf 927837191354310794)) (node (lf 33538124849165) (lf 1638520) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 846775145766289422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127393965) (lf 5682236762817187397644) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (node (lf 1080961229026328744) (lf 8855274910680699322396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 1071944680231256096) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 999876089399001100) (lf 1007715) (lf 1007715))) (node (node (lf 122608365609119) (lf 15033983072) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416524441) (lf 837761897721184296) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846086340636) (lf 882808885621522483) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 9372081034554964132026) (lf 8707863079980758712334) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 8781532972581023940640) (lf 2617368583)) (node (lf 2751782947) (lf 116558702215196) (lf 2751782947) (lf 2751782947)) (node (lf 12953575599) (lf 639588116323221516) (lf 12953575599) (lf 12953575599)) (node (lf 15504023753) (lf 6051252706886319079432) (lf 15504023753) (lf 15504023753))) (node (node (lf 12147957893) (lf 3195211) (lf 130855843250256) (lf 12147957893)) (node (lf 1062946280693858444) (lf 17046683768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646729) (lf 720660606197432346) (lf 1646729) (lf 1646729)) (node (lf 69826438324271) (lf 6936669403027247153164) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8043618172539877081226) (lf 3408249) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11363716797751741530148) (lf 963856090218020892) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641372183) (lf 936847139790258212) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 8191048001141289992206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 35736342749213) (lf 756690508633669660) (lf 35736342749213) (lf 35736342749213)) (node (lf 1126003273486450842) (lf 8486457131592242069548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612319) (lf 1112511166905303108) (lf 140202699612319) (lf 140202699612319)) (node (lf 1139548161054703804) (lf 8707601877799440515098) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 92919001325701) (lf 3309861) (lf 129753378816036) (lf 92919001325701)) (node (lf 22542605918217) (lf 102266124582956) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238511067168) (lf 1112485874379390988) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449976939) (lf 8781388844198808289288) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 3490135) (lf 8191291214212866113584) (lf 10268893319)) (node (lf 131403519221903) (lf 6346436651858344083484) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925259) (lf 999897533902471194) (lf 1925259) (lf 1925259)) (node (lf 9372022478413690945710) (lf 8781370831999322030092) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (node (lf 974887) (lf 1080949680529866780) (lf 974887) (lf 974887)) (node (lf 123159665344712) (lf 16577495108) (lf 123159665344712) (lf 123159665344712)) (node (lf 16443547829) (lf 7674584203072756809742) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 783718703467708456) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221912093) (lf 1008922878186094676) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321377) (lf 130853897093190) (lf 15101321377) (lf 15101321377)) (node (lf 17114833137) (lf 8781442897289941483546) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 90170691190816) (lf 1335429)) (node (lf 55528088969251) (lf 837765197531136046) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138605) (lf 630578718045208584) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328745918533) (lf 6936606350433440595976) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 918828891447050372) (lf 3522871) (lf 8781587017975575740452) (lf 918828891447050372)) (node (lf 11342749833) (lf 116560715481146) (lf 11342749833) (lf 11342749833)) (node (lf 680003) (lf 1071955127001006092) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 8191237149027105013768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805780631) (lf 3539301) (lf 1062963868517138502) (lf 10805780631)) (node (lf 11216124826914795126824) (lf 9371720694350722990108) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 184725470445649) (lf 1112496870838009888) (lf 184725470445649) (lf 184725470445649)) (node (lf 16175177937) (lf 7674638245168773726220) (lf 16175177937) (lf 16175177937))) (node (node (lf 52228882915343) (lf 13087752250) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 6862972514117985091624) (lf 8120639541) (lf 8120639541)) (node (lf 8389402715) (lf 882803945067020336) (lf 8389402715) (lf 8389402715)) (node (lf 8523833435) (lf 8707709957593427836942) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1155205) (lf 3211535) (lf 7231916398394055458848) (lf 1155205)) (node (lf 99517145063557) (lf 138551552344184) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 882803942382665736) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 8190993954647226564616) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5570256915) (lf 3547567) (lf 130854501072956) (lf 5570256915)) (node (lf 103915728511141) (lf 138552693194836) (lf 103915728511141) (lf 103915728511141)) (node (lf 1468220762288046086) (lf 78070023610382) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 9298240007368015970476) (lf 6493893502061884063756) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85232590831888008332066826) (lf 3285391) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466419) (lf 900825489059872796) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 11006828580) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 8707800028486463782924) (lf 811059) (lf 811059))) (node (node (lf 122606218076303) (lf 16107044875) (lf 122606218076303) (lf 122606218076303)) (node (lf 67624193466427) (lf 9298023796645367906344) (lf 67624193466427) (lf 67624193466427)) (node (lf 69825498701911) (lf 103358791122995) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615677) (lf 6493974574551758274586) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 10134560903) (lf 3162395) (lf 8191291205416773091360) (lf 10134560903)) (node (lf 11342766243) (lf 131951865233436) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 806229005090111500) (lf 12819325087) (lf 12819325087)) (node (lf 15503794345) (lf 7231844327605877866504) (lf 15503794345) (lf 15503794345))) (node (node (lf 954848893111255172) (lf 3178833) (lf 846773491667009584) (lf 954848893111255172)) (node (lf 1433647) (lf 109961364307992) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 16577151002) (lf 1679555) (lf 1679555)) (node (lf 13503584177088541573166) (lf 8191048000041778364428) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (node (lf 16443187381) (lf 8486511165991677591580) (lf 16443187381) (lf 16443187381)) (node (lf 14430134423) (lf 1062947929356861476) (lf 14430134423) (lf 14430134423)) (node (lf 8121131093) (lf 6493974567954688507918) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293663) (lf 878297595318222876) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 9372080991117006307372) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 1112518863486812228) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14093884496544902529086) (lf 107762474844186) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7379454317793297612932) (lf 3457321) (lf 792723699068698660) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 123156845821996) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691323553) (lf 882803942651101196) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255299691) (lf 9127378952) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546503) (lf 3244381) (lf 8781650074967428808752) (lf 10671546503)) (node (lf 1071961176731410598) (lf 7822176177757792567324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432077) (lf 738678303241830432) (lf 14027432077) (lf 14027432077)) (node (lf 62129856716849) (lf 7231862344203410636812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 103914654638221) (lf 1597451) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564857) (lf 1144000075715772444) (lf 1564857) (lf 1564857)) (node (lf 123159665246360) (lf 2023494) (lf 123159665246360) (lf 123159665246360)) (node (lf 991351) (lf 96766553096206) (lf 991351) (lf 991351))) (node (node (lf 123708011454617) (lf 1080956278874701864) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810909) (lf 1135032463845720164) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843409) (lf 1062963868517138483) (lf 1843409) (lf 1843409)) (node (lf 17114734785) (lf 8781496940485470027802) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 7674584212968361459744) (lf 1335431)) (node (lf 55528894308389) (lf 107214464286772) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472877) (lf 1112467182413004808) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676963) (lf 8190984947447971807240) (lf 15906676963) (lf 15906676963))) (node (node (lf 9961448981879698046982) (lf 3522875) (lf 103365904662576) (lf 9961448981879698046982)) (node (lf 6789194545579406164104) (lf 131954281152576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1859779) (lf 1112477078420455438) (lf 1859779) (lf 1859779)) (node (lf 13429788193594314407980) (lf 999873890375745544) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1319065) (lf 3457383) (lf 1071986461069115462) (lf 1319065)) (node (lf 106114751783085) (lf 8412499009715336232988) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670284) (lf 936836691409895456) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974449) (lf 846753700457709580) (lf 1974449) (lf 1974449))) (node (node (lf 88521357615255) (lf 1638595) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825541145) (lf 6862999535715749363752) (lf 3825541145) (lf 3825541145)) (node (lf 8389353501) (lf 96765009772592) (lf 8389353501) (lf 8389353501)) (node (lf 16980599019) (lf 8707745986390446866446) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1613957) (lf 3326223) (lf 8781442900588476366880) (lf 1613957)) (node (lf 125906229436549) (lf 86871887822876) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 135798813409288) (lf 8523358271) (lf 8523358271)) (node (lf 61029808136231) (lf 84671522357256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1728659) (lf 3260741) (lf 129755526299716) (lf 1728659)) (node (lf 130304812916909) (lf 139653010145376) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 936847138313863182) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 7674485122781442850828) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 1135017067730141212) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 792723702357032996) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 8781713105571002810380) (lf 2007267) (lf 2007267))) (node (node (lf 7010483411371519295630) (lf 1138808) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104750433446281242) (lf 9371900844932887904296) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 69825364451359) (lf 1062952873400696883) (lf 69825364451359) (lf 69825364451359)) (node (lf 14020088513050675347516) (lf 8707583863400931000346) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 747680011046158471) (lf 3408159) (lf 8781650066171335786528) (lf 747680011046158471)) (node (lf 11745419427) (lf 95668115193886) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 806234502648332300) (lf 17114325151) (lf 17114325151)) (node (lf 16174882985) (lf 8707583853505326350344) (lf 16174882985) (lf 16174882985))) (node (node (lf 954862087519273092) (lf 3293521) (lf 7674728336952530599984) (lf 954862087519273092)) (node (lf 61026184060943) (lf 7822131141761518780444) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695939) (lf 846775146571595802) (lf 1695939) (lf 1695939)) (node (lf 140203773452495) (lf 87970325725196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 33537319477261) (lf 3375485) (lf 33537319477261) (lf 33537319477261)) (node (lf 9002857885867424759972) (lf 9371954881531346681884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 12013928496) (lf 14430150809) (lf 14430150809)) (node (lf 8389566517) (lf 8191075022739054264334) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293657) (lf 1035935127148740636) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504349) (lf 9372080992216517935150) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 114361222430790) (lf 1843297) (lf 1843297)) (node (lf 17114816735) (lf 129752707727386) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 122891) (lf 3178801) (lf 8781442902787499622436) (lf 122891)) (node (lf 10920724715757726105608) (lf 138550008840236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115557171361) (lf 98415686500364) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 130851011411976) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3162463) (lf 1062952873400778812) (lf 1253401)) (node (lf 1071961176664227982) (lf 756690507358601244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062963875027648652) (lf 12013797408) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194349) (lf 8707601870102859120652) (lf 16175194349) (lf 16175194349))) (node (node (lf 18144022454295) (lf 13087506460) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564851) (lf 9297933719155262193694) (lf 1564851) (lf 1564851)) (node (lf 745555) (lf 16577593424) (lf 745555) (lf 745555)) (node (lf 2089207) (lf 114358739402766) (lf 2089207) (lf 2089207))) (node (node (lf 1008911880453079196) (lf 1135014319756378152) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 95509714816837451367415836) (lf 1135023662652391508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1859683) (lf 1071971067906097203) (lf 1859683) (lf 1859683)) (node (lf 16980385985) (lf 8707745992987516633114) (lf 16980385985) (lf 16980385985)))))))
set_option maxRecDepth 524288 in
private def p41572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e0d381ab0721483e129912aa41b179c28b492f920a24ba2edc4fb0135175e02084b08793176c27085d686bf0d0c205835f079200f411680bd0059482601a84c5096148163c787790d921f5a0f8c34303e11c2e385851ea3bb17ec40649cb80ca20d641a895b103d27160ad8ee083930dec1bb81c89303192413448d591aa134a4bcc8bb11b122be046878b8a221e1e41988ab11c107c622b83c8839f023441680670267252c4114023839e12148e589c5132a07c409981ed130226fc011878a826726b44e285a512f9008e3a98777090a472c4ca8023026625f40f9897901c60e8c3c3895710a7242c42981068f17271427784dd010e020c7f183e107ca26444c582cb05a208f438886b083e3472c4ca808703ea07c44be898107ce04cc7f1476585ea099437241cfa04e008e3b289c5039e008c0e587f3038a48120e7c765138a1ffc011c9990046072c0e788af010e021427681c109ca174c07c81bf08ae10dc2d989cb132a26fc3bc8799073a1f643c58969a3ba25a2901c83723eb257449548af810e072c0429209039f26648fa87650396021c0418981039e271421e817b082a033406583d3132a26fc4d18991073a1d5c89688af0699008e3b280230fe22712011c02313310716276808709ca02142ec85d30ab207123b2c7650f62072c27784ed09ba021c2728085135a480c9079205242625e40ea8981241a114424781bf083a15644c585d30fee26e435b86972151484e90292030eca26b48db855f0b42268a8dbc4ed09ca46dc22985d2a40b072c043808503824812907d20f12f9480e3b287b11332008c40347658eca480c4cc5205a40a2602907c0870106055c0b08ecca40720043fc920f0396021c0418981139626e44df92030ef2112c3c787530fb225a44b6896b12c6257c44d921302f6472c4be899507ce0ef619d81330779484e1e987bf0d2e262c20e840512fa26540ab921186760ef2907c1cb010e0214904520d810e0214905c37b06ee06fa3b2c7650396021c0428981241317b40e0520792d625a23b2c4610396021c041817d087a47d40e7817b07a6032c066899113460e4c3b2834d115e11a2902c087010a480c7f581811f19480e0438085030a06347a252018b0e065c09b51ffa3ee02328fec8371177257445d51fba29220a28fcc08b094a47de41988ab118545fe464894b1071009647f895b11ad008e0e58087004a008c009801b09ca02148fb81c10ba2117c0df917f135a077c4bc51f79302075c4d651f59302074c4bc51f3824601ca445c953111522664b58898942f10e421d8a16a3e31ddc3c551ef88b60bd20e7c97d039e26028f6c087081f103c1e751eb8c3e1d3a8e6d1cd069947a6322874ea3cf04a403951cf86721d648e751e5825207f28e7c777072e473a8f1c11f01a9478622e86e891cf1ddc3ab91450f124774473515584f60dcc8aa8870869b0ce41a641cf839e26628efc96311c920663bb88531032255c3c451dd92d625328edc77723b521de49f8876911b3b7c0ab8eca903b0dcc446881d23b725343c451d9916225464a98950a397021c1a191caa3af21dc49f8954a3ab1aa416851d3a02e40cc1598edea3a30e843bb83390eb2086c8e7c78906964736444894e838b11440df41c183820e1c0e248b592ba219240dc81b1169472e22683c8a39323b448fc93f123d471e4b1884ea38b21340834943903a250c39c51c385f621328e0c889109d22be457888992c622228dfc81d111a0dca43ac95310e924664b58918a37b041c1b99155109924f649f893ca3771d241c851b98f3a1d3a8d1c01b0026468a8dbc4ed09ca021c04280250046006c00985d522fe07bc0df51b58c920e428d9c81910a546c61a1877f0f521d3a8d7d0690566431a8d6c34106bd46ae0918076a353418c85482b31e05469e15a909e87770cec1dd51a5899e01d28d1c4cf00ed468648c896b1099467e10e827aa33b24644b58870a33721c417dc96b11cd0be617c838505f546661068268a32f068c0cf814d232b0d0c1e5874307212bd657a8ba107be2ea21e7c3430f460f3a8c9c343079146463b487cea31f11bc1b99155115946360b9918b810600dc04a5189891211e41c8518781060b1c27e8039012d24b649688bd929622f289ec03b227946161b9887b12a622428c1c083007613ec04b51818572025a8bfc0ed01d61754276802ca2fb0214056517b854a0234440c317105625744404815811a20b440a88bd094d45e64179177926e23e28bac4930c32129a8b9c4f50056008c28191718cf613c28b7c11b01a945b6460886f920a21ba8b5c5890e9d45a616f915ca2cf163427851658a061c1c28e51638f7a1a82046c07d0119458613a915f8096019a8aec07f0145456e14d807491d3154439c88e922b3258c4a248c592b623128abc6f50d3945564b5888ca2a7113c17f515185ae1bc4197514f80a2028a380c4f50e02140c28e514d9052452e4ad8834822b04541c8514992b6215a8a3c85912ba20da291c92f120a20c2290c52109aa148a1b6c36706da11aa8a2c5270aa1450e28386eca2831e0412e8390a27f142c058513d89f612ba89dc43d03ae11ba89cc77f0dc244de132864aa26b1b1c12a82e4a267156c0788578a263180430e512f85320a241c8512d87260f54234512b8c021902894c229046600b23c2c7770f09) (ReplayFast.packedGroup 6 0x257603e91f892b71e0c899495385564ada40ac4931029252e28592aa92931a0c92849478a0e48c24a2c50b24f124fe283926c9267020490049278ef6483a492c083230124563bd912a8c871dec32146418ef61902252c4930949128e24984a2894f124c25343c186760f022a8c77d0aa1244e3be91448f131ddc3c445538efa154a3ecc7790fb11f6e3bc87da8faf1de43eb43bf86760efa09ec081027904ee040813a8273020409c44b5892a12d225dc495097512e624a84b8826f020409b40a580fe02921a5c33906950d3e19c834e813f01fc04f40a180fe028225bc495096d242e21c912c811701f4045409180fa024245bc34324c922ae28492ae908722dc421489f916e227a43ec8b710f9215645b88549097254c425484592a6211240bc8ab102d22a645588a890bb22ac42e483f915620fa449c95d1125003e4ae800e90db2574436484992162122477c90b11dd243e49f8914920b258c4a2489592c62252408c963102123fe4b1896091a7258c489489b92c6226a105c96b041502e64b580b8914f241445348139296204a464c94b1191223e4ad888e901f256c40748d192b624ca467c95b11fd1ce64a48738919b251c39c4679924e19e244ac9250cf11826487860889a723442694893919e134a448c8d309a5223e46684d286e722541b9486b91260dca425c89106e521064478372841721ac10540b9908202e2422c8450171211e42380b89093212405c4843909602e2408c8430171003e408800e902f205c00748139026003a407c80f001d48260b4809509b205228a7c07f229d481624d92088bb7020c2ed513f889248122ebc49b0bad052e043814a828f021c0a3414d810e05320a7c087029d02a604280a8a27b021489f40b1810a02c21e8c34307a11fb63bf87ec8293021c0a44535893a14d204cc0830131026e041809a8127020c04944ad893612b289bc781226d192e3c0864a8c1f127c30744ab893612aa259c49b096512c624d84b0895f126c2574211868a0842055c0850155025e0418096812b020c04a455b8f06156a056c50b015924de24d913c920724dc481530787220474982c35501a94c0e45d8820a6031c7c40552ff85ce0e4249cc905127148562849214a5fb1884316874ea5f7142c17786e8a5f3046c97352f7890e4baa97ac4cf25bd028e028807f092a208441b88c700ca019c05080a3096e039422392f384a2455240ac2b30c322052978c07f104220dc03280a101fe05f40fd52eb80ae4baa977c63b0cc94bb603e92e2a5d701641c852e7a5ce035a974c66f0dad45560338065073e4552973c01d00e146768ce827aa5cb24b434e48279156209a971c51311b220ac04552e18566419296fc12900f70a6c03cc079002201ea96ec7bd0b594b6e230880aa5b3156490f52d78bda202a8acc3730e724564447424b852a0e42121c24b002e090a056c08500ba0bc405652d58ece1f3a969c48f074a0eb406a52d1874e0352967c1b107214b362678072a59705ec5215291853a0e427decfbd02be4a427decee902b23ef2964c94d0f09225e1b988b7112d21664ae8858a58f05740b18fbca58b009c06d52c38756123a960c96f257f25443c248f58a8215243a748b5916a23d295ec66b0cd2182c32552bb80660a5c12552b9893613cc25652af810a16340db92ae9d9f4ae477181571d9d4ae60b0815b1f714ade1568f04a56b2084415c95d10554ace15690b4a56317ac28c48f991f224dc45f43cb868616441e552af82920074055470b8bee1c2a956c055006201c2955c7e505e61baa952c451254a071a1e6c34308ae0f32763c16302ca057476352a986860f32953c2a91e1d4a961bd848ea547119c18c52a18c62091a94fc173253b047c0fd529b8f7a1a7a48ec9531239221e4558886a4971f8c92552998a5a1d3a4a2c9450e714a5e01b816d017a037294ac01f04894a4e4008b10a523055476a528b8e0a4a2a947c5ab251b493446c492b9256257446c488389921482411c31b1046252c441528b8fc6200a944c7f70401215e42b895b117123ae4a988eaa50f096417b528586860f2a941c7e30bda4a063828802a4ff01548be52458fc6491293ec055005e01d2434c8ab10d149ee34186810e9d49e60d69230815f0214057527788ce079293ac49b006a131425752738e0a29ea8e3c24706aa0e42472d1c711c949c627b918ca4df03fc06b52318bea48c2936c7eb0bb149ae39f87470f9d49a63f186eaa4cf1f8c40552658f460f2a931c49f0e9d228e4ae88a2a4c32ec41ea8ba6a4bf0eb4247525d86aa036a92dd21f0401496608f8200a4af14dc2d748a5926e229292ac2ab05523cc2419c8ab1065494e07f8064a4a31c14927c7dd0dd5219e49b8866a49b257447a524b8e0a202a924c17303fd491e8bb85aca48b17b42ec523d810648f2921c1630b59490624d84fb007618c4257523f810a48f602a80aaa4771e0c3bf85dca473136426a92378f061dfc2e952358e121ba242dc93710b548ce38686eaa4631f8c2ec522f806a01da3e1c7c30f921d3a916d219011948ae2a380d6a4530adc195408f8f7a023a913c11f0a8e02f401f80d6a44b1c14406408f856a059434f8523011d488e34f9221925e23ea90fc47b09160e4290ec4d709ba486e1a3834500594866291869ea42f09d41114885920a221290ac1ad0ba9)) (q (ReplayFast.packedGroup 6 0x235aa6dc5e703025366a698510a9af20fc47054d5911e235aa69c8d722964abaa68d18d2051533e0c080a0a99b179c28854cb904e2382a64c00f298f204442054c58fc60f22a61c8c911b5530694685b0a97f14242ea54bd91be144aa5dc787011952e62c18892a96f06b4928538b835a4e2a43fd14b10fd52d60c680a4a967452ca4154b1803a01daa57c58d038d52b607b805ea95722ec25254a98cf61baaa53c8b928fd529695791fda3fa129a9aac03b26a951de3b79476a94702ec1c854a1894e2304461886f104e0894a4fc00500cd527694287ab09e14b3609192cca9371ec435c54998f464aa2a4bc2a7292d50be261942ea92f19bc4489456a2db45b4112549584d60cbaa49c82700cd52462f68572a91f4bfca46c1bb0155522e8b0861926ad522601b84fb285922464978890a90f162c27854858c32128aa41c0510141520646484d2a8ff1294a3f8064a8f716042bf84b700ca0394a3d547f8a6e49baa3ec5df0af151ee25284a7096e12e429d860111d151e62678078a6ab02f494b93550bb551de11e91aca8eb1f8c372542d898650b2a39d23d08b649faa38c2df0149502e0a6940b029151be25288f9270551b61cb8788a8d7115c0a654698a1206dc91e546791fe1efaa32c2c1012d518e0be81e2a8c306342f1941ea8bf4e0ca0c945d907e23f2a2dc181255d5166130860d0421515e30c9156a8ab15ec447545382fa4c32a28c3490445455e3379156a5230a2c948544f825a04641c8534d8b0650f42f1914926994bfe05592ff22f951369f98090a8970bc41798390837b06ec0de8390a5ff116c97f53838bc64e0aa24c0bd0299511e278814d0f564a12a22c4ad095e510e3109384845f08bc016544186ee070aa1fc125041a0e42a1ec1850b0e04da92ec12524b950ee28580aaa873016c02e8390a81313e4a0452cf836a4b3aa1bc253233a249aa1ac4f926b550ce8c085dca86300fca17c4f9285b151c256542b912e23c42a889130afe16aaa14c5830302216c09b542782424baaa12c01f048d1936375864d0ddd508e092811307215086081889711e1507ea0c81e3283b219c41d541b824648028d5c031235550660c680a0a82f1c5435a54158aaa14d2a09c0510302054ca08c0a1281f4534045540d8cf6459e0439166a817115c45b54098c6a4e42a03c04500c950169f9808aa80700bc04a540189fa0b1c01c809a813313f41608098a7ff0a9404653fda7e2453a9b5c03326d54fee0cb80a4a7f303543b880d6a47f06b4284923ea7ef142c0569213247d4c2e285930aa7eb02349f9d1f7094d4fc69e28836a7df19fc9f6c67d0e9d4fae06a80d70ee246b29f4c4b905ae18ec37453e78f6216a29f2c611094d4f8e24d84f909e14f861358066a45700fc91553df804e09129e3d3c722bd037e25c917f229d036606f801501b14f760958202a7b7163c3a753d9a4a20bbc05681ab034e484c897848706654f5e0258829105a231409988bd27ab12e48af84a7094a180412986410ec2246c469861ca7a7068499953d185760a449e7c03d048a009c06b53cd88aa22da9e5d2b501154e4633d82bb27214f261529161278f4ad404653c5905602329e1c837107220ac9e0c8bb02664dee9bd808ca77f215448b53bd832e02829ddc50b24794ee68a6914ea76f015426391e6a76b1f1c3a753b3906e20ac04853b18c524ebe2618936a75b0b048c153ab905202429d4c0410c6a12ca9d3c5fb274b203440593a38f3a1fb29d0c7a10e9d116622c87a90fd947ae31391eaa73f187448788cca73b135427186b490d7247c435539b85ae0c5a9ccc03f0c524e529cbc0ab00b60e429cac4c3095d4e4e33d93918e061ad29c7c67b0dfa1ad29c6d30309494e2e28485d8a7134dc49c3c67f0cfa4e1629f85450e9d04ee2c1813aa70715f42d54115824e04529c0c8c326ff20cc045537d894a231445c537ba2be4de610e84a6a6ef1c5431586b4a6b700d42a3935aa6eb231c415808aa6e7231440f537189f21c5431486b4a6df00dc06e536d80720ae4049536b852e01c29a0c705128e1f8c9a053698fc6174a9b3c5fb0af14d9607980f700594d8e8a580a090b7216c41d80a0a6c317ec0fd535f803a01ca9aec583111d459e2839166a6b71314256535989d6251a9abd303094d4d5606b876f047a4d4e1d491aca6a3135404a534f8bf607fa9a6c8f30b554d2e9758070a6931c7c15c934785220cd29a2c4fb007602529a1c04522d14d0627586e4a67f1fb4402526d841e49b299ec5fb0aed4cee2678578a673123410053378fd60e4299ac90512354cce0b3930ca66317bc2ea532f85360cca996c63b0a9612ea995c4e10f5a02bc1759284a65315f446a53278b0604e2992c48d0e1a0cca44fc89f12e94c8e32486e8a6431a7c98fc4d10b594c760b39200a63716344a353198332225a98bc63b0cc14c1e01e9306a62745242c19313026d4c56425896ea627002c4475311898e01e2987c033051e01c2986c0bd02914bde23b92f6a6170bbc8be5309a25e0cca957c04501414aae156808ca4f3043c08e8390a4db188c932c6450c1d494617792318a1602ba907c04522b9480605e80d6a3f3192490f51978bb246063d484592509451616f914ea267065c499912d80060282895c02701a925ae33782df0dad258e0228829229645724b0c087232d) (q (ReplayFast.packedGroup 6 0xb0c04d562980ba0bdab13c3af053d17ce2f9851aac2f585c8ae562581fe07a2b11d28d0b5956fe9078251008a028403280e3088e56fab10c3a525d5587e274802ca9ab5354287561d809a061c050561b824601e2b0cc17d01fe07f294ac0112529585e41e89390dad5856483883f0141584e0d5912eac230114b07c5132996019ab06c5132996457ab05c0c1033e0522b04c1770125581e0b19276ac0b0d64120560382de22aab00c175090a10d2affc285041a0902afec15b026d18ce14783348c4b18cc312874eabf71424055550789b2541aafcc035096148663de866f243157de19d8443112d190e12986010c8548d628582ef246957d60c592aeabe71bcc28a55f18e2613d428e55ef8cde19dc9cf55ed92de1f62af5c62b09fa0b1c9c753e980a2452c46293e922b957a6233831aab5f17acad755e78b06055c09b52dd82c6178c2be92dcabcb057c04855e392561a72aa8d27f28e65542af0c6010ce64cd448a555f918a452c028954d0142152caaf55df808a4bcc10e8066abbb0bac173927924260802aedc04b097123e625288f90b515766055820100b6017490f55d78bee1482aeac62b0d654dfe2d6937f11f9574e07f82028e2f031429a45f189ea17c438b8518aba347ec04555cfa25e0e44ae6c47d0659572e3e586b2aab355640484367872a041a086c0e91225041608683670209572627b9402ab8f13ec25655c5a26620a2ae1c54b01fe15caae0c045105220b48a5813322ba0284033806501c6111c12895bf873e46f2adec03b096556ee02294f5a9ea0192adcc1230af156de0258064809301248df55b5804e005c06d52c5807a4b14124553184f6475c3c4434f869e22244a79530903b09c440e55b3843a408a4e5c04513964abaad8c21d043e1002a12c011284956be280851aab5b1bdc28955ab807a036cad4c027048d569e1eb8a90ab4b065c95755a3855e0242ad0c5050155567e3ab8788a9e70114a798066ab3b0aa48d390a8ab37436478d5599a6ae019243ec87d124503ae07780eb0059565e02289cb22b95656022804b1971564e382866aa6df0d041a3936eab23235c2895133a292452c899558f90562364289558d8dfe547aac5c3cd2552080242bc857026d562602280511c3503d607a802ca0e70ad41599072a1b3562486c82af20f9562615482a52105561e1518efeab0b011404f5583a212065c7cd558192f2144aabfc2ad054e0aac77a557d89d6136437f86b0aaf71d64a365579899e15daabbd1ff094955d627584e12ae71e043bf86e4aae30114033556f807a0352ab6c319110a52f2ab5d14b229d451e8a38932a94700f406c80d70682528aab4d2eb00ed559e337888eaacb1be428a55638d12223a9b1c04526c620a2919c7e32465558615686f50d3d557e0be85d4aabb44b409b555b805e01caaacd1790b55555e2be8892aaab014425c5553a5e60232aa8c07300ea0964a27554f805e519290cd2190121553602884b6915322a447e554b8bf655262428202aa8f13f48c555458f0e1452979c045241e02840338065088e038c18192f2aa870484aa0c35301a954fe02584b6aa7b25e4252553b82b6022a9a8c02f26a249faa32c4fd28c954e6285927ea3830d3c8e081088d771d543c246b38d66136c35d410b821617a4a9bc85512191e862c6814a84bf00b490d825f07211e7e3cf87a109e154d622487d6aa670bcc0d580aeaa631d643c452118f324842954c44d255154be3c787d6aa5b1d741cd83ed069954ae21f846a879b04fc1e640258a1e00942e15529873a1e248ec846aaa4f17ec2b9552591b6144aa91c6f90a25548628994d722b9547e33d86b6aa3b1c4c27a8518a86f20b441588bd22ea50dc253551b85660232a8cc5e10a1d545e288826f01ca54628a1c7e322855396a618512877f42c4a7283bf1ce5545615c809aaa03117c3f64be18a6a4fb21dfc3bf17c242baa68c66d0f621ada5f0d51529a2427ca8b84a50a6e129c3088d651ad22f8485a85e7299a4934160871511ae236c35d8037118a04cc3d8809b28f65402a8cc5e12a1d5456a6895172a2a427aa8bc8bd11b65332a8ad175124a4192a89c53527dd544644789290d3d249601c8924aa1f1bec49d950d923a23ac32087350aa150de0258821118e019403384b9073e50da1dfc3bf29f63c12a85c13328fd542699a8926a8f7012c2be947aa8d751ac98654178c02040c9ecc27b10e721cc30e51b38ac214d25f0c04b1042231c46c8065096e144407f854b0bbe15ca1dfd09f077e42ba4abc1ad040122ce38493d8877f3c1403e8493077e20ac45d808b011a129c25282a10c221674449866d0d1e505c85a43bfa05235a46b2804b0926208446388d900ca019c25c84b70a22144c072839f020e094c2ef85e10de221348d9889905f646fc4ab88b3091a244c2a8843723e211c4406895d0e6222dc5f0815b077d468608391a1124d4efe9df861caa0f13ac35a487391a621caa82c05b2311540e3c491d908d154060a885aca9ff1634a7ec16d261953eea7b94f98f0e5332a7bc161011553d6a658510a6d3141c9b454f3a6c6207aa78c167034a4c32a77c1a103f54f4631593d0a7db1aec35a879f27d953b614882bb066953ae409882ca9d318a49c754e78a1206b405554e5898642b2a71c1ad03fd53862468202a9bf123419a54dda6c6) (ReplayFast.packedGroup 6 0xabc61283ff0c221ec435956f586b2090ab79d4f70f0e483290cc2b5243147061ca91c0a88b130ca22542982ae50a2989c081262559a61899668abfb056cafe5355a6aa49b29a6c15726994d06283934092d71bd44b5408f80fa023a8adc4cd22b55b3615a96ccac7b17d4b1e56f18eaa1e22acec3d32b3941ce1569072a34f0ab48d355438062550a970c2b525c153b638a94eca6ef0aec9bb4845867e211205cc33f0171182624c860890930cfc4244847867e211a421c33f1085082e19e820a90230cfc40856c589fa5b12affc0332bfd598621f9654ac9f1114b2745f18a0217c2a16c03f285948462229210aa67142ca9954158b12505298dc1a526354b9697284a6ab8f106cb3055bd8076571a936c4fb2b791a06340926caddf138c35b56edadce144ab75c48106695ba61578d32adcf25e425356df8c565886267866a984b0abc612808c9bcb13d438a829b099a57c419a852109c61ffc35b4d23889e0bf268cc6f50da933b69ff82a5184b20c443796d6833f067c0fc4c21852e01e260ac57d0b891cce3998d91092601fc60a857d2dce30940918c21099600c4039849300fe0cfc19e8043102653ac41c81512dbd305668c8c2502463084265803118820cdc60a8ced017a379469185f923ce059c0d182032c4203526f2cd19092601fc0b094eb00a2379268cc49300fe34640b094eb00a235c268ccc25184217ac09184cb092601fc19f833d1a32204c41c80a102fa5ba268cc04300a23462b74c49300fe53ac0a881fb19f95b9ea7b85e3031a20a48a588cf111e0294367c6cf0b8d5b9641488cf0b8d5b8e36485c6adc30a5c8d54c25984a124c03f833f067a30ac022881329d620e40a881612dbf02840be8cfd2db317e494e407b824601ea68cd1e71a314b3601892cc8e671af4249807f067e0cf46b88051101e53ac414808d067a124c19f800f118e203c45c88170e660da439b84a5094e12e42ce864111aa246c3478894aa830494aa056cb85525b2a0d1c16703465a1422681fca94f207ca534c259af2124c03f833f067a309440794eb283722e48fdc8d7094a36062d18510988b5a9c6c04c4182b654ec8fd96da98433084620816102ca056c0a8849300fe0cfc19e8d79188a129429b85a30a222364007805119c633a6018941a988b01fc19f833d117222f440788db00a25a9c67180bd1b6e3464b638de49883056c0a8849300fe0cfc19e8c25101e20a440f88b911ae023425284a70b4614446748c41017a51fc033803d043a3532612c051008a30e2610c49300fe5b64a75808b008a20a44158c4122922364b5394cd2db6311461294f118415b66b6c96df29ee20ac46c94cd1bb95b7e249895d011614dc41491492db6338c68c96dd8062046c98e56db867e0cec09d56d9892601fc02894eb867e0cf4a75808aa3c34784372565b8066596ab2bc4cd00f61c8414d96570a41581601e9604adaf0cf419c8226adab124c4ae56d3892601fc19f833d008a144c40b88e0ada313ec49245db8076176ab67c4fb24e9485e19e8339242d5b3619d833902ca1ef41ff56cb86760ce40af846707f5515e1539456ad9305ac1e181a3028d5b1e0d2858d02d60522b62c2c9012d147627a871b0a39479e01891e6ad87046c98756c185be45eab5fd44f00ed5af690687872c715aee02a91e6ad7300d4263915aa40314dc90056b78d0e223ab5ac2cd23055ace0a484e101555ac626495f0ad5f1bb42e356ada56a01a2978c04525e15aae223825101c64552b54c0c700595a9e2f08510ad4b0114a0c56a38afa16b2931c49d24c55a860b6969f817a51faa4dc5ad0cda526ab4ec2c70d715a6e2619240ad3305b445555e3abc6144ab4bc2752c195a563798512a92b0b5ca4a5693892a507a9cac03f272953c62c694f0ad2318a425553a989f24ea2a69d4d329995a3e45c88c3117a452c41388db22ba019c1848512a2db45b4253568d8bca1442b0ac18d0bc615f4b0a568b817a053aa49d49311855a262fc8520a83f15f444753cd831a507a2f9c5010be5227e20993cc8ddb11143cc83bb113e1f5a373c6ed09c61b9ab43c4fd01355a1605e81468dc715642ea46dd8dba1b8c27856838eb61e5434987be8ec71d8c1a656778eb659dab40c08701063b3e7638eceacff16e4086567d84aa1b1c48a567b8eaa59e61d08788acef1a643ca83e50f7d59d61d1959eace70e848f85671916225448f8566f8f320eeab36c39d23e1592e222964aa57f4afc4b2476589de1394042876505f159ae0728106a8db1d64a3656698732540e3ac9502accf115417a56658ea61e22b31c75f069959861d2965f8ed646b2b2ec2b320d5596e1478244acb3481ca97565783ee0cd2b2ac78f0fb1594e22a86eaa8db4764a365651a6c6022aa94c7532a5157f62c195fd23f60242b27c7990fb1593602293cb00cd592e3cc85bb0fb15926026804f1095229604883ff10f7229441742e5909621ec172564790ea09eab22d20710e1590e45e84d2ac8326bc4d6802cac7f06840b49209012a007426a80aaa3e700c48f9563d8fce06bc2ec5615ac2a1712483c83f120d58ee1d78390ac7305840485637862e0e6418c563585464a8ab19c0730cbe01c205ac0b501c604da024c047009158c60b6918aabd30a8caf4562fa6860b7c43fc87f062d58ae01c962aac5b00e41618096ac57)))) (q (q (ReplayFast.packedGroup 6 0x124c8be85091e2219bc6318f091e1a5834aed95b72e7209ac31d80ff1d964664ad58355259d254eba18e128ca73b7cba18f0f0ca60b5c70986f9241a236445d84a70c22129429b88db02661be478489530fa75834adb826b01fe0d64ad54653ae86142c787917d015e0074008804302fa1af437c8e130fa62a1454586530cb2197c5448a8d150e298c493875504f224648ed47d38df23c24a91960d11b2236c47083070bce22ec099886903ca0544a3f46d7ab5a236445d84a7094a1d8446d813311ae231446f89390dee56dcaed953f0c7a18fc30e81030202149c4888917112e57bc17d894305ba1b5c3e98550af331d84bcbd131122a2464488579592862532bc9c7cf10094b9686786f50cde4b9483557918cde433abb2c1212ec95e3e2c19566af1b19bc972527d899e0a5c93e578bae723f4abc4c3ed239d5e1e30c9760a5cb186415392e4af0b0d041a28246af070b0cbbd57818cde42aaaa8c4cf2aa15dfe37b89baaefb1f8c96b577b82f2024abbcc221239d5dde01881110176035abbac63b0ccd0a4e149828507215dce0b7814caee30914123835905a15dbe4778912ae670d64b0282472e663c424a9c6f912a63c14ab6c4672ad95db63379738aed70a5c02a9769899e46aabb3c0ed07215d961aa956ea5470aac95156bf899e5afabb1c111017603f20a2c0f302895d760c2975cab0356048ba57618cde4b92bafc53709455cfe01982932e7d5d760aa9276a5370aac94d57558b065d52badc6191365544633786f52a215d6605d80bf0ab510ce161835902f210cababc16d00720b0c049575582ae16aaba9c0bd0072021426b84d9005a53f410692cea92f124ca4b5751817a05bc06b574f85161924334574d8102160c906974baace235aba4c2c32c09092e143824aae8f14dcba2c0ff0ae95d0e02a92ccae8319248cc573f86aa0902911d2dd0f7a488ab9ec0bd02da035ab9dc0bd02de55bab9cc0812d955cde2c6968aae6b1864153869cae6718441509156ae631144247414588ae05140e1555180aa00bcaa8572f82da5a1245ac1630bc64b7445a9276847f0bac0578451066108be11f822ea7bf00549ef572d86820d14124572b851a0d54121572980864f8494a5727855e41aab92d68b02f55c8e8bc8090a91b016ca46572181da15cab8fc58302b616b2b8ec4d909d61ada97fc05d25fd3fde0b2815b1fed584e15d87150c560a441b482430682584ab8dc165208d5c6604891f709495c56b8a9070ae2f0bac0d580a8ae2b0abc85b5613a73a584c17382eb15325c4e24382990669584e8be80af065e016cb0952ad82364ab2b87c2ef0e06123419854bba976144ab82c5cd0ba215cab80c05b0376156405d811301f94e0e0b09382addf1354b7756f98e321424177867b24d15bdeb73968cad97161c44753db86b24b14121939781fe09ac03452178e2a5752667c5830afa402a653c587030a04e2622c34706860532620c0f301da55ba452c733194e3104282836105420cfc19e849300fa0234414880f0086229490b8c45242e0d84150808d106221bc62082c52e02333a90bcc411aba34ce282970e99db17ec0fe4ccf9a66485c6154c4599fa333c6b24c4198820d84150808d092601f419e833f1052203c021882b11b2334c6228d7899a714240db80aa86c31ccc1b08ca690f7024443d83fa90270a4c038436199a614141b08813114b02ac0d08c409027229419f833d092601f40218813105a4e5a452cc412df2184466983610a0a0cfc19e849300fa06840558043101e22e4253436186c2334cb7b8ced2e0a5b2c68588a50f624f6ab65c08b1062229cb658d6499db05940b08d0a86c35be430883612e2618acb7c861119da34cab89cd052e230584a0256f999a61f2c9ed545382de514ab74c0bd02de00f41ac80dca7b71c4c35951e78b224f6a66cc05523cd334e66c86112dd25bda620cc4119a55bde1b08d5cadd333b43158d32a72f0d849cb808cab9f179428a4cd98e2233624bcc4a512f2145a6d1c53701b1337626c84eb0d7133661b095070d661ec4ae58cd92b9e368c45290b099b3310466c88a527a63372452c33b0672229266cd3d319b1573e19d833929f6341468588a58552059445253979aba0aa46b24ccf85525b2c43d808c86c30d84b7c4c25aa8a022a608c509035a02ba1b0c71506c1303e26a84e30d71303622688b697971dbc8d64a99a4264e5a439c05b01551cde46d96a68e571e0c07c839086d31e043314361981a0c041b083690e561cdc19d868510e62a64606833f06760cf4249807d1aca5ba40468a6f1052203c0218c0f066245f42268bca981f0bac45b8d330d6618446124a99981a0c041b083690e561cdc19d86852dee21ce109862b05221acc19782eb116e29bc5328a9910e6467a606d709181a5c2419b8c11065e0cc4054828908e6120402d8c0f2b9d3046b84833705ce0bac67e8c11090205d493c81f8981b0cdc606832f066211cc2408c0f225e31040d88cce981b0cdc1758cfd0902069c0d08335225e3104606570f89921472b86c6eb2e171fcc19656f79aca057cb7b8d32ae130584b83c7cb0d665c163089404ae07203c40f4bcb86760ce426a84e30d6e4ddc45b95c717965ba42468d0aae03141426695f0adff5a4c46b56fd894e5bee4bc96a6adf31ccc65356f7811620c4453833b0672) (q (ReplayFast.packedGroup 6 0x19c032826b01fe5e8a09cc1392d323f6a219c493118a51ec44741399cf2433409c83d1a93e41aa09cce79219a209445c88bf118645dc413815722925b6c4628583010214242d98493027242c43de888f218635f42d786710ce6012c25b80650202505209cc583025e0b0c0bc835921b658ac29b84d90b5616bc2ef87b1086610d41d9844d02720f440be87a90bb120967db85b32e6642c425384a50b06055c04084930f7a0aaca8884670c26184429c853b1afe35ec6bc8d7d2186433c02586812f4a2084412881f1126221446286730d0e12e4466831b123e249abd2c04b0a6e3f8c032834906ba0404200874f11421e344629415096d5e8e0bc83592e925e7e013956eaea719bc449549fa2ea18641538275118645b4413949ea82f23bc08654158a7614e4474522391de154286dc35902f200e406c80dd01fe009c034826b2e913f8e032806701fe09acad54fb78a825052454c8a908011b5e7858653ae86194c36b94172f3e3edc7f190272f4a5eba7f1cfe3207e406486bc6f32b013f8e24994cd11b222ec8ba907f0de65d34b4c8fc29f6f1b5ca0b979f1ce2124c01c97a31fc640ec81f86f30cde178428788d911ae236c45d95572e7204cc00096a11f6d3f8e36b94172f3e5e8c01c8e7109265ebc46c88d711b6493445d8133094a129c29b861121b61bcc3378fe3151202f40b6929728fe4dbc1aa80430002012cab3857b29fa05340da92850e865d4c04d82a121d2488c86b4fe3951247047f592dd1fc5436e87b92dd1512436abd7d68d0a261bcc87b57a3af5e40fc37985130926235c8e097a2af5f39c4a6682132f5e5a6446b849323823f4abd7d7a921d95eb637990aaaf57236c288579faf3e1b5ca0b90270d7a5eaca6688d9117645d4bd49076af571af410994cd21465ea646c88bb094e236c09988d7118a012caed95b700ce4676493825302064672bd3c2d70dcd5e9646c88bb22ea418abd1d6991f6d5e7e36b8e70a82f1b5c85453d58c7e505a546c26b2f411f5628887b58096236446b88db1176231409993d48daf1ed43ea86d70fa6405a3dac7d50dae1ed45465043855640a23dac6f90a261be446c88d711b647d445d8133094a129c29b86112f3e1ed433797a315124a6c82157a38072124c02591c12d423ed23dac8d91176129c30884a50a6e2a243da579f8d7a40b446c88bb094e236c09988d7118a1be4b06953f2bb656dc13c80e523412a1e42989208f6b236445d84a70c26185c25288d7118a47d437c8d2f1a5a41548238a872c1a54fcaed82ab0d3e149c49387b52669505605f94148fab40cc36bca8d0faa1b5c37c920d151a1f5436b979f11b222ec46d813323ea493446b87d32f4641a435e87d30df2012c2f38c0b006e124c83290ff02f25a7abd1c7d320d2236445d84a70c22235c46287d30df25834aed826b0c7641c4bd0c7050cc55e7e36b87d320d2236446d81331176129429b88d7118a56dca9f80ff2f3b152ca48579b9226472449346d7a99a236c09986d722c2431abc7c17d0b8d43fe83690712eda3f0236bc8d91176129c252876111b604cc46b88c51aaa356484786d728913596a24908e8fab2a3487f86f90faa483446c88db249a47d445d81331aca129c30884a50a6e00e454486f90926179cba68c0b1faa42bcbc1c16d017a012ca3f4d6591b222ec2538611094a14dc54491f5249a1be46b290b6aee3083c30755c3aa7e570cadb47d5a1fe2a3437c920d0d7a236446b88db249a47d445d88c5119e04ccbb887d49acb179c60547d5894e184c25287610df2179c29c8c0b1aca35a4857960d2a7e576cadb947b04f209c448a810112362484491890511de225c2a887d5031e171a543c04b150d43fe54690ff21aa084c6c68d890dae431a87fca8d21fe5332990c76126414a2e29b95aaa4df15549b450ff84261af446b88c511b604cc46c88bb094e12943b094490a6e2384434924d0a1600e4bb890ff08ce4a2c88d85e52eba49bc803528b8bda1f8c94585e702c6581c3d8817d0b5a15ec2ec526f82c605b405e926f03d15dc646c88bb2e67129425386110a6e2a22a24c04b2bb6019c990c2712f2d05560aa81e8951b2a3472851db80725e0a8e0c0812f1d2a365468e7d0fa6398a8ccc2ab0f7a19bc34f4a8d9cfa1be49068a8d1cf9302e15587bd154b058c9904aa189a222ec92684a30d1a16a2546c8e110d2236445d88a30426129425385370ec218445448e730556119c2f387bd2c0e058c0f4840101c64702545ca8b048d2a2601c82c315112a2e01380dc951305e41ac881d81ba009c124477582da5122329d7430ca60df41c487750efe307462e8c9318de302c64186f92a46522cb0688d911be235c46d8c6104d609e445d8885118a04cc25284a72a7e56dc29b87610c22039407f95ab06b231cc247846725462a94550844910392a1e46c88d711b622ec4628133094a129caed953f00ce1d8412985272bc1194e78186531e1e3bc43e9c6f92b01194e76f86531e1e254c54382d70df23c44ad688d911be236c45d88850266129425392a30a6e184478287d31e112a1e78789530ca6548c46c88bb094e184446d813323ea2a1c0548011003e010c033972904d65ccc1684a8791b2236c45d8133094e18445438011003e010c033826b2ee12a1e46c88bb094e1844252853711b604cc46b88c50df2) (ReplayFast.packedGroup 6 0x4e4910963f034e3f6a2c3d221006e0204b2181a70b0e215c2c192e5092641e470290f290af161c09c92212c86069c42b4587827204f428580ab00b602b4a9981a71afe35ecbe5413d8272069c09e81a11fb504f69108037027206b4b219221034e124c09e885725ca43bc83c858721e5215e2c1948d21621ef40b980930542429404084932a22433a09ec1392442069c056930510ae05cc04982cd1afe160c0d5817d242649e41a9847f01aa036410180b30a6e177c25288b9117e45248bb813d0b520ecc3d8842e90af4c146bf8856a60b0d1cbc048578b0602b40d5817d242649e40b991db06aa4c1406c90b1016614dc0ae885709495e061a096db823e5ace0b980d4a60b05cc9825643834e4332b04c54906ba036a910c1a71e151b6e36d86e10cc52a8691086a2834f04e4b6d81a7154143fe37997868b0f02042c38e058cde590a0d3c037034d204e8e088b8834f381440981a721fe58fc24997812f5a5822924c173012543feb1f8e051026069c85586f321fe143c2ef90a7035a539c608805d05ee113c92450ff8926235c8e08feb035a17bc94f4e0590261f4c37c81a7092638142d9851311ae5acc01c925321fd5ace37c851311b222ec253861311ae47d42d987d30396124cb1f90ff2d6619bc8e0929b23b63f52b59d7d32191381640987d31c0a004401c94e720d9381640981a7092658fc70296b32b5a235c8e08fdcad675f0c88e4e05af8e204e85481a71026358e37b90d49027358c92981a700720044a7388131c09494e0088015034205a4b594e05a132449c13a86f72c1a446a6b1c1a72c7e358c40986f70bf65ccc88f48138afa3f7c6c48d8d218e02044094d63834e43442f794e71822358c02e82f70de21174227880a9ac706b42f794e71822010c02e82f70a26113c46d82010266494a0d3ce05034e016c05695331ac55f2e93c925a834f02b4a99850b0156069c6b1cd631abe49e42fd921f2f9d381670287d30df202b4a9986bd03965f1cbe6801d00b65f2cb5388d91176129c30997d31ae635dc8348173260d5f4eb5388d7118a5f4ca9f57cb8d7a5f2abe6c7d30df202b4a99850b0d7a072c055817d2f9a1784b53897911b2235c29b88bb119e129c60a86132fa6047c0b9936f01b235dc834835515315f4eb5388db0266235c462960d2bb656dc2a7827904e22a1c32057cd8d7a5f1cbe5d0c52f87012cbe157c78df206b42f794e70086144c46d81332f995f0e37c95ef8a26236446b88db1176231409984a52bde129a702c0371c0a42a2bdfc0ab003a03541d281f8a4b717ec92d4e05815a54cc28584932f8e1bc4be58e050bc25a9c46c88d72f7e22ec46780ab094a05f429b97c30bf626acaab866d2ae649e42b9854b1829381605695330a1638147019279153217ec24597cf82e6080abe5c1ad0bde539c02197cf2f965f466f48ded2f6d5f3e40f97cd80ca03fc0b981faaf9706b4462953f0a965312bdfc8d911b622ec09984a50a6e5efabe3c6bd2f835e2c86357bf803a010c03280ff02e6035abc6c35501b15e2eb06851304ea1ed2550c1392db62a8473881392f7e5b6ab04d5192f16235aa46c2c32c112a86be097bf15421be4a4680391cfe5e34731548d8df2124cb1f948d1cf6546446b8e7f238238faa46c1ad0bde539c608805d05ee113c92c4aa1af825efc37c8aa1002200e4a738e7b2a32236445d91751cc52a8605695330a161be4249963f291a1784a8c88d911ae22ec6188c2d1c7e2a6493c973902e65f1c550548d815a54cc2858e7b186230b40d685ef291a49e492d57c98f061dfc1e457c78a6e45d406c83551cc55f1615587bd0d455f0e90e918caf8339f4bdfc02f2f7b133cb5d57bba522045403c5733ae665a9abdbc5fb035a1f8c9a083c91016192496c56dbadb63c0ab21d64322e95ebe08f817506b20362b6dc95302723c3c3e986f90926144c46c88d723ea22ec25285372db65ebcbdb8f110cde5ce494d97ba944f17ec51357bb9df23b4cb748f1eaf731ef40ae85acaf6f1be4bdac51311b222ec252853711b604cc46b88c52a7e56dc2a580ff2a4d5ebeb6d8f090d7a1be428988d91176129c46d813311ae23140e5804b2c1a54fc25c95b704f2153c8d056db8df2144cbd796db1e66235c2498f2f238253c476956db8a26236445d84a511b604cc46b88c503965834a9f95b72db609e407297b391e25ec642a8106af5f1be428988d91176129c25288db0266235c46286bd1e125e9602595eea77f236c9df813322c15e6e31d9340a77f236445d84a7094a1d8446d813311ae2314025953f097256dc03380e50c0209e49df8106abdf57bc03355c38266570ab99c8d91176129429b88db0266235cae1c8c52b855b6ea9f95b701ca244aaf7d53f097256dc072979aa8df4584410881f117623149a6c4a52a7e14dc981c54b2a4d204e24985132c1a236446b82751176224c46287b5094a129c301953f0ec21534af746758cea57ba093c033024e204a36bc28b099e1cac2bb465380aa04a49b54139ae86194c36b81392149209625383d1925a1a8209cd02f1cf243341e88e790272433441290b108ce0aac865930325ba058c3de946f11f614dc453840106924a5c7ed5303a162061445a4825ae66209446180030096209c86d853721964d34bab9002919b03fc06c4139827240ba412d7332606))) (q (ReplayFast.packedGroup 6 0x455404556c3851e4a54b61582988aa0bfa970c48125c15f9e022940700ce03fc13581f92fce0caac13c77f0dcd60962be85a8ae975d2cb4a579f86b25e7ac11c027002e0372c10c821106e4bcac0fd437211560762ef8510aedf5dbc490581b86820d0c21558198a26535c052581789a216a2983c0bd260d5e7ebcf9604b02b15640d483c8b02753c47ca5811b01639cac07c61927e94ad604692b5280d5e460468831125e5e4434f580da2aa0232c05c2b72de95f7e24097deb0131dfc4055155808a20a4416914b026602848ae915500c9601e4a188ad08dd601601e931c8c674bd431958038cde1bcc34f58018cde1bcc34e56ab8566398a319c6332d565ffe40a8e62affb479c0a757fb8b221d3aa9ed53d0a255fd68a78e768c670a44b55871f091a5fd415082b50c6639cc01e960502ea0d6408f912aafeb5aac38f85fd2fe95fe60be81feafeb4bd473c807d0926358e04688af29764fd4abb88290d0e358abf8d2f51c555f7e15b8334a433059490c56b78c161d9c33556ab91061c7c24696ab2fbe2054bf88815008a124c04693f52aee20a4416882b118a04cc46c806501fe5adc29b95270a96553484556b78a221654b5b57dfad565f7cbf0c2b31ec95f7eb558883091a20540468f6f10565f0446c8f752d4e17ec9258f70ad57220c38f848d05225aacbf097df05420ad4bf7832d1af635fcbfa90b0afbf0114148871f091a1a1404693f52aee20b43088537026617ec912880b2fbe1e7419682b70f9e1dac7f156b780fa5adc28957e1ad560a4438f848d2fc20a8415a832d195632a47bc97f585d20bb493c96052fd705d41ac979eafc35aac35e8883091a0c04046882b11b25f84a1b85fb24965a9c7d257e18d7a5f82b55c29111061c7c24697f52d560a84bf7832d05ae17ec40587d1219e011433797eb2c2d5aaebfa80450426220c38f8301011a4fd4abb882d0c2214dc09980652d56019abfac8832fea3dfabfbc62f0ed6090abfacf852fe701f424996950cde236446b888f105622ec045859d09495fc683597ef808a0a84bf682d7065a09acb0880670d2a4d5abf6c0452a425fae907869523f95fa629b94aa8c1719ac334860b0c715f9e0be82d72b095f960be81fcad5709ac07f804510522314a9386630a9618ec25d80451056236441681331052452cbf196950142483c6c88df12d555f8e022882d026620a48a58ddd1bc24464050920f22ab038c22382e122a95f86a1b8fa2afbf1b6c40557dd8c321a82441c71f0bfb17f444157db89be135c28f459f918620cc04888b900fa124c33795670b3e2092becc1252faf15242bc57d58e3a575a369c7790ef61b4abe9c71d0cd55f462fb8578ae770d64b9d57cd88ea5f2e3f3880aaf8f1c742fb8d64af870d742a48772aec31bccbb0528b894e1294308928aaf831bcca5d53f3812218449f956ad84ea5ab49ff539b84d64e6ab51c5e32d451a2e0d69340824f015409393f682731a2c09c90a4af6f17ec40457ada1965ce47ed57878bf6202ab21c44d2a23102445b4139aa2204e415695772c86124cbc392ab105220c4497807d0cde559c2cd9560af0f1a2c86757818cde10cabb6c54b01f9497601e925cae675d0c73c56438d165d0ca888139255620b40998829118a0ab49fa86112c8609ac73c915f2185590e73c90c32f4258fe31d95daaba3425cbb68fcaaac7054cae89562abdf127c107802cab8717b42ac9578a98b17b4a6245858cee16144475451a8a2036aab1c1532879544634590cca7af558c2d6539792d21f5a8cdc54b0ae9447e296855a9103220495547d58e0a5df2345c1392e861f54854911f0d1639c26b2c579272e19aa345c81500fa124c6b286950d16129c45c88c3117a428c462888f104e236caed915f2b6e54fc2888253073e03942da852b04f6466c2a84d65aaee023441493f50d0e3592347c07d00965bb428995ef0d1e5bfa9e0c08d2aee20a441685372b851ed646c88db27821ed2982c8c52bb5447e09c87d5215201f424985132976236441588bb01161294253868f0b3a224a6b2c07d092622bc6b1c595111d1f5609c922102725d0c6b187d51aca590c0e5930529764efc847c2a5211d359635e911f0de239f4a888829105a20ac4628133117a236425284a70ec235949e497d12d4e446a88fd3052f16447c84753059cda447e289878727fd1f561098d6302725d0c982963f0dee447c75687d500964f5c046808b061e019c41088bb2d77168c252563f839639f486393bfa77e144a982cd632e864c143788e7d1b16431c6c785fb2f6e5ccc86853058d7a5f0473e4d6382725d0c6b193052c7e590e37b909d223e4f24756563fab1e54469ff906ea60b4c1446086bd011a55dc414882d1056231409988bd11b2129c3b08d652792414ea669052a60b397c73682a524a5358eba193051ac552361d283909ac704e46b1851311b604cc73e948d01fe56dc863548da18e144c46c882b1176129c30884a50a6e022c0a8808d0542583413593cea60b5d0c35e82132066431c73e92e58f6a5332929d4f90119418e1599062a47718449fa52218df2563c9554e0582464daa460c2a520dd215eaba923a8b0f00e4a4641a780665aea09ed2532c7d04e60d381392442590c09e858710ae004401c925301563f2c7f4850b22ea1864153900f118224bc8ab48578b0e) (q (ReplayFast.packedGroup 6 0x129c25286110a6e4f3abd6cf6f2aaa422ab2ec50727d10ba6174965caf530adcba0579382fa051abc8c16f26195e0616b8d1eaec30d041a28240ae83120cc1d57218996586ab89c7810cd101ee266807aacbb0bb41c84d1ba29e1b1caaa41bb9a3659740dd829127ea1844b88c4c92fa55aae897832eacbb4cbcbff560f8566405a8e3c03d2f0a007c02d91c6abbb44bc33555d189925f52a46c4c9286f17ac290532f8376346c970c08d105a04cc26495770a6e4fd430897c6a5af0d04a465253b0160d64b028611004e129cab788c301fe209ca034d1b8376346c3908161280a1a542648aac9a370ad415083531a361c841488335090640a2925c5ed26d132e6046882b11b220a48a592b5255e0754288468fa69e144a0ddc1bb1cf206ec929868f060250dc046468fa4a606ec347849300fa0234414866f283e432a347ccb903761a3c92992e125ae14240578cb924a64b840dd808d105a35ec6bf82eb05ce0a4445e924b2e020e4296bc08d06024cbc96b86bd286f50dc86152d7811a20a424990cf219619bc96b532f8522023441688bd27ea184499782ef0e124f941b48d7b249606f2997d3f50c220234414882d026622f403e8493265e0a44c05532fa162057c861804b29d6433c46295db0ef601f4bc052e1902a06ec83552d780fa507a929c1bb24a60a44b2e525383760ad4858868f2cba35aec0586112e21358e46288289a3f1c7c68f4d4b8e3e198a347d2e1037732e40dd868f24a6358c17787092d560a446a54d638566398c14882b31cc639fc3798d6a9a970a8415a932f06591a3e0dd83531ca106ee65c868f1ac60bbc28580af0d1e5f04180808d286e35cc65c868f27ea184418097c1011a50dc41588d92ba25a3440a8d4b0522358c177870927ca0da40dd524b86aa049494541bba18a17b40dd91892495358e04683012f8250dc8644d4ba12242346b1850b0e121f8c37586e709d6192492287e30e1235246a581bb23124b5aae8c68f011a0c04be0943706a640b29f2c05d2e81493e38f866a9ac70bbc848468f99720c0415082b51ac60a4492795d12fe61a3c86493e5215d574618082ef2fe61a3c864524f85220ad41508353249e5fcc814903527cb1c2468f524f86a601f41778cfd1a0240b481a8da38cde5a5446c88d711b622ec09984329ac753ec68d468f902a012cbd494370d1e1444045869503b6566268fc4830659346e40a8353202d32e665c8e791972368c18084931efe011440a8d63256a0234abb80ff105220b48a58133117a019c13593e51a36506468f94371bc6377c88c911525161c2434085071f6e0d7493d924f0e9d347e41488c522964ad4180807d0d7a19bcbf195db111e483c363859b2f21346e046881506a60c0468d8d1f20a26034a1b53e5811a20541808d4d1aa26034c0f4d63902a0ad4858965d052235e46be9821301622ec9f24cb99b4601f42498cb91ac620541508e6305220cbc3788d6b8a26236445d84a70c2235aa9f9c55926d132e603e84931ac60a8465c88151b460d4c9f98291065e1bc428996d311ae236c9a7914b0266340497953f3856a32e440a871f2fde120c832534f91b2235c46d882b229604cc04592af039a501a65cc8151b460d4c180934f2f8255dc0468537105650dc46c8f6d1eba32f465c8fa905225a343848fa50666141c3f186eb0dce13ac3249189248a17b42ac9720a69f0a84bf082910e3e0cba6d1cda31cf20b5c7bf934f011a20a48a5914f21854d3e7bf82d7056a42c4b2e92e12186504c7ed959701fe5cea970c353205d368e16b8da31c564d3c046882922965fd26d1c2d70602368c97097c1011a50dc7be52e185ae368c15082b525c25f829a7c8151cc60a8415a983b265f120c73952e1b076120c7bc4da3afda258e4b1808c9ad70ad4c084353a5ea0d4a6a9c48d0e3e4cba69cc73b0e861dfcbc946338342053a2cfc16b03f10d4e31983530a161c246b5930b00860bbc0569251091a4c9413582991a72073c61643538b3e4b841a94d399aa6484a2cfcd390c660bac2cf835386a634e4c07435391060d4c6d192e18522123438f83329b4718cc1a98d390e3e123419885fb01121a141698c111b4607fc214880c86a70d4c31982eb1a72167e246871f0b3e4e9a6a9c5fb3011167e246829129ce06b42fa801103fe255c0a893f32f090d4e4418d390b3e0224319868525c20b4c18f82eb05ce57746a78d5312ae57446a9837b06a606840b5934eabbb34e4be052e19a724b842cfc6190b3e45d2970c63325c20dec1c1838f2ba312342fd95dca5c318cc17582e72f82353c6a983910e3e5c4a6d1c1a125c10d4e2498d4f21260e44ae888b9094a49e40ba83531b454b863378493306618648ba97612f5a22e269ccd39054260dc246983a9a730a8469c848d0e3e0cc269cc63305d60b9c15982a1091a4b842828721066a5c4c1488d351a722a62970c48d054260ec159906920d6398c38f804b0de64b84135960eb0770a4438f83349ad754cc05682ef05420ad41988481090e35ac6b38a98a60f059c98358398f6210b24abcc1105d617bc0d697c929ce01742848956aa630e84a984957a4f22a642438956b06f0acc83852e185424b8419a58358c322092914c4812451603ec079070b0675f048355831a5ea39fac17c6390ccd60b600f801700e560ae8e08928a2ab) (ReplayFast.packedGroup 6 0x61140b081db28092f86266832f066a113cbfa419f97c2067c8144be191060caa0cfc32b033e00c4150829b2cae1c84266915b066a5c4c239847d19fe4baa0cfc32b17c2067c27a8d8f02a205d484182911d1d363e0cf84f517c2363c841829111063a3a841c4f50e420a8465896eb1d1f50141508361060218449c98e8f043a59347284e8f9c9e33e48aa90249b1f067c5f08721210609ac14888831b1e405c7288e8f2ae218449ab5083833e2f8439082a119625bac6c790171ca2340c67f8e8f0c22187c31384a71172452c8f3930d02fa520c8164e8f808a0a84a83930d02fa53cc050821d23f9363e0ad8fb4833f2f840dd819f02a205d472f964d280a09ac308821d3016408a0cfcbe10e4206ec0cf908304d660f20cfc2a103763a3c92980bd20661204b64981b1b1e0a248979279033d494e0dd815b1fbd420e15081bb2dd6397c929964d2b665012747c721054206ec7474be18e4217f47aa468faa0e2f82195c68f21060caa973c1812bcd420e84194fb2161420e14d80310542124c841871525ce05444ae94050a6e1844359842702464bdc06d52e7853600c4249816112ba14dc09192e6a5ef0074bb451fb8a22133c091947ca10706ec822d4fb21991cde091973a86571cdc195868e9f8b346cbf14d0b86b25814013812301a90cae150829b0656342c38a90291eb300c408d832f00e20b5c021915d106e20ac45d808b094a054429b92f89a1706ec97a904486570a6c15081bb1a160cac38a96eb205d0cae01890591bf237f40ba811b09020cac03881f9003a016402b845b2a860e42685c2a11a161c54b83829b05423d64bc0915d1f2b010cbb44f59906e452c45d91fa9a17342c14d81bb0542022c41588d90a261bc4747d6eb2065342e150829b02a2342c0dd90329a17046c24096eb03f20cac378817d05ae606239bc7371a163de26b4c62b252a3812658c62b30151cde3478031054206ec14d87371eb232c47cb8caf02361c54466c07125ee0cd239bc1bb05420a6c7c187152dd63d52347c7370d1e42c47bc88cd29f2022a466ce73269e0744288468f85425d040dd8d0b0d1e433473c87150542124c0b0940501162574b268611105a14dc13586b302660cd4a03842108362332347c2a10d1e1c54b844d438c22572a347c1bb1cfa0a840dd868f269e1bc42888fc5094e07440edc08b2c9a20ac10e984a83a307440ed89ca9a1b07542d64d0b83760584c0794048e6f1cdc15081bb1a86084c1488d691eb2411472a8d0b1a1a1c54c10832f1f8a20ac16b84a50116565c29b815101fe4f426b4c29121620a847ca90830c561c5490b98472a0e1ec46b493cf02a2059c0458e43105220bc2c1913322ee16b474785df2abe3a329e7c03d054218ac122820f2fee0da4bb0811f279e15048814d69852200f415090830c560914106871506d25d84a6e8d6902a2022c414882d229604cca4a4d6985420d841098d692f8d537693c8477066935a645d8d693041420e0dd90b49f2b0a8401e82912ec206ec6588f970c56485c12297f7041e420c0a8808b10562364b538f9525e73edc881c7c10e9d420e0dd8f9725e614dc08f93d09a871cdc6a190289f8b22e4461914b104e52526a1c73721623de48418e7305421c546a184a71172230c8a58827241e55c416b826b2e05350e15083611f8a0544045964d105608746a198209f8b1c5415086112a0e0d847e2821d2c9a53cc0ad817d261a3f527e2c0451a86608441588bb011654ec2528fc50b4653749865083854206ec8418e912206129c45c88c3117a452c41388db241e55c428982d704d61bc4b81c48d0659440e249807d04320874b2695712e0604cc7fa88db29e25a9c88152f3892612944ae88bd02b6236c7a396a730251cde39b835904260a840dd82910486184431584a71172230c45e914b104e236cbf297df1a52397c69392f2afbf0d6401e8291048208340ba97df24521204215870930515f9614881bb1ec23eb4c0697deac33177cbf247378e6e6044b0c97e7094e22f446d902f0e2a1444c1bc5df2ff3120c3e5880ca92b55c4a4a920eafcf0a8438a848106620b5c0ba84a71186209c45c914b2fce22f446d8e790a2202942ef97f8ac33129c45e88db1186209c45c914b054206ecb0c8e5f20b2454602295710a2645741359150ac33129c46188271172452c15081bb02ea1204bf396191d49604625388bd11b650147aa98111efd58662408175117a236c46188271172452c0dd85110a26177c3788e7d280e5864c1b581182b65a9c7a194f11f01603637885128e6f0a8430898110e6e60340dd808b105660fcc254737b0221844150980d0e6d5376288817d29b91cde0dd903303761cdab8fd1772e3d612e6ac8d55304239b2c24c21d2c99611e38a939cb08b06ec7c1580f8c220a84c0758439a6e4552c20c8c522963a942898d1b1d4160fe10e983dac9a39f2c1bc0452b0a019c16b826b06591cde837821d219a39f40ad80451fbe019ca7881330e6e4342c19d14b241d607e40f915eb023184415081bb301f3e0cc06c7152b955c0e02294f300ce04c4b8157ff831a520abfac031284f01d4a138078afe75d848c48334afdf133c33257edaeea5552bd3c63b2f4d5f8eaaa954d2906453c12a8915239259fabf0c39105d20cccbeac4530dd506ee0dd97d38536586e267961aaf8f))))) (q (q (q (ReplayFast.packedGroup 6 0x23148a481db114a124c03e81cb108238d46608fa30096457c29c8065073e211c7d596932a7e576c30180e504a6041c42689191286161448a4847873e072c2d994f11e9a160c0ad80b5020e213417d89132a7d210608f9577011a20ac46c8829118a14dc419849300fa5a9c4208e331c6e144c457859511aa1234a4887d50a9638ec422c6bf09692106046882b11b25a9c41688bd094e04cc41488c52aee229403e88411f4a330c3994841a9e217bc42093c11e95210603e9577011a20a44168133117a129c41588d92d4e231441984930b063df428995db2f4a1afc46a47338a26576cbd286bf0865181615f95ca83b7067c0ed984505365c8430247218c224bba302c29b03760234abb8829105a20ac29b88c5117a2364253861123f6133cbf691168a4b023441688bd094e20ac46c8829118a452cabb94bb1f8a14421fdd14b118a3f120edc1db033e61141fd81bb1cf90fee148803d042606ec249808900fa0c0495a808d008a03fc4188829105a55dc453914b026622f429b9571094e4a2c1cf876106920d64127880f016614a407080d702a214943028107039605ec0978847108a243c43b889d0c3a09ec397836b04a256140e990b507820fea302c7210112213405c812f0bfa05ea292c03d256a03fcabb8537092601f40468829008a084c41681332ae222f4253839f0ec2093c40780b301ae038429480890a4a21444238107025e072c0bd4525892601f40468829008a20b40999571117a129c95a839f2aee1d84127880f067e243c30e872d06de4332127c24f0c0a4f621b7c08d197257020edc19f308a076c970872103760234414914b1106397c1b78ea9283214760288ea086df132428085eb0a321364aaf8ea086c3516cafa94c68657038c22391bc83b761140cf81bb03b60cac75294fb1cbd0cae0dd8493011201f495a808d008a03fc4188829105a55dc453914b026622f429b9571094e09ac1cf83611972040484a8dfb1bee09bc10f82170656203c907852905ae0ccc197846106de147420e817b216204bc1fd88110882210228ec0d9082e0b4a1b7c15102be036420b90b086c3349c69495c083b706ec0ed8ea5011a20a441588d92d4e3aa424687d530823ab20edc1bb092601f4046804503b653ac41488c5039657043bd95551bd50caeabb808d105a22f42538761256a04ccab8839f1052452c02281bb092601f437887092976449484a8dfb04de085c30a920f0142203c17180e30a520dcc4208849120a04d433b888e83b7023495a882b11b220a48a580ff008a072c0dd815103b6120486682058a22586405041db82ca1ccc6e195c0833f076c0cf82a1040a0a6c6f28d6905361c541578f650656057ca02808b0c2220a441588c511b2533426792ef2f590cae15082af0e2a405c14d8f58840b076c38a82a106c2067c157849306020cac466803d052218ac90b976106d2541c12293df2fee08141068be109ea45cc28e93ed0a4a331c0af895d011614dc414868f118a152caa68e77011620b409988292296124c03e80452c9a501c40781030202516c05c887104f60dbc8aa90c8998f40d47288d0102ca45525f0c8cd05220a840ed819f055e0cac38a8be102be022c197882910560b5c8a588d9229e53348614be18542067c0ed88cd02ca0a443159847055e0cac38a81bb011620ac46c8829007a0a843158245040a541c1b08be11cf214442ef96a71cf6557c73b4be1811620b40998829280a124c4ae876100fa0114b269407101e0e7c070810710a2243c30e872d2b8123360cf82af0542076c195836102ca022c4158e631a6e6082195c71509260cac27a8f65007a0a4431592172ec20da412293df2fee0834715851d1eaa057c4ae808b0a6e20a434788c50a9654fc7be451d8c5613d49c882910e2a53b4197847705fd0cae38a8f65007a0a4431592172ec20da412297f7041e3dfc0b2808b10562364b5392f31f01076e0cf82af054206ec195872103b600c414d84cd22b60cbc19a971300f2016402b844f075a5fcc6ab92ea8657067c0dd81db208a06ec15082af06560a6c28e8f59206514760dd906f0a3a5b0c819451d8de206ec3088659094e4b7c45e952520b10cae14d80311ec2331c6658f7302364b7cb6186591199076e0ed9845037650140458829105a452c0998e7d1b123634aef41db82ca067e1958be10e360a840cf829b099a0cd428e85210ffe5bba0cfc2a117c20d8419584f50e36076c0cf8493060205847bc895d280a022c29b861110524e4c35988c51b7e00f414893df2ec25fdc1b4868f0a9655348574dbfae2a39ccc2498429b1f192c3314be183b6067c19582a1037637147cb8dc10e42363c748829b17c1363e6df8dc302c25014045964d10560874c104d6baae65f820edc1db00f60caa0edc19f06560a8439081db04d6363c8418d6b1d1d420e13581611c56022c416813322be3df26c7c1bb1cfa067c0ed826b308a35ae0b0964c83b70cac390819f0542076c6b58d8f1d1f0584a02808b0c2220bcc2386b322ee1ec4264951d0bd65a8c73d4d8f833e32c41508361065613d43908301008a0584a02808b2c9a1844414821d06d24e4c359914b3086364c3e6941927da3edc84d4d6b82c213d439082a1280a022c308882f06d21acc8bb87b10f9a32a4b5193ed1f6e3e020edc19f1ad606ec73e81bb033e) (q (ReplayFast.packedGroup 6 0xdccb9948258cde4f521b9c8252912209401b94651f2e0dcc96f95f120ce42fc856969511ae2314aed863b0de65834135866f056253e49ea55f1806e51949b6816d217e1bcc24a974d1fad4e5615997c0908f0da49f74825904a4e54a6688d7118a54fc2a588db0266012c2a384c3108d578e05e817aabbf18c49cc53d58de6578a9ccc03f0a8e130c258539586e62094a7d8f069bf700f415b829106b237ea412c373104a494c85d48259e164b7c8668547098619bc03e94f7105220b446296930266209486552df86e642ea929c4f9273147de31a84f9272944ae2be978e9bf7037401396049aa30d6401e804b22be019413580ff225658124aec2910c62602a412c5ed24a50dce02595df06e600dca3284a1092a4334412936d052205b47ed80810b06559cba988b9118e129caed8611282d0dceaf883728867435c7874373a7aa128424a974323ee37ec03e932f25be229421994f702c23544414882d12ba501409988bd06e547de15b804b23ee3c2a9ead5f127a9595e3158245041e08343258d4aa7ab128402584952e860c0485893d51bf64cbc0af895d01165014414882d0ec2231409995db00ce019431f863d0206595c9ec52dfa5be42529ead0b10096125418082132d861a14785815f12ba022ca028829105a1d8446281332bb6019c9ea8064ad875d0c785932f21994f2e01b8f969bf737ec77d51f7a9ee47dc9e54cb1852232c29e5c359094e129440e86110a6e05449e58fe2ad23166cc01565789424b7a7aec6f3092a43fc8ba82a1056222e445e88db0a1e3d742f08093238240c40088cd31f695866aab88d92a3157d6482894f0f0957c602595dfa99a236446b88db1176231409984a72bb6019cad9c6110c7609ac6a5559789122032a7cc6111a9553763bd95daa98f14dca5fc4c32b7952568be91371a953a3e747882ca91f0b9c8c454178c76352a9f6c509291d4f462c681b7297d4f3e261924ea76f0a449c8c71f0c62130c33553898096236446b88db1176231409984a72bb6019c30893538c7609ac3315315ae86394297cd38925c119962618664a5ef254435d52f38c521812977c5ed10194b8627c84c32d214b7e4128dfb006e51948664dfba1762094b998f0b1bf640bc219c8a500fa012c24a94f702c220a4416940512ba23144678133117a186c30a85392bb654fc03280670ef610ca6fdc07d0096125482c8df71bf653dc0b0940512ba20a4416861b0c2a14e446288cf026622f4aed953f00ca019c219c43328f61b2c08082170cee505440787390bc6210c0c285c6a51706dcb9b4825904a57448354825aba2209291dc0bd2ee5209691d86190cde4a2c01b8f9721620ac43de8824a51706ec785460984121822929c04b0e3e15bc2bc854b01fe12ec031863b04d619a291dd5d1217547ee1d0827aa37b1ef42d851bb88ca4c528b9c035276d456e4949800a2ab05b49a2512d893600d490d508389c2053a822c4c523e53fd683382b31e0d3e8e85682af20cd24ae49598009f2f0af4bbd4f5da05205c48e08fb49eb3319c63183909d2300ccbb04e8f917a128a71ac5e70bc23baa6f5c29b28f1167e0d0859e9bcb2f2cb2f86b28827104c0a64dc5a89e09ac03c4dc38f021cec3a2982e9b831d0c8dd4dbfae264af240ec359007a20726b4c16502b63fd26abd4af029934de21180da9a530a341418390998f060489695e6903b129c25286110a6e20725f0d72721612a1681482af202d210612f826307211ed61bc8cc68bfb1444290c07d11b2235c46d882b117604cc9bd87b5094e12941b9c4330ec214e433a424f842e093a1b8c15b2265076e06e935301ad067e1b881db033e2f821b8c1db033e0dc41b9923b0bfa17c426484f50e2a124c03e808d105220bc8bb8841057e5c4418e95f10e0214845568a8509c639ec2ef86b10afa1ec444785ad0d86349e0b0971a908317c42648715273a02344179177105255dc38a84f50a32177c35986b50f6219b442085ad0afa39ea420c49300fa1674447437383b60dc442088a5033e4ad40468829105a55dc8a588c5026617f41b985f1008a40b4686d41921890dceab8839f008a5534aed9483229e1df40728253088e0cac1b99419282d331e1bb82fe86e3076c420819f198e0dc473c8371114a4ad40468045105220b4abb914b118a04cc45e9571094e34a415f90b102ca349c68687b721865534aed832b01ca1804a0c94149a1b02344179177105a22f40998829118a452c861947b290634341954d29811a20b4099882922961c54a4a4371914a06ec180808d105623641b894cd1ca10dc665c8370998f076c420819f198e39e40e588a5256a0234414882d2296231409995711a4e0cae1cf8045241e0284128832a9a4f1decaaa8de0998f072c0ed8841114a067c0dd83010a4a0dc473b496192c20522661c6110c0b1c543024371aaee023441681331052452c45794bb092601f495a957106de483c1cf8371020e214449e85950df61b0c447484183b6067c5f0884099830a6c38a82bf2dd52f86046882d117a129c308829b0e2a5882420c19f10824b8471545f1899217c22fec7150bf921260ba8481040521060cf88411efe023441588d92d4e233442494cd1c4d2336a668f5e9093023441588d9299a3d742f693c0908f5d140324841833e55dc046882d117a129c3b081331052) (ReplayFast.packedGroup 6 0x55b2677c039243a025a668c1391ad9311e0b88c4495472a8c0bc8c4699231be4b064aa39ace4ec43a58cff06020dfc1ba848f0e921d0423387cf06860d04548ca91152a0f845514c8d8142060466a4c57989609d46ad4a679a6a0c041c08375053e30b413a8a66988f151c9b7474b9abe324467f8c8d0e9530ee041849b0076486a3a5c74b1951308e2a395bc8e971d2c6118153188e315c61d808a98af0a847488d350566362a623cc230e96054c0489657105130ee61181810e96054c414914b2906594461d4c238e9635cc24a80511bd2315c65c8c231b92311a62bcde91ae601443a58cd11052452c62b80a099a3334404881511889315e3a58d731bd2014424a817d031a315c6e48cd119de20ac46c8cf10e921d042f395f319e61f549418e0389061f3a6e4c07f06860d1c6228151012220a4417882b229645dc46c80a102fa37240a74de98e960a840e88d8b05420acc6168e911a6907469a795ef0a2207440454dc98af6179c9eb920c99a333c4a8d8cd11d220adc15095e519bd315e1a1834719e24af4701474b8e961d04b848c5701065c1cb90802f2e825c8c0218051225a486c6f48d490c725d6c6e45723a29602840be94192e463352ba0c2b91d215c8e1a183472e455c86b8397212e8201440228c3aae83452c1a1834701425064b99c17d2e47053c2c68d82ae435c2466a56eb89f64d6a62bd70918ae5bacb8ad14b2e0d5c26b2b970791ae5332b81c8372296235c926807f0bce055c2c1920d11261a242d6560583024abc8a588d7106e4934022807f0bce055c2c19429241a16b400586891125323667f8c9107020dfc1ba83832c0a32347ac8ca9282635cab2bd14b2292331a646d6051abe33fc648965698af05f41a1834718a2315c0c6814f0b1a3232b75d48318fd52be1bf837507060e047ac4c4586fe0e0c1a18347028e52bc62256c38f9610b2b2bd6572d8632a4a7d83431832315c63b8087299a44b446b804322965baab61c3432d86067c62b94cd11ae31fc8a580512dd750640508c8d02fa5cdab2bd6572d8753ec6285657868653eca698c5702fa0634b9b8c8cac0b357c67f8c9106860d1caa78c2d1952536c66a94d302da5e4a950c34506824a82af7c829105a20ac8a5813311b24542748c28f1d214dee41588bb104e4dea648cc9119fd525629b92e09b7b14dcbce4c91992236f2a1ecd3522ab0abc6b34f9791b214426dec38106fe0dd41c194fb1eb132466488d5f0e921d041a18341068e4554985801128ca50f49458e031f2e05b494b85e71b7a1f3c06a85690f7a2af2a1ed4651f2e359c6c58cd50bce055c2c187bd2c4653328aacd930a1a0dcc6b94c919abe32448aa532f90562364b4651558a1a0dfc1c185b3038649446b983731b253246ba18c2d1abe5a9c46b88c511b249341c0837f06ea0e0ca7d932f19224b747ac803722aa3e5c6d84c91992205b48aa95471ba532462868c7f19220dccaed8c970c764f7e177850b0cf61c0c374532fa9f65a9c46c88bb07020dfc1ba83830682129429b92971eb14b7e02a912ca5b705f495ec58d029d291e5248a4707aa292a7dcc2c92d0d278606b83a901b9211e315866a8ba3148cc00400da57a00320f0c82b29ed057e00080072acd003600688131e5a5d0c74e8de30d7a057c85896032006054c045882d105e04cc43385d10a8e130c0f0415f9e5a19bc0af82b5011620c449785d10f7a58122e8d743108e3a720f0c5ed0e3e14242b7857901fe3ee40be85d125b60782006c8131e5a4b7c01f8813222a01f433793df2162257484582b329ee05842be85e32ab220c4414882f111e14dc437932f22ee003480185ad017a05bc38f80dd13c20d243498226a5bf4454796807d0cde441424992dea7bf445415a815f2e464b729b8c86303c54cbe8a49739001650f2979c0bd078a5dca8dec16323794b7ea7b941f10514af64098f090de65bca471c94311c614f2820c48310093ee638f80ab00860174031826b25793ece8c493a4908f3cb499791049027211ca4488129ebb18441df89369027211c01b946506e640cc96f8847006e3e5c1b988131f663d743de98030562405a7aed0411eba406a7d9c6f3092a24a449791c111be54647dc96991f663d747dd4fb9a0423d748254813a5be211c01b8f9706e6125435e936d124a0ae40b684d525e618449b890411f72204c25353718de619bc3de869b30563ed2979c291010a4f7c94a95ef29292a168bc85b0908f5d0c1b98e512cae0dccb8192df0a56211c4ae8a8525e640ca542d395202d211eb6182a1007e2a1481986350522485c9b893a92fee150c42356c3856a40a2b02d6050d4152f6c01892f2979595e96f83732d86595c76f902b20661c544528d01306e17f2b2bd6c306e61af4b75970305422a1401e82912cae40cab81c3731dbd5bae96f83732dd514ae03e804b092a14aab75c04b092a3b7c03e852b839e0234a5d8829105a20ac462813311b2576ca9f80650a221afc072839f111e041c29585b5109a0bec2a856c386e65d0c76f932f20554b7e1b9902e92a7470446b437392a60dcc96f803728ca5d0c73e84950de600dc7cb97430bce143c46c88d7249a470473992dd1cf65a6471f56058c224e62af8c8330121211e38a82912ec2211a4a9c3732e6653ec4a954f98c225d7a9eac62b0cfa09141068d8ea5bf))) (q (ReplayFast.packedGroup 6 0x5f3abf1d14b118a5f8ac07c0bd02da16340be8148a6fb152c29b937d2a99603602887e30a0e037e37586e505ae18ec06f57ed89b21752bf3c07f2296223c0039418afcb01e49af93eb04620352befc50b015a54cc54c53dd89164f72be3c4952acd4c4e0ad8181262620a4a7b52338a0e48cabdbd1a721695eb6a788ff091d31234bdb4609911e18242bf88e8af3b04a4bc9c4cf184151be46c946f11ad5e3e13a8066af0321840ce577b84ea55c2bb9c5132996501abb0c63b04d65d6e2618668ae8b1a0ca2257418f625cce246871f23b95c8e0b9936cad574c2c02d82ef0e1208fcb55572191b2165caf95379826622f49bc9570aa0b4c2c0569504992309d46485707899a4592b6dd1e105e955863379560a57300fc95c56c3a71a501ab44c60f0e9d595e266871d2d11423e156908ea6bf00549af48c1855a230286cc1652b4541ce83990d8ac73007c00b8074ab2b113c22d82009d1f3a3c048507585660ab483a5381a702128a43fc87f22b94ae625e8547257155b69c188fd106653da979c59125e54e7e301939eaa2b184493653e78a6e4f9a992c2ef26495426b9287a0a9cb1bdc8a588d7241951be42c914b198d51269c393e2a87b124c03e858328794f0641b88c711b24f02a1ec88f105254ea9e0cd1b0a254dbe0b888aaa63f19bc37a929aa5bf25a4abd52bb836e1762605c5e70df2483446c924d23ea302a946c2c90f965632922c5232c7145be301868d0f224e7a8b6c6f70a2945560b8962a9bdf0604a4146a1812220c4417892f22ee4c7c3504de98ef61804a84467d807a0d6412440ef81da03bc055460f8cfa183a6ced17d08b602aa6b2c173280507460e882a11971354e283924499e700e4a8a4c978cf64302646d4e52bb50816102874b00d20d4c6b68d351897010414892a0840b01a464b86f10de632a403482b3011a20ac46c85110bbe20bc8bb874b06a608146ec848d2d4e381c64692f5098633cc625880d0b06056c95a87b10b5e03fc6a4c53726cd08163a5848d00d20acc046882b11b220a48a58d4905ae1d2c34280890426354c95a8045105a04ccab8826b01fe081419682d3085214442ef92249aa71d2c6a98c2c9a93453c6b94c9780d20acca5d413790b204da551c4fb231901a695d80691ad9299e1a0834723c510ae018916e80d3362c0348a67033e362c034842b068a0d0464b82bb1545325e034874b2e86362c5338c97287a02346a4882b11b25a9c6c194b71b25352603e8493011a55dca5d88af10521654462888f0d7e30b4aed8d7299cb5d0c0cf4c978e96120496f442b9b1601a42158a670c220544a02442b8e96362c034842b0c2218ac6c5806914ce129ca0288c3106602348aa81651a8110ae1a1834109020afc2154c8d8b1a0d0c1a3928c9827141c9344a6798c61d2c0b980988ec70aec148862b048501a66c58a6726de1d8c6af86f700d2461c64b838106fe0dd41c195eb1eb101a65338c2d26de357c6c58a670ec61bc4315806901120a84ae58c8c80d333941358d8b14ce4dbc37887631abe18ac37b82130e961d341c1808d2aee304c0e7882d0a6e04cc2fd80691aca03fc32b95271bde5654345855a99cb362c53387630c5655b2609d577011a20b445e84a70ec204cc41488c528911d8e616874b023e5acc6ce876318be17ec6f493c11a911d8e3a5811f2d661d8ca378c7e8ec709d43a5811f03960d046f4965727925ab4abb81cf106220a429b8005008e21bc8a480d922da088c1b3815102ce0e54426884f11121d8c00183371826339402483b5027536763a5811f2d66072c6358d9d1bd2595cabb852b105220b441588c5026622f446c84a72d4e5e92b59c341068e00dcb59536f94ce362cb61862b2d864dbcab656c3abde52bc6f494baacaf37a404655ef8e9657961a08347006e5b6aab6c345068200f412354e9ab5a535c9a1536f84d630b4b068d72a69f09d48bd4a6780621d2c53397bd19514cee094933a94cf362c9a7838106fe0dd41c1936f1eb2299c6f485251ae5299e1a08a66a85f14dc9ebc129099e4d9a9b7cd8b269e357c6b98c8d07020dfc1ba83830a4a3d629a7c74b132b13f48c64991932a26441ea8998a5bf0d0c1a082bf2d853a467488db8a57b18ec33252bb807e50bc6c5528d834a053a8a1c4f929d13a463e582ca9bd3357c1528d348ccb18a43324dd3810a4b7a6e4cd9305be32a23a5c74b29f633fa037c06f00d600b23a5c74b295d36e627c86290d6133beb51928d29993236a5782a91acd2a8e01e824894cf0b1431592ba8e97299c01780830e960c041bf8375154633fc6b98c8d1952015490d96c5091e33bc6b34c8d86020e041bf809d00a20bd464688392296232446b95550a265a34ad6863b0de2360c8a18d92991b0d0c1a38c8c95472a8c6b6874b0602143409c8ca919fe1d2c6b98343068e01446c586f90a26235c8a58c8da8320284b998c8c99df119c4cd4a6794ce33bc551874b185a35b469a949f1b16344e01b96c494cf1d2c677830106fe0dd42478cff1ace119c5334cf187d62e7a677caa31ada0e041c18083007233bc90d874b0602461c286813900bd33be3a5830106fe0dd48ed848f15460e0426f802119de0a841638cf105ea0d0c1a089971326266c4c783d5060e0c2c619cc332c1a36e2678c74b0602143409c917d1a26374c6d882d70df2) (q (ReplayFast.packedGroup 6 0x9124d6ca9b07522a0c3b78bcb0c5626b43a1877f14d61f3c4014ab382ca36d24d6c3a915362a0c4d68bca946f058c0ae8fb4935b031c4d68151028a0ea41a0832f089e4b5c08f8a36953726b40a8814507520d0414891ad019e1cec0498ab3225d2a0e33189ad16a60cba306c60d0c9526b62468151028a2a0c26c89ad018e05324d6ca8309b6135c26a8327064a26b40a883a906823b3c9b68bcb235a0da439f866313f25f843254a8382a22a0c54bd18b1d9d2a0e0a8814507520d04063918b156631cc92392d694d715b44d149ad810e020c2468ece9347493c06880cb12fa268c53585a3135929ae92780cb12fa07dcb404a65b0f629945358a83140229d41f18a96950729f41f18a9a94d72a0c1f18a6a94cb29841f18a64b0fb0944a98587b9482293c5228a59140309445004e5990263962773ceef10263b9a927c71f249d491eb42814d03de491c8e5587996122ca41f28b489f7b3ef4858524fa49e1dbc39d83410cd611e4897524f823e493ac39c77f1005239e07485c111cd61a6c3983e516622c64c348af2b0e72bbc5828b1330d309444f84b3f856a42fa59ccb39167e168459d524f875246b414897130752031c0659869235a033c1a0918930e608f49275873841a0cbc122826312fe6132c34c3a9235a0d048c48479018e032c0a28a36aa2727e43344a37a6da3b3c0a68a37248f138497f51d78d6e5c74a8951cb88a22d326e0c3c915c242ca6abc77f08a64b5a5a9c44f0f02099496b4b4d946e06fa559c45108ee5a147674a379aae051a515cb67165a0f9458649f984c227e20a2c3a9089a0514c3991ac93f3099cb5442e782c60ac43de9246828b11348e583a916a6123c0658b4d116e46049428dc105ce00840a285ed13f127fe2d385a5156527e638f880293e347ec3a989f885cf0b9c8e583a9089a4a146e08b53091e032c1268743230222dcc3496a90e3e0ea424783411a520c0410980d113e228bc4ff8a3714031d5ca9849f9a3ae1e124f8c9f1145627924f8c7530f0a25344aa920710ee47ec4f889f9227e2802515c5a7145561de2b6866ab0c30e84c2542e7875211349428dc116a6123c8c088b701962d3419182e7038e17b44014d0f856a1ef43504c739a1e31740b18c729a1f05840b28d0e96a707bc0f98b4d889a2d349869192969b1384273986095db11349424ae195c22bb45a685c116bd2bb62dd85b916a52b865718ae10b6e2bb2ad0c05d2b4161d602e82e701514aa63d192a8b0e71cf49424abd956e294c2d08a4e956f296c55b85a3157961c6c3890e50de6437ac38c6f90dea4432c37c0e930db0e84473586b8d8e5e5a0a2c44d30d207bc0e3814500ba00f40165869841a4652c26c22f17955aa606796a884b7096cc2655bfac9a022c41681331052452cadf4f9782b63e5a988c129262151e60949478afcb020cc14515ba382456a968c07926be4b44bf256e3899e5b8a9b8c18122664dc2b71d291284d24060c6857d0bce20dc46c8901014a5b8c90658678a964cf2c32d2912ad1618e07f933cb0c31364a4e585f808a5852c2ec18d13954fc69f89418b0b75534c06854b2f6713ac9b457038d7e576aa7ac04b0a2253d446c88d711b622ec4628133094a54fc033853901ca0e7cbd9855081bf014406f563b830250a4050800b2e0536760c6947081df142c02a80ad00e601d46ce80ef2c75616624687d4a5b31c143ea933d2e9e4b62c2bc8b9117a452c46288db30ab520caa685b90a21614e8a581330656019ac28c2311405613e1e987beb09b095c016584b8d9211243c489690fb5612614b961ab08b1c44b1055b98a8e56e2747c6191d1d610e7db98418e22440aa26c165289945c612c82fc902f0cf419f8816a2cb02142859170897f12fc2799164b06b191433054c18bce5304a6645d18ba20242a33c7e708b617629f7c7592af6519c4a75103a2064fbc3e386270d65440e35a86b70c4e187c8815247a2ea60d445f84d1248d2e2e39e87470c712e065c48b810d922e2ac1fc6bd226d25c649e8970a93b464c94280bd0b22511a971c38506ee0a7a8aac58d29fa1dd40dc915529393e5e03e953b07f75b54a0292e310560fec7cb583da906535c28858378b1a5cdcbc89196a6eb4dd4aaa550b9176542ac17c8992cdd60ae3b0863f0c7a0e7c9ec57bd80625ef2ad7c4f3097a56bac14c03b233e13ec28391cc925724acaf95745809653d2ae2d55f290f13ac9f453a389ee17ca747c2b31d1d0fee1fd8828a39b126ca439444a33f136cba2518faa76056cae24b9785e24b3a50cc21f2f1128361288303233d280e1d3965e93ef1dec1cc8253231d11c61a083a7072111b622e93a286c711c41b1846c93df1d648e6957a887710ec21c8b9693d727ac50189ef060a27da501c30f060628624f5ca0d13d60c245015821ad1a535ca0c57d1a832535cae757b78dee58329eec5fb27b95676ace97b686e7072c1b953e5850e4f92be1c4c92fa118be31797c2b0371254b9c5609807a5822831c2ad20c54d560b69354a8d702f4a3552a180824a82b37c4452cdd4a3627e928c90af141c42b576380ae5d8a90bc2bb242d59961d096649a3b1d2c68e4df980d237e2af0c6172bc1511e0439446a45f00d431882970962090c068922ea9cb53948a25819a5fa4f3ac09c58d036e354ac08c03f023e151c98e57cf823e) (ReplayFast.packedGroup 6 0x28ae30880d114562c545848b17160e60bc4af85a12d062ada515ca2b15371c443594a2ba13e4adc85a49df8f76032c03683271aae029c0a289df213e03441d48a2b165a2c7c5b48b0d060a0c0c3768b6315f61b4432a8b6094572f2c11c8a2b256e18ac85a4a2b962a2c2458b8b0716262bbc3ae982f129a59e24efc0cb00da051451583a9179608e410980d1028a01b406598790652114421b83271aae29ac4ef4a6596622dd41f28b1293bf2a5c5328a9b16ea2c044ef8b14953761a454d8ad9162e2bbc2dd8309156f4a4c5854a9b87ca0c0c5794a9796322c941f28b0494cb278c5328b1907ca2c92535c7570eba2dd2532c9e314ca2cc41f28b7494cb1e144ef894d15e62c0c500d2072c9d278e58a8b1716264b04b2a49df860661f24d6c3a12b3d1eee036832908a210dc1938d57028a03441d487bb0ed6032cb2f821328021f3c3ff87fd0f1a278c50089df135a2b7c58d8b4b168e2d1457b964b04a20e84184964712dd28065af8b1d16822d6c5ac8af90eae1b249cb967893c70ea4b2f80390196614404949ad8f761ff43ff832900da11441938d571359277e56e8b35166216ec3ec896f12a21aecb398b2d04722bca4d6c3a92cbe032c01c809330a229643ab8a4514ba276c52b986114811eee09180cf0752032c05387bb053e08c404947bb86820ca41c4921f019e032c03684511aae05144ef89e30f76032c39e80948f77034406589ad2e221eec570856513ca28045a585a116bd280659d85bb13ff168456f49e596ba2bac2dd8b788f7742cc3dd8b3893af25a435d47bb8aca27943de87bb224241742f389d693cb2dd45758b0116a261bc5a449e3900261da4efc3a928ee024a117cb2b045e2d724eec5e30bc240e24edca53147e16ec52e49d796b62cac5af89738f0a25a64b4964e80db0ca4228814502a25a1403681f702a225cc26d8a9692e70ea403681f710021ffc767897313ae51dc4e889d989fa1ac24b9c06d03ee3b3c4b989d782a22a6a4e9c039012525ce0538973075251dc0368801046261da4b9c685059901b60a8832908a205144b9968500da3b3a4e8d0b502c605747df49cf841e1d3a036c0d100da23ba4d6c711100501b63fe832908a20c9c03649a3a15a058c0ae8fba80db05441d4965f0106033c8c5809309aa135ca3b9851045a02bc33596a900da017a4b9c47b065123be0a889ff156d1cfe84f816502ba3b3239ec4d509b21762194c3a9014e0c8a193c0a70752113c191c11f091d098e17a943b05ed029e1d480a709ba135c0638263309a0c8c05380c709ae13741d48263309a0c9c06789f904b6352a193c0a71346159453581450196031c39e835d04c6135c26e89ad060203446ab8dc111de0c9c194873f0426299239fc3a9235a5aa439f821091df29ac6ab88ef0522571c40148ef9aae029c26d84d50dd6031c26b84dd0752098cc2696a90c1a198a39ec0a704c613548be80a709ae13741d480c704c66134191c32306422d4c33142639346159453580a709b213540658db5135a098c02e8d570ba607bc0578ae11b0e1c9a0f7c1ef077f11440e14263814e136c26a83bf089e0c8c13187272ae60bfa1dfc0cb0e7a084c1df89ad06020344c3d473d877e0ea41a08bcb235a1cec8c482671a951c9e227826325ad0efe4d180a701960ea4194832515360a446f284c3099213fa1aec1ef2395029e38f80a6845f0f9458540a7814e571c4d1856d100615941d491ad0e760d048c484790e7a2f2c065918b135a0c04068912f1a9619243f691b713f213a44ee89e511de2744358821d05a6274a053c213019626b418080d10e4e029c14888ee814f08bc08f8145018e032c8e58085014e0ea41a096a9309a08ac10691890e3e0da2117c0a70246268c2b2856d0e4e0d7410980c70196462c4d6830101a20ea41a0829111de13241df822f139e5aa4c26822d041a25cc6ab8ae107923c3415a8d8721a21c54347422f86462d4c331897d045d029e1488213019626b418080d1014e31cc94a40a7823e268c2b2856d018e033c06589ad028a0ea4a3b89d70646098cbf98d5713b2029c8e549d9af922b846c349d781a226b40658213060261ea477c9d113b623bc3ab8b532a62094c4ef497395de2c245008b0491df275c4e88a0113b51c9e065918b135a268c0a280d1075215b42b28b5b169e2d1c59889d91aae2ddc2db88ef0e4e1d843ae8b6516ea51dc11c8b1315fe25cc96b87fd0f02593c5b78b6b12de1b14129891d0c8125ce5b28b5b169e2ddc2db84511b820f2478686310c56501459f48ef819626b44d1856d16b615945a789d91aae2ddc2db8145166203445a389e308a22ba4b3f88ef12e6593a4f1c9ad028a032c4d18b3113b2355c5bb87990ada2d6c2b28b4f0b6e0cec0688b470a4e1df44f289e3023e031c1d492d70f02593c5b5896d12de241447586012cfe16845b28ae916ea51dcc2682392396029c3fe832e93b326b40a280cb13462cc44f289e301a22d1c2b28b4f0ada2d6c08f80c7041a5aa402e91cb15d259fc2dc88ef12e6593c5bb87f313ab16845ba49cf93b2278c4e78a0113a936d604389a3028a0ea41a080c701965a140a681ef08a2472c27384d909d616442b68db5231244bc02e89f9309a352a6dac71f0e761dfc8d6880326ee1f3a639c31f30f526b638f89ac9537033c0494a83841a)))) (q (q (ReplayFast.packedGroup 6 0x1b423a84830752029c12692d706b2097c091829e84bf15b4b89424d871a01b420d8a391476105c5eb83a9019e031c4fc825b04be30145e486e717be1b1c18790aa814f07bc0c987f9100201b423a81f706ba105c20c83d3088a1e64126894d064e1f5c4b6889b2422055c0ad833b08824b5c1dd8259019e031c37380a701363bba220c76f0e8a31741ac8764877720044ef433b8ff22004036847509060ea41a0878122824b5c13384ec864f01b420d86c90d8a0c9c4d68bdd16a6300a193c06d08360ea4563834116a645045ce424d9132481c4f541ef83261fe4400856900da100c20d83d3067609344a68899240e07bc2d38c0913d62fa20f7cbfd17ca1e64908964f064e04bc2d981ef17050cee60385a717f109360368569083620043c287570ea62fea0c9c06d07a6106424184751002106c20184170ad21fe4526844116de2dcc5b887950326253452a4193888a1ddc19d8899240e0eec908964f0fae2c8409785b30d7a07bc17b8ae7049a09640c98afd074246fa220c06d07a6106c2018419082e15a440087f9149a11045898b15162e1d4c3ca844512be253490387d7227e1b145828b53161d257e3c28b128883110403683d30836100c20c84170ad220043fc8a4d12be2dd45a48b7914d64b243cc84451132481c1dd87d7164a1b145a98b6c92bf1e5434b87bf14d61d4c5a3444180da0f4c20d84030832105c2b488010ff229344b2895f12ce254444c893d088229fc55887952cca0eec5918b53152d2ac603685690832106c5ba89ad16912a5e18796650d2e2dac5bb86c50df529fe5899665162911064af920706820ea403683d30836100c20c84170ad211d440087f9149a11045808b79228211143cc87d70d8a2db2220c95f113201b41e9841b0806106420b856910021fe4526844112be481c1a083a900da0f4c20d84030832105c2b4847510021fe4526914114fe2dac5bb84450d8a54ba53fc96512a229563a98784949b2c1c5978b33166a2ca459886970f1e29ac95f87be888359bc58143bb88820eea522c56d17c527ae036841b07a611143cc83272422593c3eb812f0b6607bc5c08b8916a61b145c349e598022ffc4f2894d2ce527963cc8899240e0c9c908964f170a04bc2d981ee93bf15b433447659a26176c31c425f889e1c9c12f44438936127c26b91d70c710d76068835c850b00cc14243c1948a2ce21aec9e5019e12c40368359018e277c1e084170832100c20d83a90682024c3b28a5508860d744f58ab1149a1a640ab8ed894ab01b420c841b14aa2ad42d38ac28ecb1d94067806d082e106404989e509620d644ef83c1083629fc59e8bf10b4e2fda53fceed1dca186476e44439926318430c8c7a86bb5a1491d835d259e138427384428ecb1d940364a65a3520a9c778476583ee1d92522ca450b4e168c5fa4a4597e616945f74a2b805e024a4ffd60f2065277e4f283c100da105c20c841b13be07dc4f580cf06b212c4526816120660ab41599019037640724f5ca7f1486169c53a49e58ada277e3b2806c93ab04e48714765883213be20d87ba8047008c3b289ea89db01b41ad80c7019e105c201841b06821e045a992d704c213b427787af24c627e44f5802289df13bcb0f44ed89da139c01648c1918246a2142c285150525c6017968684230d6410896a891df0e3497f444380ba110a3ddc8ef15791ae626e84ef0d71110e1c2838d010a097c8be43c180da106c20b8a9a877b13e4259432380ba02aa053c4dd09ae096a036c3a9014e01b41c28322865326ec4c7830913110c9e22183bc845f16ec2259654828b1d5c4b9406d819601b40688145149e1d5c52c4145845e1ffc065806d065211446ab814507820c9a21bc62b0cc50f9636495348783276c5158a48864f01b40658a58845f032c036832908a2355c0a280d1075208bca3b83e5064e2cb45728b6916862d945aa85bb14d625ca193c0d100da032c19387550ec22d1a193c0d1028a029c6ab8329086e114403687bb019608bc1f28327075251dc4b889df10060f04118871105a90f0606889e513fe0f045228ae8878303444ea8b2907822d224eac9d5148b1e144b9894d1666481cb2a49ff969616845bc49e581a227944ff85bb0b422d2a4ffc0d113fd28ae4b98a5c93bf2d045ad8b2b16ba2d7c3b08785129a481c89f952f16b21b445ab865513bd0f065a383c115ed277e5718b5b15f20f045af497196362b6c58c8b27163e2c743b085bb12e62c8a1f2c22f019601b419483271aae05144008a450752034421b947707ca25c45b48b4316c62d9489f8a6b258125c64b88a5687831e5419d877704a20e84b3c894d1132481c8df965503260f024b8c3a9086e51dc1f28a5d227e25bc4a886bb14b10f965998b79164a2d9c5b88b750f321b2455b87d6845f1eec065806d065211441938d57014e05144ef861114562a5c1f2822f10021acc4b88b1516e21a54854497192e21a644f1d59d1e3525c658b8b110d9244fc34989710df508be06898790ec208bc2d08b3316f227944b98b7487cb0514193806d0f76032c0538d5713be28ac54b80d130f2278c18283e5100208bc2d08a5a87cb2dc41f28b2e93c7277c068814500da1eec06580a71aae0c9c51598790ec22a5c1948451086e2c5456c8b1714ca278c5858801162244fc55bd2f712dd278e58b85bb13c5) (q (ReplayFast.packedGroup 6 0x44b2260c06f0982575a0a3d2b9028d10ee29b97c2840b140495841479abe35ec034835d1896051c1598d34828f357c1ae82051af61d2c034814719aa02346b9849500d21d2c1ae807d105210eca5b84ed26b910ee41488c500d230b46c195db303618ec336923509d9051e03e8343068e10ec0d0857b24a2051c0a8809109da20a444784951ae5128e2be85e126fd08166bd82051abd11ae2fd9224840b08141ae44458f62495a221c4c326cd10ee1a183470c650d761ae83dfaba235ea1aec74b1546318a1a5c28f26210d162618aac866f04cc30885371fc501be037871f1abd01be1a2833700de362c1538d34866f0cdc1a2c68500d21c4c6bd433780de0cdc03782a107020dfc1ba834507060d041ae865b069609221aec06f05420e041bf8375068a0e0c1a08241069700e47ac4337855a362a037c71f00dd0bf62cb97c685ef0bdc60841eb8bc63052047c08d0a46455a037c71d1af61bc438282fd0cb6197c037808f07020dd414f80690d0a09ac1c181eb00725cb419b8cd100bd0cde0418347133e44a20f5d4bb066d023e1c082fd06ea1bc4382865b0cbe01bc14f92410bae0104b9684af09aa136490e81eb011d0cde60c960d18fd07ae3a585fb0e0a1bc40f581ad0baa17642af928883d71d2c1c0837f0e9a0e0c2ad933d05ee01a4342874b015e0b440f5834b0f6213b491694ae811f0e041c1805e80df01a414b8d930cde1d2c0378cd92bca01a419b808f18d6314463b8c5f067710aca2b408f80d20cdc04792ab106220a449788851272600c1ef835c811f01a43a58d3d1b2e0e4c30c81510ba101be14b8685068a0d041a3849b2d9e49d426e806f059e52bc51e8a6d14fa0e5404789ee85fb35ec19d82fc885719bc49488d10da624c4443914b05be25ac8b480a5063258dc21f815f0b7e59243cb95ec87bf19bc369914b05be25ac8b480a5063258dc3c7843f02be16fcb2495ec86bb328ca2b8cb2867751e43a542fd8e0a35ec6af82fd0de20cec616835d199a01146e4952086bb09d403497c12d2a236446b91f5229660049a1861118a20d74651433b8e0a35ec03486851abe0bf437881390676315c1ef842b04ea5f0462f442b80d25f0460c43df80d21a143a583df064e30da1efc74b00d21a1413a83271a890cee034868502724a846ec833b06ba1844412433b80d21a1409c833a87270d041a3842a86970d0c1a08485085d0bf66af87050de21d243a08d7b00d21a1422282fd07a61f3c3de844307be2eda17ec0690d0a0bf41a5839305be32a469a8139254235b21c9c6851ab64a846ec81391b910d2e3a58d67090a128c109874b02ee01a434283430682318c167983924590bf6034868507020dfc277834b1a824a846d8813905fa298a1a5c4ef0e96072c1c0837f090a0bdc1a1834117322e3421d8b95072610a42358b9d11621d7c445834a89df01a4342874b07020dfc10984ef02ee0bdc1678b8c89df45ec034874b1b8e31c40b48cdf0b060204a4b8db11876010c43f8caf1ba630ca251c4ed00d111160348705088a128c276c66f1b2511161a18341088a2bd41ef84ed07c20f9c57844ed86860d045cf83f715e5128e1a184a309da2ea457987fd10022ec42d28bac89db128c03484ef0e8a13b437887b10ffa1fbc34f89f513e62ee45da8929242255ecb65896889db128c3a584ef0e8a01a4342834306821b241cb957b129e22243b28b8f176e10bc2764765890a1fdcb378bc909da2e4a3a2c89d12a255ec364cbb50ffa2ed457f8bc5100216945e044ef86822e8457887fd10022e9c2d28ba289471d2c0e583430682128c5cf8439174a0e74b38846a89471d2c0e580690de20e4c251843908d622c4456888b12a22264903957b09de1ec43f7869f13f627f45e3892924225b2cb2744efacc62f12276c75f0696084c16644a38e96072c1a18af309462ec41a1874b0b4a17ec5d644a387261fbc5d98baf28da54aa222c343068211141ec8cf0888b0d0c1a08af107aa2bca1efc3d306fe0dd41a183410fee1ff4400848f17922ec45d38bc517860f7cabd8b01129a07b4903964b16f5110e1a1834124c20d0c1a083db07da2e7a220c0691af50eee0bb934486bb00e4bc24327a68a460cb4d8326867731dca5d8dca864f05dc166425f95260f5454e4211808a1a5428995212ee6584446b8251073e452c1088a0c849b5484bb9960d11ae09441cf914b04f60846050887103ef111c07191be80db0114acc402380da1064068802309dd07be4ee903a832742841568f06819f47fc25140c78f5e498a053c58d247501ae24d84d70d6e18e2011c1f70ad201b420b8403090620043fc819303de01ac2d380a700461e040638b9117a62f445e68bcf2cca111436296591299031e2d384170806106c1e98697018e36ac067971d2476336a067c15702b63b84689903c818f0c3c1828bbf17562e6c5a986ed0d8a2eea011c06d08ea4b5c20d841710021fe424180a7004615a41ae876f068215b42b180c706b2110ca8940a7832601ac2d3880100da120c2b4835d0ede105c20d83a9068208e42b680cf018e048c14f8563071a110c512825a80d701b423a84830ad20d7420d83a9014e28b4517824d177a08e406780c704b64b5c14f874500d60842126c06d07a6106c2b48193014e100c5f387f913c9029e0368403083629140f787f91002) (ReplayFast.packedGroup 6 0x26ecb328955127a25341d0877709361304274802b136a198c37482690d8e46246c886fb03ee1a144c18b8b170a06cc3f64b3584261c7c4c484e909ae127c24d831f2272263435b866304362cd431c4b8d893e0944129898f227226d25c4c9c7005600a400c80212c82267c2b58b878b4226925c2c8030efe127c24e872b038215cc94187df0c961d3c3b686628c670e6421c83db0c652e0e21c83db08d12b7e2fb97da818f114c063467f8cfe2b7a517c399145d2e0627e969c96f71314adc460d84c218325bbc0372e792dd617893e496e70f7c6cb4361867e0d8236bc29d0dad047608e97be96e31bccba64b6f8cde57825b5c05d238d2da624994ea96cf131c917400d839600325b2c4952ea52d8e0cb8fb495e309544c741f595e207d44bf4af18056006401080292c81031e27484e7071211340634655873623945788251136a19544c44b61882246025afc76f0c712cee01580190ece2cea5aecff5217d2d6e27484df16b3113cbea4b3f8992081251ac693141528c604a82d08db33c1c59f90ac8d3328c434c8a348327064c85f4281893e1b6489b427d85020d9413e4b5787465bc256ccf7b15b242825aac6510d612d4e3bf879d24c52d46046882b01452d3e14d97689697047c06d4b49831a50425a3c54b28652d1637b94ba9687452c4628d1a968301449f8425d84ba192a59ec9b50d8a273259dc76b048d2ce641b950b10712cd63b78992940b0f5c1ea8a049667135c00c8097083a0252598d46f24192cbe4c983d5132d2cb69f488d69657266c4e383ed13250b6e138827913ca129425380510df2548cb698c8d2a42235c46d877b124e0b6c8a588c502665e944919319255d2ca6a418251164f07dc438827a96471294abb953d11720c14ab543fb80fa0fec0454b21a4f20ec258fc129099e556a038c26b01fe01c258ec2b50f7a02448bc85ae96370aac8524b19806205b40494b17845a08ec0164b15aa6e0412589c051031a0284588d41d24ed2c3e8a294d72b592c361769232954356f449b85370c222a842d748818dea0ab416f88808e9300d42629426875f0ebc3a44b0988a207b4247446f862609ec1b5846e960f1e8c3e74b05ae7e009cbb24b038b1a142495d48e581c610f48df46c98a4e1b24472853c96030954c3549ad864226b2319c31308d1115e35692d4827f04fc22b8632884b1094c2840fb882203ea57fc03125a12bf60f9925e95f70eac192848e95f30e9420b848e95ef0e7423791d92de12bd6ac780908e530e8c072966b109a215417d89590aa21ca43c44af3a87202c2578c77b04aa07da087c0e32bed008e087802295df1e04132839095d73b8437c8eec95d3482cb984ae78dca099437549018afa01fc2f389012aae1b0c36080a5120f241c2e34ae5a8de1452571c7090fc61f542f692330dce11e424484eb0c924fcc1c84ae18cf61bf43724835906a55c256fc7110f821ac256eca0112112b6616f90c091832b644608f0e95b323045324ac78f0615da28dc4e109b2146a4fac5e10afa0bbc28589f50b8e05f405880430972530cb5349f5920627d24e7c7cb06b20b14b00474984b21d223e2c35930462a2a31ac7c50f9a4ea431a8543139e2a2a221c11f0a8e110a561d54527fd1e1e95587872ac92af61a990b4956f4aac55ad14d22d12ac624287cb23b92a7645d8211094d2a6e381951e952f1f2c54d46ab86f60ddc0e346a58d4a1aac2784a939a6e035a545c2c50cf929fe1cb89ee94d71f043e392628d37134434d4a63a5c64b0a52ac2751139293627e9630948b05c415e85da9477094418491fa94730954368891481e303c42ad4a2f84a20c1c13d4a2dae2a0282512c8bd11b6230c41388b922964542506d24d112653442d649fd85825a1a4fdc58d029127e68bb89f591ba5a9a4f9c28f2c7201e4065824093d7141c45c948712d9023e156808e91370a9c13a889a93cb0114b4749df817a05b401b950a8e675a9c462873293bb235cb5349ad8756096414f45d78c62130c2eb4137826e20da4b6c8b9117a557c46d981c8d730ab481986b9054a18ac80b46b985520a94150901720521f2c35c8cdd181e340c67f896d205651249d4496d92da20b409988bd094a14dc1ac92c502464f6c728496d9a0633fc045953b02a23ed4986973b28d60d6433e8c41287d259e8a28f5492cb1d6c8b7495fa6ae55c2287d28f0a1d2356ad697972bb523462678666915b165cab0489d808a55c441a916891371bd4b17442b8df210aa44cd2950486032c987488b8a165aaa412c39f05c906fe2ac81be8f5f1f2c9414797ad4e40c23b2c5070dfe49a211fd17d00b60cbc11f8d288ebf290452b8313149507660ec95288e9b0d6401e8a8a8e93116cbb3438f8b16174a0f8c3410046105c1c5838f24f2497a07dc13f03e103d607d80f48e8b03ac01146c981ca04222a9c0e50a4e154c8e181088c671054a4c45d58f7a600a2e8c5372a2916fe06b80db06b205ea08ac11500b2015cbdd411580e601d414581148a471ec49bf44c187be051c6b643df898201a41ef44c1898213be03784c92bad13b633788d4898335ec6af874b06a657bc631435d86ba4bd46af435d8e960f7a0a3cd5f028e0d1e1ae974309824bd41a183470e96347465f816129ee20a48a584ed1be6377ca09948325b633aa276d14b226650646758043010e))) (q (ReplayFast.packedGroup 6 0x201c89d89831706265c10d8b2b07e2091c4c6421b8426427c1b181dd12fe1044206898d0436264a123c4d700321ea420583cd012a0b520fac213138e031c13488010fea266c4e6843f08d20f4c1f882cd1319031e035849f093a091c0fa80c71312271c4dd899b0732201440689c30bda47c44aa8959127a206c3198997236211643b786bd075e1bea128c23d0869031e26b84e9048e031c20b86b7080600a42738419029a2ccc0fa8269090a271c1b2897f207a3c6c0a98fec818f094412383a5068201ac134849f091e0e140638b5b0ede363a128c247074a0ca412881f504d2135c00c8097138e0d944f1898c84a301ac1238263074a0ca40fa826907c20b544c489c7131e084c12889f113850f8626b918c84c7091c1d28269089e098c247432989d2135c35894770d6d098e0fa824700d6127c4c489c70bf6200c4e18b8d227227c43318213179507d60358989138e091c03581f1074a09a427484d713760ca4187844f131a2be420b94770d621a4c13190b5132e0f9c4bf81f501a62e1a131c4d70032464c16881690129091e4e1899314fe091c035898913760c3c4c681f10652113c4c989c704d213a401084df07a60fdc1f08997230203ec055826315ce0be2123c06b048e16ec10989891376270c4c9821b00d626244e3966512aa24f44c68993133e193c53f8993138e09a424f849d07a60f844cb82cd0d0a189c37d91b1167916ee0358989138e270c4c9957b129a481c59a89f088831bcc78e442f8eb20d3a1fbc9c713260fdc4bf424780d600ac00c824709d2135c3588269085e0ebc83e442f80d610b64c48993043e26ca1d7c693138d08d62dd898283e326244dd8313133501ae32f89c703e201ac11a81f1138e197c1b24235846a1a4a035c06b03e21a144e3865f04d20ebc16a8364875f01ac0f8868504d2135c00c82cd012d01ae0f88685138e197c24f849b00d61d0431c869280d701ac5c989ad04d2113c32f8019004210b432e83af00e510b64e3865f0d2607c2035c1f10d0a2e4c12c865f04d2127c24d8805227201ac1ba8741053e18e4267866080d711041bd869700d610b45c9865f100a117440681f10d0a0964134802109be0bd405585cd085d1a5e32f89c703e21a14134841106cb0d944dd4441972609641348a13053d0d9634b898c80d7197c0f8836500d510d624f849b16bd01ae274849f0d3208e43b7806a86cb0e9c5c9825904d2008411892cd053d07c65c9865f03e213a426b83650d62201422e8ba315be09a494387dd093a11048f5436583e20d945c982590cbe09a426b801900421e54519837b06ee0e9c402880d04c61734217809716ae10d2217c26908220b3c217817102ee070a5abc1510cbe271c0f88a33074e09a44cd849b137626345ab89930622088487194051e3528ce5c9825904d20d9414f8adf1bf207c4509c65f17462e4c12c82690032201422e82f5250e133c077441189ae00642088095059d1e561b28269059a135c00c8097171e26320f8cb9304d20d944d6844f138e197c27484d70032008450986b10d6e19744e1807303e2264c51983d3080a4fbc3ca89969467113c00c802100e628cc1654a13875626b4227802114262ccc58f848e94270b3c5094b8fa16a41ccac3959a86cb271c1098365046a08e44e1898d171e264a5abc99b13865e244c94365938e2e4c32f849f17420d945ab913910092e8e3bf8804973f1bdc5cf4b57842625ec4cd89b3136a0e6c3ad913111a6253cb7889c286cb13a432f84d70d622b7c5c9825904d2126c1b28d230272438c889977f22150d965c9844f07562e8410989c70cbe09a424f897b13661d6c1b291391006270c4e6878f16ae17ec4a7848f11fe613a5d0cadf09d2197c26b86b11bf22e4c1348ba1089e0eba1b2c75b0d7a26d489889c32f2e234c1b2894f23e10ebe12c84e90042137c13192872ae60eba5d0cadf09d2197c26b86b11bf22e4c12c8269004220143bf845d17412b7e32f8ade97430ebc131469393661a4c4dd4b9f827261c48714b9d8f322e6e9cb957a9727197c5c989c69733429416f8f7e9727263c4dd89c3172613a426f86e9172b195c4cf4b938ea609744da8785129a2464b3e8b91936619744cf425d893e097257ec47505a10d3e1cb834e946b127407c855a9467135c00c809516662bf2203c40712fd077e0158019004200a44cd964103be25ea509c8c11319197e32f899e941f1f9c40346998d32284c51a8a0e8d331a6434b869514652e3e1fa91ce971312348ee4269933e09a44e389c30ea61e144a788ff12aa24f44a689190e3e26ec180865d0cae26cc4da86932cfa1bec4c786bd167a0c74190898d101a59dc2f68459132d2cd624f836b04a2094c5c6898f136a273489b86bd2a5d09a64e389890602127c38f89bb138659944a68955240e24f41348b35100a273489f898f063e263434b86fb0d7a44dc59e4b858426086c10e8993179626ca59ac9890e3e26ec4e1966512b2206c4a78889093e12743fc899b066618cc89c89970cd2198c8d8856d0ace1dbc4bd89a52a5a264a134c9c713121c7c4e18753060200ac00c8021005259044068803090612244cf8b8d2a62084c134864f1366087c4c991ad0ee22e1a134c9c70e3e203440189c30ea60c044c48b8d2a622cd44c784df004245f41098b8912f61dfc23c848d0912) (q (ReplayFast.packedGroup 6 0xd044c940fb819a008c06380f108521f3c3ce89bb0046031c078842905aa084c1ea81df039600ac00c8021005259044e680fb1326593c065842512de25d44bd898910ea206c1cd846e81e301ac06698090046127c24d849d045e2dcc3e18a6b01e21dac583821a81e303340ef81cb018e08bc24e806b3012008c24f849b16e61f0c84f8a0514d600ac00c880b16a61d9c12480f1061a282c140843d15ed0c361f48b8f143a1a5450d4281940e04fc4f340f1943e0fa450840cd83be031c01187ef03e60a04186806b0046139c24e84df046a04fc10085d9019a03c44e189cd1306269419089a8846b00ac00c8021005208d4b20430d80d6008c21380cb1406080411c813f06190c4621f843914410c360158019004200a4b2089c3139a265c07d89d713650a0614081f30046077c063802b00320c3421380cb01a60c44122865926cd0c46011876b0fde01bc24f849d235a0c441be8a6b0e9e23043c68a1113da28545048a0b04d259ea186c0c703be0a04186831e86430e74473431f83be00640148b4a861b01ac066817507620c32188c49f09361a9c31c430d938626344c98989170a10ba140c023018e10a48ea4269887e253490380fb0fb1077e0ef89c2845f263418889ba8437427c4c683d7132d077e01181df045e086c24f849d1a061f0a10dc1df045e008c134898d0436077c117806b00462d4c8ea880a84d309a46848ee1213e29ac15a903c84d31ae462e8ee314d6091e155903283bf031c03581df019a032c4d7899b00460e740eb89a51326567c4c18757129e04fc444899707aa0d3210dc21b0443008c3b589928437270c01187c70f921d9c3a8806b2af60d3c1cb894f0426222416a834d0436282c1f48a22843708844c640c7803200a406393f900d6031c0ef8203045e008c27384df16a626bc4bf89cd043603ec91b8d248437127c24e87c304361d3a117c06f2fb634720f9c06b1335031e063806b005600640108029133625fcb2081dd03e601bcbed8a671a3907ce015802900320084b2081f300d6266c4bf81dd0046139c24f849d09be1f0c5a99237139a03ec08f8d2483e71f2401140c78046139c014940b018d076609c8f24818f047c767897e80d7031c011802b0032008401489a500d6072c0ec80d10fe625ec4e689c30ffe590407d8729135215744cf41d983e601ac00c802923c501ae01180c7134a1da40f9897f09ae006404a81d900d6106c4c983d314fe270a035c49f093a086c117874f06ea01aa117c37d0712123a0ecc4d7003207cc04a80c7004613a4273849f0056127401084df00520c043fe87f30ffe123424184c1134a59044e6897f13761da407d821b0e9e1e04ab9923703b1086e27380290f46053476741f383e6008c3ff89ae83e7086c0f9822f01a6091c4e1897b1326265c4c683a307ba27ba123c0230842303210dc0c7043507ce06381f3043703344d241f380461ff413480c703e60c7c4d2897b137603ec4e1898f01a60e8cc258759132507ce011842103e6091c1868269093e1274140848f15f20df41ba8a6b05aa2cec3a787a304350c36210832515f60a061c4837f14d62bf2134c0230fe62732123c0230842135cb18822f01a61fcc9548235939a086e4c980fb132e25a410d422f818e26920f9c1ed03e6072c06389a512f6260c06980e313260e54083885512b2086eabd89c283eb0bec48940c7818e008c0158019004200a43fe87f30ffe26ec4e6964113860e843ab80fb309625cc4c78997089e54420eccb3d1c1503ee1238234818f008c0158019004200a44c480c70fe6097407d89bb167a1ffcb2089c30eae1e144a68919240e2e4412e89b500461fcc4e6802109be28e448a898f06d60c8422791710fb6091c05540fb8ffa008a063c0230ffa262427484df018e2e5437240c78fe6008a035c37f091d008e06389c703ea00ac00c80210052270c117899b004625fc03585a52c8101ae1f987f5139a10fc2d381d9134a15a44bd402380d6262401181f5018e271c1b2898f045e266c186898d13861d4c1d08789129a481c134802109be0ca44d787f5139a1e3c21f87d70d7a086c1ed899701f602ac17c421b935e1fd44e68365131e0a044da875307421e244a692070f1e10fc3eb86cb2cc20c344c689591036253c47f89770de21244a9587bf283e24a446b91572b9e28644c9842304350ca60358989004607d44e3822f13360c344c685df100e0ca45b085df1336270c4cb84390b4254a44d280cd03bd0ca61e983db2302265a117c9c3138e1d4c035898907421e244a69207018e09a40158019004200a43fb8801139a59041178983048e593c4cb8329131a0ebc1fc83d307ea25fc58483a513250ebe8e885a10b4a264c4d280d312fd0ca626b801906510d960158019004200a4183899b0fee20044e69641138611241d087530f122534903822f2caa091c4c14329880a03ec51842638b2e224a10dc71d216107d638880c68047271c0358989018e00ac00c802100521c444e183a123e225344ac920710362cd44f881f52c82086c3fb89cd045e260c01189972c9e091e2d985b7146a26a2011c9c704d2008c84f85a5080d008e109806b04d2126c1e98023085a0fdc5c583cc8047114400c8029074a46b42478b090ee2008c06b421b805600a400c80212c82084c035898913860e844e382691336) (ReplayFast.packedGroup 6 0x105c81393c904ea5edc77744178d0a1d2c28684171dc2406481b8d09207e3414683862b081a17f429586f103de3edc15086b322062a5c3e087c709b6427c3a781652ee2022c31d93051051105e02582c9081a1bdc7778d2d1a5e0e5c35c93f50a4220a40e795770ec22314203c27111a90b2682783f31dc9095e9d88257205a105c35e84fd0106012c1649037080e236446b88db1176231409984a72bb654fcadb8067124e039420dc277150d101e00c8d090cf61d2cb53840720750b2620b821300c21d2c8b08821103e04cc45d88c511b6576ca9f96a70a2218ec2a582c90c22129c212904a859313f49c782c90835109628387e315c1106e20d904b2f42298c3ea441b8bbe1af425384a50a6e5f8c20d8c9f1ebe141c1fb936888371bf433d850b15c21ba417886db2c4e15ca20bc0190cf613f4041874b2bd61bf467d901d03be178481084078a0e0fdc2784257a76240b42038257209e104481b4257a05a101c20b825706fa106a211c6110843129c5a188b8883740fc7b18419a2c209d44f2881f0266257c25297e32f55095e8168407082e095c1bec6f7204d095e81684170de2084c27e80610e961434698903f22c2208440f81331176231446d84a7094a576ca9f85112d4e184429b863b0a96177c1be867f1a26198c2b98fb72e024b8c53181250722203412b87c72d11105eb068275204d104613a97b6880f1a148169187203a101c206c5132c1a5bb4a9e8c8d11ae236c3b08601118a04cc30e953f2b6e245c072839f2f61101e81286f720310916122860d0cc507d628996ed2a7a323446b88db0ec2180446281330c3a54fcadb891101ca07d2202d4cb2d4d100e00c803b233e13ec04182ef0a1613c427d803b0986511449b87a70c990fe62a3935487ef16243f183f587e2191457043f38d722d121f8d2830f824ed21f5c57906be15da1c7c5070faa1f8c9418ae309061224bfb82e90f9e15641c743e78a1a0f96409902c87c35d0c72c8e60879b142c37e867b05de0aec148970c876318ac54543af848a090c10787710e9d0e9e0b39684867f4604405433d867a0cfc40743a1888e038c4fb4399832e056ca0843978d7202321bed03b20be56b482b435f8eda4a620a4c5052d6103de87081391f1903b600c80bd006e1dd40a4946b038e1aac07680f727f20d7c06a436b817a05b4ae4906b06d60dd60be818d13f641b21b5c05114590d96a7b9016869f0b2cc204239874e08e45e54267883e0b42130c01904c2099c0164343803211744204339a5de1162194c39b11ca4712190c07d115a559a18fc153063b4ecc6f74311938a3ed2186c19522b10c2eaed8d6301190a0606e856b01a909a62f090b084bb169c0f1425195b2453a124d4e51ef508f6337842b0d3908d6aaf9590845f05845a4422185de252210dd7d1031a24020f9c5e1307907c628894c30971077e9c4851083bb04e47bf413f80a2585207dc813218d03c67258e5f2e1238e2069c0691a9d033696390b0818f05c47dc406b8732239a015c2df27f900a6948866a80475214496973480434e24a664019803201ac01184e9093e127426f87fb0fe207cc010863b0dca270c1ce802b06821dac01489bb139a2cf421f80c708d20f4c0668a6b0e9e1e343d187d7132e25bc1eb8951131a5bc407d40cd86fa36b4b2f8291307608f433140c7916225440f9966d138500a601581f3004600643fd806b005100ae00c80230fe227344e180210c7607cc00c80230fe21fec21f802b045e086c3cc89bb13262cf45cd402b938600ac4c992df03e610fc4e1839d004218ec00c80230fe21fec4dd8b3d132e1f5cabd95030e5e25341f48919131a190444f8af0805707cc21f89c313260e741ea95028043270c010802300321fec4dd4021936a1e04010802b03e6006401187f1093e12744e68993131210fcabd966912aa0fa45978877131a0d0c3d1889f0e9e263c3b3842d147500ae010802b0f0207cc00c80230fe21fec274849f093a137c12e86510dd613043e180c7132626cc4c683e92ef1031e0f98023113e0c74597909e805707cc00c80230fe21fec03581f1045e097410d89cd13261af421c8b9c805307c4212822e8043006401187f103e61e043b5849f093a0d043a787a306221e34010894d240e27341f287d7307e263a010d66d03e50066011801909ae031c04b8095085201ac273802b093a008426f80291336590406686a913861fbc3bb80d3132608d419c957b0f4604fc44f894d2322260c2ec898f05f62694b3f8655135225ec2b2895a81a7031c066802309ae006404a80970fde2734035899b0852270c354802b00520084b20876b0196034c3e7897b134a1e341349674819b00ac01480190042590403580232fb66024066899306821dac5a9880a819b01ac4cd89bb019a008c00c84d7012e0254214821b07aa077c85840c781e2031a07dc251136503c6015802900320084b20806b0602008c066899306821dac5a99300819b01ac4cd89c3073a008cabd8959103644ec4858983132e04fc4bf81dd07d60d8a063c06b133601ac06698092fb6031c01180f1085203ec84f90b11376077e37c90b500d229aa07dc0c701e203340ef81cb01f6086c0118429132e1e8c09f8457130626cc21e8af71385086e01189971376227c185898e81f701ac066980900460f5411080fb14d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c54025984727d2037c40f806704d61b6c19744278e2a012c177850b27be52a431d95db118e232c464882b1176209c46d806704d60cb43f986b30c22129c77296a72a76109c82543e788de028c1f38edf0b4b067c815459780961acc2cb8b43103e019c135832f066a0b5c3f9915d10722324aed86c5150208745624597ac1a29ec10e8ac08ad73ac40cf8f5a87cf11bc1c780a3060240b4025850d07ce3b9c6968d2f209e148428984df0df61844302893b2e36411c48e808b055e20a40e788c5124e576a2aec00f0c76139e46395da89af16e4a9f449b80fe125446c88d7229623145a1914f2906576ca9f960d05c21b3417180e904ee224ca0f849a893f01fc24a88d911ae236c45d914b118a04cc8a795db28f61b34447449180fe012c24a88d911ae236c8a588c50266453ca4195db2a7e019c12a844701d209dc425889710c2248c32086071126555c2c1819c88df124481680a3071e127c81986bd08de1bc404183010e960b0427e958d272619ec30884df09ae139c274d6a7301a412a273c0190096235c46d93e908ae04cc27086dd00ce09acb8544df8096129cacc88b9118622f4462882711b6576ca9f951700cd135e68b888b1eb5127e81680a308de1bc402584950a1a127c826906110263d8403f8b4303be207c45c8067094e129413586110b2a198c31d95db118e232c449883f0d86453a24fc4fd01460b04378902d0e9640ac681984127125a9c7db9030893b0b048a1446f892211ba24dc84b0b065e02248d3b1206511be289903320561c549c44427b0263ed21c7c38f084e4edc051446981460f9c81a4427884e0e3c0518301205a33dc67c8edd08d23d4c5a882a108de40948a191d288df109c76e902d19f233dc051830108d23d4c5a882a1071e012c3a5846f20460936379824d2d2911be67d92f888d30e3c051902d07ce40941778cfb0e962b8c810850b05de33ec3a5803f2732467c91a864d0c761f444fa4427884e0e3a22bc04b229623148ae97a72bb510d646b914b22ba095446d813300ce019489a839f2309108e3a5840287eb323412a960d2ee60e7c593438fa0560e3c1fa80a3084640ca215c1bd15e5108e0dd8ede87eb0fd41c780a3205a0aec3158715048a0aec31598470e2a0a4433d83cd033e0cbc75886db01bd0f361e69216848b00f412243f5871e028c816804b1dba06ec0cf902307ce40949ef863b2bb607c4463882b11765aec045438f871e40aa11fc2b905de142c11f438fa05a028c1fa84350de210ac01c82b90a1a0e3c35e88130de63d842118244871f40b405183f508560a4421a86f10572115c234838f27125a9c2379030871f0a443a58c9f2712077cb5385df071e3d7a237c29125061f54c0697f709061a0c3e7446985de0cba22bc2910de200e415c830100961d2c6988d2d1a5e4e24b53905f08ae3d8c12286112b32129c4af839f1172452c594915c848b0a44122445785721424b80823f291e0cd221ec0e9087a067221ac301086910f643088eb0aa110d628988d7118a54fc46d8133191a56dcb06839f01ca094c13d885310f110ae3a58cfb2046407421586f10de640949c481df2d4e177c81087d515c6122417782e91ea61564bd9980c88573234b0695b32dd90fd6051836f202d0eb6b76953d0a263234b0686010ec2236c129813327b20e7cadb436f807213f4160871526ee0a44af593d4853f1be48194257adda5e64a9e40a3a05a012c12b83ad01460a7c770903d102a0acc81b81cf29760c2c13586f10c765d6a14fd3c904ea2bacb0640a380960fd47709019207a028c81b829f0de640fc31884c32b262aac1358695039d0a7e28994bb25da236c15082b502a204cc14f40a3a07a341c682850d02723d5c0518a9d06dd0fd6819952311b220ac9558ede875b095c81683ad0856409c041874b22c209d4099960d11b61be41fa85111a561784c14905c885740b412b83ad084f5a6c80b43ad8a1a0eb42139037207a04e486b91750c323d5c81f98572dda40ec37889ea884f14348b082751042207c099960d1176236c37c86f70a22413409c84a7094a5f8c7b043ada04e0eb435e804b0e96143421386f10df234ac826902302723d844f284a7094a077c30885370bc25f8c82e881f301a3edc9418fe30ed649ea213c6bd009658342898c8d04f2235c46d88c5026654fc03280e52056105e8d096ec875b0eb41fac6f90dee41821d6c51311ae2314a9f804b11b604cc03280e52296583413c8c8d0a1a40ac09c96ed020e213448c8967124d0a7e6a8909e84af494c12b8685205a1d2c2868417084e0a7c77090371a12341468385fd03de141c3f18fb707e90a7e10986bd00c24f248b08ee51042207c09988bb118a236c25384a52bb654fcb5385110c2214dcbf1863b0a963bac2ef85731d625e843ea83ad015a0a7a213d02d04ae105c2138ee1203240dc6838d051a121a143a5850d0d0217f421681ee884f095c20b902d0d0a109c3a5842b2d4e14442ef84351a2e4074825868107e3141c1f883f724dd10d63a5843d105210d221ed02d00961d2c46295db0c7610f44108067061e2a34308862b27ea3b7221ec82b086b0e5c62e8edd1dd61a04216cfb707e110ae34284270096236446b88db1056231409995db00ce18ec135830f011a3b7431597a0884f103477284258d7252ea20bc257205a) (q (ReplayFast.packedGroup 6 0xb5c3758d57065a2a4c169474185da0cbc199847305a510f6263829b0e1219aa1e0c0a108d20a6c16493910782197c80b83e720690bf633786f300a201fc24a9695053e5484b0c88d911ae0b8c5b2914b118a15fca41843d096d02863a080a11ca60b2423882fc8e830b24050874101a239423a0c7450cbe091c17e82c9014211c43a0475182fa354a238c035098650b42a3939902464114b0d84d509b64d7c02b80590cb6194406d957323c211c23a0c6f90d0a1ae43a087868e8b0bf416480a10e96494ca1693991cbe34ac26a84db208a586c02b865b252219448f043e1a8960f823a0c5e10e0a397453d92830faa107c16a401980322c5a352c0190d491cbe00c93648e53006442046dd80321d1207ac01901e91b5e00c915484b7006412d40eb803203aa365c01922c91b1600c949c8d6f0064a0646ab8032486a334c0190f3d16de00c944689e300648b34425803213c21f9c019225100b600c802c85fb0bf481343e78cde1bcc03e82b32a3648b4414882b2e425f1a17ec65f078240d435c866f0df201f43c392ab245a0bf441443c187ce0b22068c4c70c620a5c1e08c212bf20344a1243c1898e5b82164c2c90cbe16dc1e043e18e9606f491843c18592197c81583c1055a409a1e0c6850a1a04e4a5d85250df23d5a165c4cf0cd10b26050865f05920b2c35b904c859740ac32f82c919ca0b2a188c0311a150b2e05083e1033e1c0c33d93df05de142c31d86eb0fa227d4b7c8e5c859340cc32f8247059602841f98311206e0b2435c87cb115e1784941904a86fb0b14aea431186fa0f040188123084a144446c882b1176022c252815124020c42212c50d0f5e07ba1e0c4cf0d724fd4abb88af0c2214dc2ef87cb244a2a5c20e83c086fb10941be84cf207e1ae40919577115e14dca3e4425884a54f4976853702a233a418843f39ca6395c35c83f3115e4fd4abb8e610bbe184429b87cb152e1eec2f0841d0faa3972165c2cb01421aaa35bcce51cbd0f86050850d07c2067a355d8491ca11aa614b96208d4f0a3cba182bb0e2a18aca76832f050a454a165d02b0596028432f86a70142339472f80a10a1a39541578165115e0fec2f08e271cba5be41f046a79c9e406cba1816507f63d4a32fc2471dbd0b2e12382cb0cbe11a2349cecf2595197e3a58edf204e40ac81986b9168a4fd4a5d88af0a4a40d430886f10bbe3d5433d950700aa252c2f0903102465da436b8d528cab0a3c44c450f8afa143a319c6f70cbd189e8a393bc8b771c7cbad4247848e5bac234424788d25f4c123429f92a65a52123d02d204e091c2dd86270caa0a7c2344247a05a409c2dd86270caa40a43198fb520661be412346338d7a18ca313d02d0b7611a432a86930c4d1a5ec0594f91bf5086624a85132dda236410c800e8cbf0b7ca90429f853e1a9c37886f9209a1a5c32f46a782e240cc81585130fa6235c80b914b2c56520c26c9452853f0a7c7da86552066160c028849500fe1d2c8158d030c0a144ca9087d32062236446b82d7202e141c449914b118a0b0c33694832aaa55340be863b0a9605e41ac97630dde2c14aff93368d3b043416c91c912291a5e4f5985720b9091e123851311b2235c8fa914b118a520c8a795552a9a05f416c877b205640cc67e87bd25361a8c0b680bd16de27ec2a69030847b0a9c11e4693803213f4a0686930d2e40b234cc02f02da02f4091972f0d564faa34bc01909fa503433d86fd0f2e235c8a593e9290613840be94fc8d270e3c7ad8f5f2d4e236445d865f894a14dc32ec12316ed19561c78f548c9f1be415587bd154118e6382980c8c67160c81490332086057437c87bd0a26236446b924d23ea16bc2d697e30d45189e7da86052062183633d86fd301918160cb81f28b770e3c2dd45cd90b64c9a2ddcf55206a40b45879026828300649dd84fd22ca0504a014469814239421f3c0a11ca250d4819438f81424c52051c7b113b1028681680a3071e0f9c05084690b761c2402585cd0ba70acc1859761039d17360508ede8b773b7c2dbc1bb2055108e97e92648143028c234838f205a108c05045a7809612542d340a18e1202847aa45a791ae0cf4237c8d709222314a6e40a18d7a11bcb5380a1206111be03f804b092a235c19e846e8143141c02585110bbe60343f184eb0bb2174c0be854b014245fca9f446f9a021242211c0a308d21c241f3838f205a0bbc23784230b2f1e04c1344e9a616004428587091116025c26d957288df1d2c237870909d240aa2b5d5050fa913a6177874b22ea1864a5088b904d6231419995db0c761b9c3bf950488df0a84681888a88d30f9c1c7902d08d2012c24a90350de65a5464688d70ef63d5403f833d0935109e463937b11950f9e819846f071e028c816804b0e2a0f9c31484270d7a450c33d82a109d215acc0685a71c6a02340e7882904d6115c9f486df0cc515ae0258eb1039e09ac9e7442781461c541c7902d08d23d5421382a1057e15ac76f93c5278115ae0258eef039e5c6c13592bd26e9109e31487150e96165c69892f887cf028c38a846f071e40b41f386bd0cf6109c15084e90ad660342d385e11c6a067c82545a7915e144462d8c59092113a69ef863b2bb6231c464882b11b6023428896f91c69109e33d86bd0e2a109c2b58a250b4e18442538d151a22124427445a78cf6) (ReplayFast.packedGroup 6 0x5d523dfd489217d1c862839575246d055623381548ccb02842f394cd11b2235c45d914b118a199404e807f00a26084b848a2d229e5874aaa954d02fa062c12a877b0f761efc8ba80f129fe3aa2332c0a1299a236445d87210cca45d43ed8e7d0e12008405047ef90263ab23edd4cd11b222ec8ba850d1f06204c86a4665a99a236c09988d7118a236445d85e70602199435e8e630fb3012cba295db00ce46742534665a99a236445d85e70a1a19944099070849b014412647a7aa0a4c22390c5e7299a236446b88db1176452c46281330e421e9c03f805130425c24516914f2c3a5554aa6817d031609543bd87bb0f7f39aca7f8e3c8f771254ba284a5067a1ebea10810c8f4f22ec2868139092a3d9c7148f73194a32840259745094a576c03384a701fe14dc29c827116de2ddc3528f408e43533446b88c52296236445d850d027212543cf91750c2a1294390807f00a260848a7961d2aaa553419e89130ef60954a0a88ed0b02247c44987898cee1902390ce3904923e3a332c4951eea38a47b9829f2e8a12947a0810981fe04220dec4a5094e4584bf1881e8147028c0de80a10cca1c823b6c01529611c86a1a954f1e0d1996a6687150536133c7ca8720837b028c3ca80a1037a1e2438a804b299a235c46d88c50266576c31d806704d6199478341bd8142533446c88bb11ae028c38a87950bce1d2c3b684a50a6e1e9c33d87af037a3834028982127d2141c70f41bd983a1c54177850b27be52a431d86490fa207c44fa80431c3e44f4b82812503791ebe38a81de8f4f0284a6688d9117612943cf861511ae23148a584950a1a1e9c60b8c1b1c46204c706807f00a260848a7961d2aaa5534a0a86cd0b02224a3d3c0a10e2a00823cfd6e729991e5601b94648e43236446b88bb118a129c39084b88f1f141c334878e8ed70b0427447598e2a5fe2307ce17213e092477a43778f0a3c4a084c53716ed03be322860e8147028c08480a10eb203bca1a8f0681df133ca1a86fd0cf61d2c07783771f0e1dac689909e8ed701443a581630ed64384b0a8699a8c21a64a2f476b9b321daa3c7c5072ae645ac21246c582c622a4b5146998a965d1a1bbc5e70e96133c37e867b01de00bc27e8083286a048c689878f0f3e058c3d38b130f2a1ebc278816d017a1a644b893eb01da0ddc27086c48f5f1d2c7fe8ce10ed51e9e3a59435099e1bf433d80ef1ef51dae27e80830cf61daa3cfcd1321591e5e29b945e8f2b014403f85e7092a160c57294291bde06040598009106e20ec926886d141a219cbaa82a103ca14dc18994508f1f179c33d8d471ed642040b18b130ed642123acc7590f1e494c3c2ce1904923bda128c5830d4a5d542d686770eba149c4714249a99a532c8b0410981460424a1a8f07286a028412490a10bce50d48b690c0849350d446b88e110d242842f3914b099e50d43c2824904a11e1601784fd00aa500cb62807302a203fc0f48467215909461288fa08213028c0508785299a04243c7d2531e251e269298e188213236c099878922c2386471184c302111e269298ef68f0b02843acd4cd2762428483388db0266458473a40a38142028c3ac86fd299a236445d84a7099e18442f392cd0086198431d81f08ee3129c25287610a724e7a1f0c74b2e020f82077c50b2ae600bc0774759814602843ac86fd0eda179c3b781df1c291dbea6688db02664584709476d8e8a38423b5c50707ee10923acc0a11a2613f4041867b0dfa1d6484f85e7299a058c46c924d1176129c25286110a6e27643d883a92d4616b42bd8583084a141c7f547598dfa344c27e867b0d7a1d642f394cd11b2236c92688bb0266129c25291610c220b7429b89d90f620ea43b585ad0af6160c3658e248ed7058c0ab8e4287532ddc94b83a92cbd1d6637e8d1309fa19ec35e85e7299a236492688bb094e129430882dd13b21ec43a28e671c52058c365857b0b59042637b81088147028405194cd11b222ec25281230a6e235c46284cf259a010c8cd84b68d3b5d0c7bb44698f625a8a16ed4cd11ae23148a58051304228b48a795550d3a5532084c7111559028e05094cd11b222ec25384a50c2204243ab8e710de214dca6688e110d2236492685e7092a1bdc7118d131d26058c23381e901fe2ddc72685830d4a16b433680a284db012cba295db00ce040c30082532f2e1bdc9ec41098142533446c88bb094a129c23487570a7214ec7098615299a238443488df110a23644518e711a26179c0848e73185e30ac0b184672bd258d4b0395b103d209cc13682dd01c61edc8ac41098bce31346248e9302c6119caf496352c0e07a4139826d03ee038c42681088eaf02843a2d4cd0e224e22234d4cd11b222ec25285390a7614dc25388e110d2179c24a84691cca39bc7088c27185219d43528d131c7a399c5bb816308ce5892352c081297111a638881de87834a545b342c98a0e3edca5487e90fd647ac01442478dfa133cba7944f25060fdcae186a50051028681680a107821c241648469098e0a6c12386310cd5197e283808d115e20a42ef95c4848f02841e082c908d2197c12387448ea701f43a947458e9600d438484c705365c4c8cf87448ea7128cb4986892a311d16a1a89ff0e12131c14d9743006a4d6c2a381232356135400e805700b248ac06d8151012220a48a58f55229e))) (q (ReplayFast.packedGroup 6 0x4cc46c924d0bce13ecb4c825121b614dcbaa8fd684a312547f88b7121f905fe0aa817f0141060e3de869b100105feb4d89250a1a1a140bf84952c5a5a640c18b711fe2302c7f24183a1ca302c87e417f924a04e20aac5d50142179c0aa85092d361d2c8c38dd72aa23a620aac495014214340aa84fd09f614446e88dd52226236446b8813173e49344628c8d2a7e18f4b4c8fff02ae09420aad69b0b660284286836f1ba237548898813299a438c5cf88d911ae2384646924d118a21a431f953f2c5a5a644e890b51ffe49dc0aa975502fe060c3d7436f892a0b1c1b7862b0a2e1bc435a866d299a236446b86a5118a54fc2a586990bda4f4234cd0010dee3f9228bc62b0a12021424a851711b2183c36b8fd68c1f4934a0081510d4a160c30745d58b66084c050850d0baa13f412485e704d9175605085e70a1a5d0c28485b3010a084c050851111b2493413682490c561a6436b85d48d3350040a884d10c1f19b45c087b10b59175624a86a51c7d09b628888db0266235c46288d9117607d425284a70a7609b22e5c2cf17a9122624485c18ab20ba22b1c3010fb112a6a1a8f2a887b097479f4421912e3a62126cb0f0cde1bccb4a88df12721b4c86b96d304990c5e21096ec84bb204c09c4249ae861fbc09c40c18dee09d4af440a38142097405180c1049212a477885cb0baa170442d874b062e384c78688790ac50c5e42d870918ce384c14d843d062e0bb43a445d580a258ec76545cb859e299478186f924e512a605080a30182097412484a90b9617022e7cf1104363c322e5c85b1c260144b1d8ecb0bce3c44af988d923ea17542b1c27d1e09110637c84408953028c0608ef0862f00d48cf84c309e212a418b413f8d3204fa1bbd385240a0c5e28386e90c9a19243f5944f0aea172c2bc427d824602f40b7922a84bb028c0608eb52e8602842f382490146030412e8e0d1d6653342b188d7062e3aea12ec0a10492028c060827d04ba17241bb8e13299a235c46295db0c7648d426d942c86ef179c1bb45c98df2130c16ec7051559097612e82dd1c22158c70c42dd8d7a179ca6688d911ae236c45d88c502660b742e0c5631e0d0b763ec8ef684fb143413e82dd10263c4216ec5e705ba0dde70a94cd11ae0c5eba288c501fe130ca9f854723350b76605860f0bce559446b84c30ede12547808b710cde2674764941f2c063bf213ec50d04fa204c78085631e5509f6286813906ed0976286830102721e12124c0a301823c3a086c86711ba5332060c79705ba0284124874b04ba0304086878904fa0c5c856887905620f0c379802f21420a6c6b790bd2182133c57182ed284d0f0e3de85e7241a236492691f515490c5e46a90a084fb02842e0825c821b0144b1d85e700c25334c1e982111b2235c0be924d118a553418b83c30536235483291bd021a23b4267887704fa29a21e1d4ff20f50c5ebe98fc28183014405085e7005e1d2ca7286f918165594be888d72296520c8a7817d05ae0c5c3c485c9217a42b40b887a113f635bc86083c3003a009c060929113025afa2e4c0a10b830144b1d8fd686d71564bb1431780a258ec1b58fc084bb097418b97431ef6158e30c879e862f5d0cbe98f6684bb22b415387d3062e17247bd85e72aca238443488d923ea235c60586f9005e1d2c02a85cf0afa179cc0197c7136e26acb1987f50ac603fc2b489c9134e26842e0825c8b9f43046b790ad277654e40b680bd2a862e5a2e4d0bd28d23dea18bc8ad0fa60c5c4298fd6862f1f4c15385e72aca238443488df110a236442c88d718161be424a8fd702ae4704352866d0b9213547bd8071805e015493f923d05ae05f418b807103c517260178f7b0b9202540bc90b28b93020c02a85092bf610940be85c90b9e4c9c3768abe915b5d0c7b24853892a179cab288d90afa235c46788591816055c8e081852d5e329a16ec2dd0f2f5bac124478991621e2216ec0a10f2e214c12482dd115a22c4be990e291ab0af40b88a2a90835c24516817d108122c602885e70f3e5334c1e81f13042236446b81871176452c46284a5229e5534bb7967c915b42fc3c4d20d11ae452cb0e914f118a0144be8807f0bce12543cf81f112f2553430a833d0ef60954489941511da160448f878929a90b7605090bf29ca1e7ca6688d905ba52aa454c0510bce60f4c10970902fa449ca7f901490a701442f3983d30425c240be88528a87150c451d2f325f91e5e3cb8248913f5f4c7c74897ae863e7a3cbd7431f051996ba18f7286eb11e4be54249814219942f3824906ea398c73e8e75112e22643cb95f311b247d42ea8e728f2f2264050874b1ce6058c0288e7f1862020c26198292b7a1e5c73d489982e24d1244bc0512c7638fa43cd7ff10eb517496e4375a9a6536c42d8fc102da02f41ba485ba99a235c8a5914f118a576c12a877b2a7e236c09988d9249a534c0c3818b00a2608403f85e7092a55c4a03833d04ee0734a1548539f9e53fc84c48419ffe53fc88742498142199412494891ce9175615885d4900f0bbc2cb48018f7a490a3fbc77b0efa12d2124c04b299a235c46d88e1118a04cc43495db0c761fdc124806704d652242f3850d214220044098f7a900343047bd870905de494491a93cb066605f426d84612c62268c0f247fd82da02f4a3585b68fef522483347db8a6e) (q (ReplayFast.packedGroup 6 0x55c2c186a50b5a1a3425342519ef209447a14311814203c4a6683110bce1af41098c0b078f236c09988d7118a236445d8e710fb24282188c6850a1a476c16dd0ad02723de2136c6f101bd083e16d961081e35a6caf580a1041e084c13680f0850b1634925426d852e57ac02894cd145a5c2446b817d229623148a7955505ae18ec1248fde849b0a5c15c8709065d0926a7e82512e5e138427591810ddd03c6028809d304209240788ea88493179c13682488437162c3418424841f5a6c10780a10e96179c35e82132bd63e7ca6688d9249a4b9471c8297049a42d410d889e849b05e41ac82512e92608c3ed8f5084370a5ca6688e110d2235c46288d9249a332c6648cc50bce12540b1927708ce05f40f480ff01c6133c702876d0086015c02c81f1096e086c7a886a50b065d540c286070b5a1edca0a421b82da5cbcbb28b37089a0e42107d69b0e9657ac0aa8183857213a20aac50d027242fa084c0a301421d2c0aa820f0212060c75a85e71e225394af988d911ae49348a5914f05ae086c781828f008218c426384b10a6e46f478282b71a3d086ea728f030bce57cc46b914b290605f48a786f300a258ec24a8e130b9e3b2c64686d112ba5cdc78291810f7a2afc56687fb15a1060e75a81830bce57cc46b914b290605f403f88d916ca15ec028963b1d965e442f395f311ae452cb0e86f30cde237c49c86d300fe23645b28581118a4934470849500a2086c78381f12a9a18f478291bd102e50520c1c0512c76179c03f8c95193632647958edb299a60f40f8982111b2235c0be818703163cf401e80bd249a22ec8a588c52e6e16348a7954d2f2209542a587bb1e42388c8de8801052e14dc2c08535282a133c091925d0bfe5824ab483c70e9d04460c185d123790426050969b021201fc02885e72c760444af988d911ae2d948a5857b290605f412694fd1fad09362f395f311ae452ca41817d229e0b5c03f88d916ca15ec02894e52c7609341428297007253f42548fd2850b53f471f41118212533446b914b229e0b5c2f3983d02fa0144c10963b02220a5c01c8285062212a615c936d065e27cc32c865486233fbca7f90f6850b0144b1d8111181642dc1288fe0822301440888e9b2002534cc10817d29fe4442088c5e700a201fca6681f1307a608446c88d70ef605f40c3818b1176452c462914f2a9a09543dd8e4d29fe3aaa084c4950e963e145b88109052e044415c8b191e8504460888f7684a305b41618310822312545b88c0b1ef20b0c0bc962d2f465d245828cab1e861364088820d03c751ac1c841098de619bc2f395f311be24e436988db0266235c46288d91176493424a8b7104a23dec379866f0bce57cc46f89390da6238443488db0266235c46288d91176493424a8b710bce0a14712816d19e61364a7e817d05fe38bc0b191bd0212078a17fc2910d2d0a162f3804b094a019429b80ff21b62ddc64e8f4728f62002128c5e704a2302c4008f871c5a32b4a3d425184a2476c7c842518072476c71797831e8d083e0aa80a304a212a4051815504a23c3c051815504a20284315828505fe0a5c78885d505761c5410745d5a9ca3c0a17fc0510bce18ac10984950baa539410d860f05761c5414894ed065e00f42278a8305fd183e70a826d1e2517560288f2b1c46608413642859d761d14c248e0c841f596c142820f0c965fba128d69b04a202848c385d5092a533446b914b118a3e0c03f80512e1228b4c10914f2aaa40440be86cd28aa53f2128c2510142461c2ea80f12fa6179c7c194e5307a5c24c078fec81e3179c71c983d02fa53fc07845d591523ec2128c5b30426028402585e704da461c124c8411f3d055605180a102aa092412895df0dad0946051815504920944254d1f71e1d10f679f84a91c45094605181550492094428680a302aa09242ea843d1e511756051815504921d5c783425d84da3c9a124c0a104925a6c342850d0c1e175412e927d1ce9183e34285e70a1a533446c924d0c1e1bcc12e90bd25ba5d14b0680ff04d65e8c856460fa99a236c09988d7118a236445d86850bce084c86085638a1a158c09c4249ad36028434d860f0a1a461c124927d1d31183e286860f04ba42fa307c0a1299a236492685e70426125416394010c560544307876f2d461ec438895d48edf09b40b68ffc8d37143434d91870492444a34dc5e70426533446c88d711b622ec46281330d360c043ec918722251a6e28687490c561a6a3a4c13922251a6ea6688d90bce1254a00860f02da1d14800417f91b2235c34d88da82ab02840bf80a302aa3c4424a8b710a1a00347818c0b1e0a580c76546d78d0a143436b825d1e0d1b5e2f382130a1a3caca6681392e86236446b88db0602388c34dc8bb118a04cc3ec417f82fe0dbeaef80a282ff0284051815502fe028c0aa8251aed6384a0bfc5e70b66084c1368f0682ab02840aa817f09f609441b786998a1a204c2ead7431cfd0dbe342850d0272142424a836f16e2145ca348e748a2f1d2c7228ce12aa10dbe284874b1d36376caa8425182fe13ec0aa86850426028428685e7299a236446b88db249a22ec462813304a2302c400858306de204c3ec969920010dbe09c96991fc9094627d821304a2533446d813311ae231446c88bb0bce143418088130fb24f2c87e42518d0a143409c94cd11b6) (ReplayFast.packedGroup 6 0x2314aaa863b2296520c0be805102e600dc8338d6f0d024d0485e93bd1fae047c05e931d261a4fe42a097fa823b522408e836e87c338b409c8e80878f141c2f787050fc61f545739815243d0dbe342850d214204e47bb411da9121a14286811d05b50c6eb05930685b738ac09c8e74823b1be4a4480f10d7a022401081cb1922086c83380890042072c07886bd0df2086c28988d9006e05cca448a6723ea493437c868502e614346b78f7b023a2dd4bef9533217a49e42c383550bc20b6c06c853702a9086e28988d7118a54fc64688db026656dcb0680e504f2105a08ec50702e600dc6b78f7b2fbe06b408e417fadfe5a9a0aac7bd302e4a6a084c507043503c6044802102fe05540788d6509fa4352078c15502fe04240788eac82ab05fc0848089004205cc0aa8099049b4bd473e4155811200841268d6509fa52240bf815506362c3c854431b9aca13f47c1415589fa0552126d48902fe042428680f11d323a1c09c8b0f1c7105fe1268089004205fc0849830849b05fc3428109011200840b980370a1a5224533824d0272463474d8ddb09aa4ab4a39829d05162a62126c17f1f0a09348554251b0ae25b487b424d811200840b9817f02121be428988df11ae22148a5948302fa39fc08d8a2b03f20a84230831b04d651e20bfc089004205cc01b948902fe5c8c9e580930542093449788df2d29093633786f330021a7c3de90650c3242b20bfc10929121bcc3428089004205cc01b850d092a5a5414f88df110a083c0bf813d027239140498fe5255a4d44150939a841f072c17e417fa91205fc1078f8721ae3d9a107cf7b0fa63d920bfcf772d2a23648fa8495053e1bcc8cc8e2b052e0942084c089004205cc01b804b021252240bf972301260a84107824d218241c430c91752b3222f407f88db0a225a9c2ef81fb035a434a126c173039636448608f85049a45d423788bb0623144412ec5df25e10936b919070841f022401086f32e8252f20bfd489021203c4286817f041e04e4860420f81e20424a44817f041e42aa124c04b0a265484b76953d07ea235cbf1983c841f1be47c2820f218105fe044802102e600dc28684950de605fc09e813901260a84a5e829f0f7a3f947f88c910b0e419a0bfd69511b604cc46c88bb009602240108173039600dc24a829f023e0bf40bf8f452d3e3e1a0bfc495053e5a5446d813311b222ec8fa866f0de6012c01b8c91253605fca3f960d017a09ac7a097a31e8d05fe7b58f492e763e42084c0f1011200840b98069291204240bf813d02aa4f2c85a89571fbe43440ae85e10bf6294a0bfc089004205cc0e5803702fe0924b918f8320de36346c4811f093614442ef94e08493012c24a90e31b52369c7c7807f093e144c3788b43103e22e4adb947f00ce129425380b304d60e7c29d86110cc6093c2ae417f8dee56b446b88db229604cc8a29161081a3e7a084d0d501e302244ca802181e202840518109004205fa120c2c52de905fea66817f11ae452cb0e97ff118a0a5c2f3954d099e01e45548a690ad22abcc368aa682ff5d0c75a410d8dfa0a5cb6f40f18142533446b80f10146084c0848021021a18c402084c3095e135426d870527d1043602885e7021a58ec0bf8e0f299a60f4c1088d702fa387cb9b88c50a0e163425b9791168d05fe028807f0bce5334a69982111b2235c0be8187031622ec8a588c5229e54fcaed82550a961df43dd8ed11e4e163428385dd00e25cda086c051021a3884b8498210cf61bf47078e1f048213c2086c0510bce1af4a6692e53042235c794825d0cf61bf4b2e40f18142533405080a302120084078836f11b604cc46b88c511b222ec2f386bd042604347068ebb0fb256dc60584a901fe3ae4b9d8eae821b236c09988d7118a23641098e130d0a22ec2f386bd0ac63c1a078c0a302120084050874b01e231547068ec30e8a19ec37e8ebb1b724ea43d886350a6e53040b18eb881e3235c46280a10146042401086bd04261d2c07883cd1c42324caed92e50c763ca491a803d233d03c605195df01460424010850d01e204e479440f1814604240108e130212028c01080a10a16235c46295db0c762b843e886fd0cf6478410995730c562dd446785e70e965e8414a824b07c2016c12e912b015501c6bc89180804302840bf810d2d3605fc38480a101e201c41208cf302da0144b1d8fd7004238fa120c4db09aa2cb4a66417f814203c4038817f00a258ec12097152ffe520c0be90a729fe3f4a120c0512c76179c37c8c0b2aca235c8a588c5229e520c16b817d00a25f4414b874b2a9a55542a5863b2ec609247ea8cd71fba0b0c1ac81792c5a141caff8b0509b64cdc377417fad365334028807f0bce1af410988d911ae22ec8a588c52ffe453cb0e948303160f1c60582d9048205fca9f4241a3b639ca0bfc77d0f76476c856407181421d2c038817f021b249426d84d526da054414782b90bce00e4384824d066a55cc2308241261e03fc08681e88483007c02b8727048105feb4d818304261af418085e71ef638ac0bf94cc80e35a6c05080f1062201c437c869c80e30a5ca6684e92142236492685e70d0a1254605851702ae160c35285ad0d223dec470886911be221428580708a2f3dec030850d0a16145cbab82da89d35d0c7bb974318160944254d4cd11b222ec92685e7092a)))) (q (q (ReplayFast.packedGroup 6 0x3a6028807f0d7a12541a2873102a2022cb26937525da5044414882d0ef6094c8a588c5067a04cc8ae953f00ca111c18480e910491cc61a286bd0e611d5e18493b88e630144a7d80a108ae1cc4b5385110bbe4bc4415953b011617540b2881f213e019424295d28e6353ec028807f092a236446b88db0b4e20ac8a5833d026634fcaa94457a9f60284028845709221c9c28885df25e220aca9d808d0baa0c3cc0f472791b2236c4158133011a0c3c0334491ad4e178446b88af22960c148ae4457ac1a144ca5d88d7060655aa1a2c25d0d7a026405181cb068a3c6c7798c6918da1244b53860d1e310d1612e80990d7a028c0e581911dee0d1437884568323014403f84952ef609d42d38821103e53ccb53914b118a17548ae95db2a7e064435282d90c0e082432087312446248222bc0991dfe19ec20ece9122850d1605181cb00fe1af404c85130b4e3bfc77b86fd06890976028825d02a2115c393841d1cca546c414882b2822452c46c817d22ba1d4c38282d71d0a1d166a984eb1825107612e84570e4e054434282ad0df2024441588d92aca179c05080990e0a29ec16a841d08524772393c0990146385437c81751c2a3844153868505aa49ca22bc15100a21c9c045964d26ea4bb49109411105220ac135863b0de2231422b88d92a9a14443f185b92eb64382393c0a308861c9a12ec6971cea1c9c83a808d197222bc415825d01411c9e04c8ef719223c4a377c2ad0daf1be4b5e469b8132384a34bc6790d1b072ca7d80208cf3110c05046599d2e5e3c84246558fd61baa31ed36724b64cf40d7911e8c6b15f42f096232a31189eb5380f68c1f4bd473a45dd82d24d122ead14b118a158a2e7c4912d4d06560ca95808b0f27547c74581a4f2576228bc5e7014108268a588c5229e555416c86070c82247433c420787765ad20cac051010212548ba88b9229623144079483229e55541048207032a145a2b4d6a70ac5086e37c821a8ac7520c8a795552a9a111c12a80e9033a5434430455d810212548ba95811172452c462888f2906453caaa8671032a095428bd13510fa1902278c8b9118a576c02588c3104e019c12980652a7e03944f28b432a1d12a641b88c711b23f14289449f80a2189a0ded4f1014104769c496a6822b1bdc9df40d581aa1442078d78d294503564f281bc8133022401080991aca13f4551811d217e022401080991aca13f426d84d5023604740788173006e5d0c06a849f022a1bc4b19801d01ae14dca9e449f999601a42ef820303f6114424f4115ae86332c0348b1f099e010c08a81f10c76478206ac11b00d2035446b85130a221bc42ef957301be080c229849f899e045204cc08900420474034849f01e21c248c684db09aa55cc4598aa302e60264b9186bd039612a474c8dd51ba23e7c84384912d4e603488744a98112008408e8069093e03c4384918d09b61354ab988b302e60264180803709523e0c025849500fe4fa440f88b911ae0194ab884a528fe129c288839f0ec202cc2ef824f001e4bc2254c08900420474034849f01e21c248c684db09aa55cc4598173013238e4254980d1d5112a60b99547006e18140f98e4b02fa02f4904449f893e03c4044802102e612a4278867b0dfa145c2ae88d72d4e183473d455da2964fa4a4184e10a0e05f49868e7b0c0a38fa28bc089004203c4af5811d0d7a072c27485170a225a9c85389e5094a129cbf1881f22c241b228bc60d01e113c6254849f023a03c404480211cfa1af40b981cb006e13a428896a70bbe13c487a811f13ca129429b85732eb2035a278c1cb0d7a13a428885df0a261bc4028806902e600dc4f58721094a129c30897e3103e51fcab880bb04d65e848fc87d489d301fc46c88d70b4e22ec8a588c5081a1294253914f2aaa14ec58044a9893e03c40448021039612a4af586fd09d239d433d86bd09e25a9c20b44f180fe169c83344e9a76212a608e87be893f047403480f10d7a022401081730a1a127c8c6954709aa136426d81390952144c28896a70de2177c7d7929f27ba4da43f1963d15ce1caa254cf8f1c725e2c3789388893f047404480211546265485f446f9f1e38e48b08f7286df141c3c7864528e904760448021023a4bd41b740d5823603521b7c36f011200840b9811d14563594078803709b6135408d849f0952235c06ad14b118a4fa4a41914f2aaa58cc0be82d70c76007402b805903f21bbc6ab80d486df0dbc044802108de0472254c5110bbe552224fc11b099e2bfa237c6850a1a04e47bb87d32f3a3d921b7c089004204740788aa302e60e4c7bd8d6f053b4fdc14e92ac823b03c40448021023a1c24b91918d1546135426d836f231a136c26a8aa302e65c8c24a93e91172235c28985112d4e105c8ba8e63086b177c03f84a5094e4bc42ca86871125105ec0690bc86df0c0426087092ae622cc7bd98591eca3e04b7d9174823b047401b8089004205cca448a6701e20dbc73890a101e21af404480210396105c028807f1ac2357485385e12d4e07cc0f895bb0b4e066c07184350491105e078808900421c14c0684db23190fd624287d486df014401b86f92a420b641b78e750a26235c46295550ef618ecaa6914b290605f446c88bb00fe125461593411cf61814b0c854d1c7e2dbc08f975f26390dbe0e586bd0df2086c648851311ae) (q (ReplayFast.packedGroup 6 0x2314abb93f50ec24884203915e88df1d940749221054a14941af93ff105a04cc23788a527ea186c30a95770a6e22bc41588d9105223148a493c9032201f424a85a32d4e1654447866d00a60a94a5d86f127924884034813b827612d63c38e7a8277307c71b811f0a0e0fdc3f187d52922251cb1e8ae709161caa029c5390a6e3134755811f29e25244726854b096e12d40018053027619043cd9334894718ec32484b524f24c0a1b2c1391ee50d7e0c880e909460d9412b835f0ec9095e9108b2307f6095c182914f2296235c6c0435f81d2064425192210aea1bc409484cf06be144446c88bb1a9212921afc4cf025219946a48129099e177c563806900fa1254b6a84a50b3222e444788c5267655e42a584b7096a014c31d86070c82198448d861f06be1e3444a457581d24884251807d092a4bb4b76953d0ec2072c03085a30b3a5354301861d122e234c42a894f020a1aec09484cf15ad0d960748365115d128e15293ff1056236445785df2aee14dc25143658a2e55dc457853706c9128ea66933b0141095e28988d7229623148a7955505b2095a1b2c5df26750646074922100fa1bdc58795ad168a4bb4b76953d11b2236c152882b02660d9423788a529ee1d8424a840d0a72168c2ce8c29032111be286813908dd0d960748b45054a56b446c882b0dee54f4a178364832319d4a6a40e981d206441a242738bda2dea0c8c76f0321098e44788c52e05064685080e98322098c208827301d2430221ec7c1100909ce0c8826304e610461528b4484e7064413180e904e61044a1a90d48823110c05082a50dad09ce9e48e7e84c7419c0c880e920e21bdc22196f3014106460c8820981323c1a0c8c1910e4a028c07482090132098c37b969703d5098e04c843d1e7e09d48b086290986207cb0688c50de24c5caed42099922028c04c81eba2e6384a0c8c72501d207ac39280a3039603a404c82090132064476284111c19064602886330132064421e41eb81323ad415386f9092a01fc028818f0cde45a441b914b23ea235c34f826322d9063e04c8f10831345849b9953e81d31e1485080e90cbe1e143cb84a30312142c0c780a103d61bf433d95730e96091c85e41eb8b52179c843910f27fe4a0cc09882f0f625c7c7ff418fa47e37346e7829c83135ef405081610afa17943a5850b099e01f435e87052e9e1e7c33d894b2ae6513c83393ff054a4dfc41888292ab21ec4442886f118a233cb4985370f221e842ba880515c21bac2a584610c760b5c0f585c309760c540c4818f0ef21f5c029826b04e625bcb10884b0c225b5a3cfd7bd014242fc2d4d0750dad128e2678cb519663dac9ff82a5106220a4417882b110a233c433917711b21c14ba7879f0df23e7c33d82471f3a17842be85a9014205849c184a30a6e1ec43d0880508c207a43d780ff29521b9c03c84d516a91ebe23082d7089e371418a47a1899e1c14ba787d10fca170ca27919a8b5315f426781290bf616a23cfccb3196a133cb5e9519014210747ce4797a142419c9e48e748f0f142c33d86fd2ae61e1a2d4d33d26ce152c29b85c30b521f443d892808f0f0fdc4a247858cbe1dbe2218765a9f602823a2d53f00ca152cc314731835a1f5434594c508e2122c23d855915dd197e05180e90132197c75d8ef718ee3c4c63d829d1c32458440f8133118a236caed96a70c761a2c793465f868a130c05180990e6201a433f865f0e8a1d9433d86fd25c213e43148db90a8a14fc2578013002e03bc3c78ec1191e1dba3b2c0991c423b0c79d9161035a207c462979b2bb51d1677f8c611d663bf433d86fd25c213e43148db9010a142c2a291cd0f1e005c077465f8986197c3a2467fa86a45cc761465f80d2130c04c87650cf61bf497084f90c52151429f84af002e03bc2be85e10cbe23dc0999161183a19fc3a7476fa7421b2a3b2c0991c4210148b0474581323bfc33d86fd0afa17844fc865e8e63028c04c872519221a6c8b98eb48e4b02647784247899e141c1fb85ed0faa1f8c20e81c5048d11c6382874486ef1bac37487e90c8a0dda12ec17d266503a612e80e908e242822a6c67b0ec90976074825d0a9a11c439293ff1052452ca41817d00a2457416b87050e8a42f2392c0e904ba1534238872500d242148438d470e620284a098fc7010e1634123c6fd0cf6141c2f68c1328ce091a398cd47099e01a420e4725855a1be4b5e80a100a2419c9ff882922962314a41817d0252133c99e854b097618ec9a090bc8dc34d6460945cb8e2e4bf22a6c25d0d7a05fc29ec5e10f0d097612e8344883b04a496c434581323c0a12ec0e904ba02647838209a86a3c3a0bfc5e10afa014403f851102fe236446b924d229623148ae95552a9a0b6410486070a9a1c943c886410b52246c8ef853c84bb028c074825d0df2014404c834509b61a0c7838c6318ce00d4a2243459de20a9c1a282d722ba21fc41e826b110a0c64230841d0faa3c9a20ec7052eb61b84bc343458e0a304c786425d8df2026477882a70e0a178434280990bf6172a074c25d01d20d1474092531d0d0d161a280e904ba107232fc4f90c5236e49f384aa8cb30b54539441d883a014428996a70de21cc49ff82a5105a197c0998ea924a61962398ce6d0c1a39aa20ec8d910564ffc731434581d2097404c8e210132386433d86fd0839) (ReplayFast.packedGroup 6 0x1444b53836506ee325c20b43adac9a457c0ad85d5103d0dde55890fc86cb01f424a93c11056022c2cc88930d861afc8a7917f2bb50a66028807d092a235c2d388c5067a537424d4215816a0c04073809916b907ce05a80d500a208540f98fa31cea33040508161282650447eb817d031a42f42c6979084c717b43ac41f3811a20a48a5914f05ae098c30780a12ffe0c0426081f284c70234414914b229e014430780a12d7a5ffc73a808d1052231486090bd0d8e12ec2f6854b024655e210ad0bf2a3620ac46c860f299a02820f9cd6f15c642f2098d0b50902167c7ef40d5816a04c40f9829924a653ec0508301028e085437880d5042a1bc4180814729f602844ab826306ca436404690b50542120419882eb04a10d960258829105a231409995db2ec2019a10ac04b00fa125428994bb2c1a4bb446b88db042a0544099880f00ca02cc07f922a8533130c92982992a363e0a14cd4fb0142012c414882d118a04cc3a242638096174a0f9c1310986098ca1880b5053207ca195cae30bda1c8214cc16129ee20ac46c882903961a6417797430602051c14c8c3115c50a66ba18e7d0ea639ea144c50905120a6421542e5817e50b426c853484c702d409881f30602051c1318715286a18a497084f9183e14dc9c386b102c253dc2f387b11509098e05a813104c607ca14ec507006a467c261837684c7098c71581610bce309437894f71056236441484c30602051c14d80352e263e0c7c28753233e3e04586942684c70f9c7c141f38142494c0f94251891a4e9a0f9c1f32fe1086638480d483e70c040a3895725ea07cc10c8c3111650866756951b105623644148eab0ea6056cc088e3e83e70f9c73e4131a9f602d4050813103e61c545588fa283e70284307808d10522314aed863b03e64f7c7bd41f38142183c0468829118a54fca5d88af0602130403e90c1027616d485e89571ef504c604c8b5d06021304046882b11b204c47cf89572d4e443a098c30109824e548608f7b1ade22ca074d14b0655039e028807d092a0234a5d92b5039e20a45a1827704de452c462833d229e520caaa844701c61dec17240d585de165c45940b5813203a406a80e701463bcc0f98eb7013204c410c84a31c2a1bc4028807f0d0a072c6368c69092a4e240ef96a71e3213c430684a5094e3c7429d85390b46165430a84a91686224c42c94f1103e19dc76680672b6e241405a8277109e041a10cc0990a2654f4bda88d70a6e385446284cf02525534b6e854b1d9a15c430285ef1e3107ce07480d501ce026477980a32f7a3854bda86f101325ef470a804b0262072c6368c691abe2ac49c4909f03be5a9c78c87871e3a53c4766873f0102160c09d881f114222e403384a5094e09dc10f853b0a72168430a8191843a062620083ff07720ed4c03413b892a098a098c0990a1a3c6c09c958122ea3adc378844130ae27ac78c40e781aa03a407381310d0a06247b383fb29f604ec0b280a10de22ac484f418982621a1406a80e71a7634fc0748d5f29f60284bde8e650a425a9c83d878729e241fc7e1953b287a20b433b88bd0ee104eea7d80a125da0eb4a9e815b1cca14dcb6e8fc28263039c07480d50a1a41f409c8f6720c61492073c0e901aa04ec4528765039604c407385250de20a841578191213d04c607480d5027604c40f982af213e06243788ab083e7023441688bd094e186c30a8189011a20a446291492aee14dc45786f1114a01f46af8495033a38b42d185e10b2a3a14447811f0f0e5244029854b10890676046882d117a129c3088829118a4f1c9a995da831352ecb76821d2c1a39c2098c0e9031204c43c480a0826304c40c44191952e1f2c30896ef2e3a129c18b88b904a219ec9f44131894603a2073c3fb0a4a014403e84952dda144ca9e82190c2a186c46b8529229623148a794832aaa0954073844702621dec421881112461ce442f89150b0a06720c4c0d50d3904ee074881501aa128404c850d0b0e230429240d581aa064439240d581d2064420383650de20a7406a80a3013204ec20c8e230c1a387c2fd860503e6383c0be8167253904ee23787d300d217ec2d484a50a6e04ec0c4850725061f8c39087c10f8e2b847db91e88313026470f8189023e4c0a09dc7d300d202642f096a703be235c60e8e0d118a233c08f813a8b531f4c0348099118622f441388db22c25a9c70687871c3d11be04c8e2322c20624410854b1176129429b811f2a4d03563e980990a1a388412b938901a90a761b286f1080e03a43e98191014611bc14e84a3825217ec9eb937d2af10a763e98069013216a414e88d91176128a14ec0990a22177c09484cf158e0a74b5382471d8116a6762923f1e7a178426785fb155111be05180e90132143479f825708de128ea1784a488df0264c2b89eb1e750d960c88365013203a420387d32f16384a09dc50b0dfa19eca93813b1296152c2f0857d0946170c3e88ae086cb03a40c883650145101e04c81910dee5a5c70980e90322028c37b8365a85e54f21afc0991d69095e09c8ec2832303a40c8846f06be095c292435f81d206441af846f0a1a48841b2840705520a84a7d80a10b521bc455890648b534884b76978b0c222a5c7334407a44201a4046882b11b2101c7378e292d4e39aca6685758f0e0282203c08d1056236441681331052))) (q (ReplayFast.packedGroup 6 0x2640c486850322026475d81151d6d065601a81950d4e1a6a0cac09906be01440c8c6331e0506268fb8034826f0054ad4411d81323c440508137023a00d4b09862b00961a141098099092a06240fa86f10dee31a46368f1929e23b3404085830276207c45c8067094a129c135853b0a72198c33a863b1126139a08ec1370d0a06240c886f10239064601a82130819062601a91f7041104de050869b0ca600d209ac60d1e1904c641b88c711b26152073c5fb29c1038637f95ca816b067c21040a3826e520a01ac099014600d477840a381ce00d405180b50262065409a80e103561c5434285b30096072c18080990c1a2ac45c49389192a326479081df0f62144c26f84f10c2a186c25285390b465f8c40f88a129e2019c76d8277043a087c0c440e1839606440258317042a019c10b826f04ee1844025821500ce09acadb807f013212546a5863b2bb6231c465800f107e205c070914f020e0b8c4268c65237d064609a871500960c0426081cb0132255c62a8c4f18a61234bc38ab117124e243ef8eb90f621f1c28994f11f6e3abc3a780810b0605742ff813b103e228445c8067094a129c13b821f0ec214e40c8413583960c0404c824d035604d4c2c8f3e83570c0426080990355093604c8432802718a427c84c3095e005c00992e10a8a19ec077878f1b7106560ca8131006a028c05a809930b23c420cac1950262039c05a8035014608240258215098617bc03280ff158e1c7c24697870fbe094210ac81f02662d0ca924195826202d401a80a30132065418084c10357255cc2c8ec4832b04c407380b5006a028c04c8195060213044ab92531d75065604c83010982255c75d8ec30de63234b06863b04d616ea098c03501ce06ac1268215026104d610a91751172452c46294830ac6157409a8194842b01fc025849530ae129c4ee914b118a0cf410a914f2906576ca9f8511033606643bd82550b7a236446d889302661b34033891504ee21aa126c1ab006a028c04c824d08863c9a128c4c306021304032829d00cd093607380b5006a028c0e5824d04a2130c14c96a6853b03fc135936728864f3a14cc07f0096072c180849511ae236c8a588c5067a0854099914f2906576cadd8067091a17ec1d08bea84a3026463c8c750b9d09360fc8b4313b908568a588c509ae520a0fcc07f092a323428988d7229623148a794832a7e1b342dc85bd29a906ae073804b006a028c0e580b5013206ac0fc824d042a5a9c2f088d911ae236c0f897451176231409984a72a7e019c493854f0835093612890d701323cecb5385e111b2235cba288bb118a03fc9a641f98096026476096a70bc2236446d81f1117604cc31d9175094e019c761861104d61c5433141ab806a028c05a809903f20d7c12683010982323c45981aa849b026412887150499094635e81ab8e2a12342fd8251035649620fcc03501323c3c05a8035014602640fc871f06be0a6410ac3010982085214cc099049b123418084c10bf660244598f2b098617845544215991e22cc79e41f981ce012c01a80a3039602d418084950de65a54646960d11be235c46d826b12722314099953f00ca039438f848d136e0ccc54f833d05ae27dc21f92e883e70c0426089568263026478640e7816a00d4051809925ea384a01ac0b5060200d40dd813103e607e4a7b8131006a02d418081bb03e607e4045819f0142039c4528151009654ec10a96a70bc214843bd81f0842b0c041ef80a112ae53d47e685df023e53ba073c0b5006a067c09881f3060206ec04e83df01ce35646aa829883f320a441688c5026622f4aed915f2b6e12942538253073e18043b093d883e71d9409880b5006a339418083df033e07cca9d808b1c7a05440b281f8826353ec01a80a1042a012c21384b70efa093486c80b5006a067c0dd830107be255c0988715114a2ac485982998bc217f2098c1bb023e54ec098424d884e012c25b877d00fa1254414882d10560cf409988bd11b2129439984a6842b02d401a819f19ca0c041ef81f3011643640a8953b1c7e07e60d09875023e4f4c0fc84e1090211dc2438c35153107ce18083df1056236428885130de2177c4ab848d17126024405879d1166540492c41e9ae2e094201ad4fb006907460b0813f80a204fa01ac6790069039e7b98957213103562f088ae806b419c05a830103e60354261803503a2028407382b3055e0a6428996a70a220d9437d848d075a24ec4a0827712a2206c8f8836317d900d60f984c3016a0c040a380d5042a0a8415982af049a02840b085e729ee3094414882f0de2452c433914f05ae00d414e8e7c806b0c040a39435053600d485a9713065a1184239847d03d203fcab4424d8602051c97a824d053b30c497c421583e603541da92532d7a1bc4046882922965ffc8a782d7016a0c040a3829d06ee085473e429dad7a1bc4046882922965874bff914f05ae01442618301028e0a6cb8983b9053a4344b5e829b0bce0584378807d092a0234414833d118a20ccb10975b0c2218ec35084bb0d121ecc3dc877d0c110ee614d96bd0de20234414914b2ffe520c0be88c50602051c02883b921a60f9c86843b9aeb64cb426197132c4217b431083c90ade1f7c9c243b58cf207ca1bbc32b1cf508561f38e7e83e7035405a830103e6074405080e7055e085438a82990a26) (q (ReplayFast.packedGroup 6 0x35207bc035042619d206ac9571d55014e029802101aa03dc5598245006a05840b2815b01423a2c84f8f911b623fc40ef804b244200f40c493d30bc25a9c85a858f115e1c9c315811f0542583498e826b075d03de02980210a1a064c04592ed105220ac46288d92bb618ec0f58685043a61c43a980f71f0e53ec34580a083d700840c9808b1056236428885df009620b4099806704d620a446295db0c764bb4378805300fa53ecb5380a1041207ac7cf910f0d16444a104c8c52a7e152c37b813b1f0e43842bd921483d710dc01a419380a6035412280210a1a38c47408e8b0552024441588d905b609147408c372d4e56b4a668e970aea3a6a029c0d50042014c0c992210411064e0c9805301aa00840f58165216907ae01088a5004200d410994fb02ca095420681f1213e0c3c2d1938d22bd064e02980d5004209140b28e7280a70084122850d280a4bb437880530d0a488434a819d07c1014e0348021011620ac46c8511105223143fb94052daa1d84122807d006a084c286849529f6093429c96a70b2a02844478193114a014c7168e850f0e19d47444193827238e2029c02125da1bdca02807d092a022c41496d5105623642888595111e180ca7d80a12d4e093403488c522921d841228035114a014c34084b5183e10b471b40d5804200d406a819303d605840509221022b047c08a41eb804203540c986850a1a53ec910808b25da0284415987111b20fd4313419381aa1a1412280210a1a48841f0826104990356128826d004202640b080a1051a07ac887819301a90a364e7803484db0944130c02102a2091401a94fb02b6095405082a1103a230c4138d511c7e095e08f973a83e3012c01081f10ef617f212ad5770b4622ba128c25100421a34050808b25da20ac37888d92d4e2ac42868587221e3e7c37b83f50e91094601080352daa14dca7d97af01410936010808b105223143fb882b11b220b445e8133280a5b5403e804b16d21cca08ac16502b60452124c35902ea55ba122d849006908d6130864a843b1be41568af4843718c41e0420fa81e4512104c165213d07e60b290b683eb0a5c01984cf02524dacab4805908fe0d4459041eb82c2056c05094f11ffd077e0b2815b2f5a42ca098c62b052e6112093d857094d04567f2973b213d01de19584890fa9008603b81cb004100963bc877d0049038616280e080ef01dc093811501420264c2c8f0c80ef026403b81df1d6901de08a81270e1a01dc098807f0096028404c84952d4e555c46b866d22964fa4a4193bd09c205f49998eca83bf049c18084c1006a045405080ad24a21c3424685fb30124c9414692128357123436d832c834f55f43e3878e82ff1fa406f41358bc26092093c17f0132049c03b81150d7a028401a8213092a04d46af8c6f18d231b478981a704921bc42fd938903be5a9c78c8507078e27ac3f187d509d610d40f685d8834f02646378d5f022a1af40508f1b09d219ecb5383c71e3104d604c817f024e01dc08a86bd034e026478781150d7a026410484e92d4e04d20d3c21b1e0d05fe0938035094201048fb86310986175c257853f0a8a0d1426d84d909aa045401a868102fe1be416e417f822a1af4050809900d205fc649874f1e761fa42f7826d046901de08a8035014202646318e1318ce00cc14b8129099e01dc0cac0570323133c09493d7083a447c99e412781323ad409386850132143409c8f07024e04542e48344824f049c08a80350d02028404c80690322315476191f70dfa3aec2fd93892d4e0fc47604191824e00d404c850d2bbe064408a80350a162dd40508099032a5a9c03487871e19065608a86fd0cf655cc03480350d02028446b88c52bb654fc31d854b15c2478493c95270fba23d20c8c2571e51063ebf583b0824f026475a8115006a028404c850d024e1a140f5818e824f045428580a1006a026428680690322063c33d86fd2ae6049c7094191a3ee19fc710418f827231dc63d81271c3106262c893d2829714dc2b8411d8b065ee208ac0991e22028408a814b060213040c4811d0cde1bcc05092f5031e5a540c888d911ae236c45d8133034e06540508099092a0bf414f94f11d5d069e01a8099092a07e4b9c8ebb1d5e56dc25280ff0a6e60120c7c0a125ea00d414880350c62130c379818f0321065604c82fd1d81064604c82fd1c19062608e86f3006a0a440c497430602084c04c849512ae384c646863f1e1a19bc3799619130a3c1cb7686172a6226f20c4c66f0de65a5446c80350c625d0c1488099092a130c4ab899d0312063ebba8c8c8313555c70f414b822a028404c814b0312063c1078eb6831f5a5446b914b0132451475a418981323b0c0288f1b0c663b0a0a5c0990a1a04e47838035031e00d43188041023a5a5446b88c50cde026422084951c2654fc2a5814b053e3b340d084c3095e064426a81891e31052e08e969511ae231404c80351c2654fc2a586310082052c28481ad0311052e04c8035023a384c025969511b604cc0a593e12541052e04c811d0882125401a8e13191a18ec31880410986175c25784d909b65dc4b4a88d923ea19bc220829f233206446478ed721664e140d0816b078a052a0c8c5e1144e58620c7c4c7034d062626185ef2fda12ba08ec0991e1d04560c781150e2a00d415d862b0489045608e81950096) (ReplayFast.packedGroup 6 0x452ca41914f02fa0b5c2cb862909f24b8426184af002a005c0778769270a1e8cbfe415980e600840a0d0bb024f02740cf40c980423f6c01080c91e1503c602881f0819301cc0648021216203c496381272df23dfa093c02117c2008418e902e819303c40108f0b004242c4963807317c203247bf93df2e8618ec010809110522314aed8e7881930084064941320ad03c6039802106021304381867b031e049c785867b00e61c0c18084c1031e0084858815901e1049e0108f0b004242c45f081270281063e2859573116505060108f7e824f05640108ccf048a20bc8bb8127027f18a46dc803f088a0ef2093c15901920274010819f221103c65f0809110523dfc072c0730e0619ecb2e40cd833e3fea064d133275501ce03995eb019102660ae8ed480e70084852867b019213f403980830a0e109437e867b0a0e55cc0108d7b07ed01ce92980c909fa2654b1880730192008468990b10dfa19ec06690cb0042026483590bb0042039473c827522c252844108611249a11a44ec40e5804240ba039c0e5004201cc78b8d13216213f46b2903902c6357c26797431f1604fc12890ee81cb1bf433d80c9010613f46898d6501ca05040b686b7188a25c407685910b1e55d48f589d907521da43a784cf3069039601080e51af60942072d74300423dfc06484fd1aca008468980cd2196008468990b109fa3594093902e819301cc12640bb831a2d8a039c07300424294010925301ca02ec078825d1cf21a1435e80211efe40bc0c98161019103c60108e7901ca02ec35e9253023e0974010906b00421a1431580271efe42c40b282a9289a0326b2696d526424dd205dc0e524a6008405d90bb004235ec0108e79023e1bf433d850b00420324374863b06160aa4858818f20d5034e06988288193012c37e867b0a1655cc01086850d7a0bc4179906b0c56009c85881650552022cb6a9405278e20a441685370a7609ac13888c5026603c47f18b6b2f2e03241aa84bb0722484cbb640d3918a12e2013c2c50492009c33e40bba4a609740728685004202ec1a080d31886347402581ea817702b437e867b0a1655cc0728021017648c48be86e92952117c00e801100b619141c8812503a2070c73c819d055242c40b79540817702b4042802105e641ac73c902f009607ac1aa83590722123c858805b01760aa4233801914e1074602e8011003a142c7db87eb0fd210ac3a7854906ae036a0cac1a1074d039601093c91cf101ce01090a500e60084c24906a80e75d0c9ff88292296084c03986fd0cf600847bf8d7f1af60144a41817d032a35ec6bf8f7f00625da4145826d21960e647ed933301ca1384a2c80d480e75d0c9ff88292296133c018812300e6015c37e80211efe35fc6bd902f229e074416b82c9219509b67db85ef0a0e133c091828b01aa19142bc85770a9215643a792910b1606bc49f42618042429212ac4f91b721adc3d88fab0afa095212ec02121750956a4a85ae84a31bf433d82478a0e55cc123424d80423c2a122d53b1fb50876a9d94f71f6908568a593e92906138412e4209ab063fea0ffc051004250646f7900a83e306042e641eb82c253dcb6a9405066e20b20efc57d0bc6171a0c9c4a7118620cc0c4d4f7072d049e2f18b12822b02fc05e859281ef261c4dc83131331039604380bd00590356b6d86e8816b00f406d95e301e10266151906a80a7524c25340218d2e008201ace71055239ca010c09900a6008401a94fb01aa05440ad80f7016a0adc6a8881f026608548a588c511b615a205ac053013203540a880b5004253ec0508051006a039408a40f78042014c04c80d502ca02d4a7d80a100a2077c6d98daf0bc25a9cadd88d730a6236a072c63308ad0356010808b25da03943ab964c816b0084a7d805100fa12541fd8f9704aa506c8a588c5067a453c3fb80b51b46084409385d4816b0084a7d8035042607c4206830501ed026602982451cea00841fd8165048a098473940538042062405a8053060200d4a7d80a101ca05940ad80991f22095c7a440998042014c180818901ca054406a94fb0142012c05a8035013207ac46d8193026614ac0338065054209ac07f979f0db107ae0ad81510a225a9c2ef81df0902538c0ff81a11ff9064e0298189004253ec050830101ca059406a804b016a00d404c88d911b620ac099808d00ce0a84135819305de48a436c40e58042012c03e80350426022c9768829105a20ac462813311b254fcaed806700ca5a9c129839f01ca09ec438891905f6154439a857f0276190206ac189004253ec05080b500a603540f58165051a3e420f5c021006a022c41482910c562314a0b95da832705440c480b5006a354487e4189816a091473a40b580a600840dd830100fa125405a804b01ee14440f8881711c103de010824d006a084ca7d840d00fa16642d185e1094a22e446188c50276209ca9f95db22be56dc07282532a1d02d60108053037602d40b280f701aa098485a40f78042059412282611c5d0356010805329f60284b098034816b0084a7d80a103760c042608245011620ac46c96a701aa02d44ab8ea881ab008403e8495011620a4b6a882b11b214442ca888f0cda177cb5388c50fee4bb437894050c2214e43b094fb0142091401a88a50576541c07b80d5183e38ec71b972b246617049b440d5ae1e))))) (q (q (q (ReplayFast.packedGroup 6 0x13f4365857b030a19ec2c8858f027a0e3c0e88e9f1d0630fc7468e9508ce1bf48f589d90f62076c362821f2ded0746009813d071e13f4365858f0b22005434280690ed606ac2bd850b0cf61bf4ab991eb13b21ec40e881d304ea076e233850b02c6179c2d688fb11fa2214434831524ee0b5c0be80ae83a743a40b18cee83a31ec487d85e711f214dc1d441cfa302594c94241bd8dfe200a08ac6690b2604543e3852f03b5067601b816d2d0d066e0e983288027004c0c9418f94da29bc1ea8a70827f02340e794bb10520c24c194135802a061473b40e9808a08bc2f08511092256ec46b80e92c21004e00980ef802a41a2072c11f2a9501262468cec808f0574899401383fe004c3428069030a005409f818f01de229407281350bce02840cd827527fe0a949fa96ad039e20c4abb861b0c2a0014023886f114e14e42d185a104460e541b3884d109e22241a680490f0e379a024c0491286118c1db83fc83371e1c8744135802a07fc009813f01ca04d400a90e90eca53c47f3878b2a7503be00981ff027e1a140348015033603bc2f380a124a61e1c88340ef8a16021400a80ef026b0a9445740ef8dfa19ec86e90e909f203bc35b8134833707fc009813f002a03962f080e5115d063e00a8e76827f1a14034867b0e06063c3b240efa7c636e42bd85228027061400a8013027e4ffc41588d9105a22f4099883110de0a943428069030a00540cd8275033a5284252977b2d4e073cb5686110a6e32f47d2800501fe088c1a495b501de10b20cec015030a066c3428069033a06f47cc82551f4906f69ff882d02665dea0ced3ff10562364b53419ba7fe20ac46c882922961a140348c3f1c665a9c74f85070a9a0fdc16b819d1aa504fe34280691d7a320c70d8275027e3b4c10b94f31e5e05f428383f71aa504fe0cd8f2309f21adc797812f880a5dea009c185002a3c240978013114a067c7418f891b3e3f9c0e895c12a75004e0c280151e1204bc0de868500d2097400a868500d219ec381826d04a254ec0ad8583105e45dc09f826f00263e62137d53b1052452c90782d70a9904fe09f910684db1a140348e9f00263a5212ed0dd21d2095637e801284a33fe40099004837b00540de85e104a214440cf88af11b64de47c441bd802a06f2128ce47231e38ca0dec5e12d4e22bc46c82a1105654ec8a18ff8825f0054128812f033e43a4a7d81bc825f22940978015033e3a0c7c48d9f0331094600a925321710936022822e842f065c2f094d88337320463e812f03323cbc2c6931b205a1d44a6941998926011403f85e12d4e536446c88db0332066c45d8133094a129cab8853904ee09bc10b94c8830b5d0c0c2424790ca218c42c914b2ab909160c685e50b8908260019410830b064c00a8f7d0d0a01a41288209251a091400a8185218a42bc05081630bca063493b886711ba1442122c0150412553c8514209802a41a400a8f7d030a5f4c00a81eb03fe133c050868500d21bf433d8247011a20a48a58d0d008647ca0ffc0151e1107c65988fe683d7039478441df805e031a0e8d7091fcd06ae83490af0546428a0acd06902b23c220cec17d014906160c28193802a430a0c2c129099e1a1403485fb158e064402b92cc82b30abc85741418bc2143a09ac15b1fcd039615290a281a704a4aa540cd91b2493409a40c983520daa039c15d1265005e26a84e128161ac200ac017004201cc00a830109821dac7bf4017802a01cc24e8021002e42ec00a8a4d002a13f403982c11536020c38193930ece0c04260867b0c3e1e3c30891fd0191005e4ca801580e6008400a80cd002e0f3475f401780e6005465880cd0042005403982bb2162034c7748163002e183479a40d38cf6005403982bb0c56611c14887030356037a066c073002a502401083cd02b2008403980152812050200bc5e3031a15f402894191076240c2e387d1106e01fc0398703092a19ec50684d501bd00561268015002e008403982bf22860564039870305de0afc18084c10b2e222a00bc021002a005c06680d31052452c072858d28a6520a072c05100e60afc8a18021024e4124117910881a753dc81740cd802a01cc15f9143004242ec33d80730e060c04260818f033d005e039867b0e06005415f9143060213040108017019a034c283957302b20bbc9ef94a90c921fac14495cd0855034e0398703057e450c010815905de142ca5487d1199e034c8248ffb2212178c12281852dc9034e15f821d105a22f46a184a6819b005c039867b0e06005415f830109820874414914b229e0b5c06485970a0e1ba4a5486450fd20cbc32886b30f9a3edc3a740c9a90602ec01081ff20ad005e039867b0e06005415f914306021304010818f02b2005c07288292a76033200bc02100e619ec38182bf22860c04260818f048a20a48a59483033e082200ac24d24a6008400a80c900e6034c0ac870305de06dc00b40d3804242c4b9380212162064c0b2801500e61c0c0488829119e06740ac850b27be18ec17794a90fa2034c021804b227a396c751817d03bd034e01090b102ca034c048419dae863dfa0c9c01501920084858807306021304381867b031e3dbc0b295a3105e45dc12a8159833e3e6a00ac0150191005e283858d29524604b454015804242c40ac8be102ca024433d80730e0636e418084c11052) (q (ReplayFast.packedGroup 6 0x19ec37e8685002a09bc00b850b00d655cc24597de80d71a1400a826f00d61f1c37e867b002e142cab980130d021f043a7862b01c2252c1e68b752bd602d43f880c30d5e1b2ca1181aa81871fc411187b10186097453b8a7104d2119c0cc40c396ea03a414a824b2426016c061927901f903a62859295018b1b6c8be40b58d0a0054137806b0f8e1bf433d80170a1655cc00986810f821d3c4a595eb016a1abc365852f0b1e14cc40580c5108e15b42fd81d0818b0214125805b07e502d60098015002e0f34af5862b01c2088c37e850b0cf601ac3e081cf0d7a29f45388a8114de29e41ce96f1087e1e649cb406b8dfa005c33d894b002618acaea850b0d0a00541379573100a142c042806b045208cc125872f10e501ae28586db16d645f200bc0f70dfa19ec00b850700d603bc3f181ee802f004c31586fd0d5203bc00995eb0c561bf403580b501c200543d8867b2c861fcc0f7868504de04343e386810f821d3c00b84e10ffe031414380e8818b19ec009862b0dfa01ac07780b501c2590c3f981ef0d0a0054137810d0f8e1a043e0874f002e13843ff87b12bd6198c32480e8802f1384062814f0326005a074c0e904461184784818f011a14dc41881d3114e3b1c0e0972505320ff452c814514b903c60ab80f08463142412f41158efe045210dc297043508b62a382e484571c4455841db8232570a06ac38101a9074601e85be826b1dec5b740f5872a154a075c07f09d903561c588ee816b01ac33d80ef00261bf4aea862b0d6213540f780150d0a09bc5ac95730ff2137405a8287045208cc12580d501ea03ac32b8576816b004caf580ef002a1a1413786fd0c5601acaea867b0d62135426e82a1026a0744009862b00d61bf41be867b2baa1ac426a86630c9257acab98b59002a1a1413781d315f2497c05a41d3a43e045c2ab9526826b07bc3ee957316b20a84340874f026a074629b818e832707b4952418fa17255dc78441358ee608ec1168af90dba07fca9340ef80d6004c31582bb308e03bc00987630c561bf414883690576485c01e8a8325ae5fdc3408685002a09bc3e087ff0e9e508c2a085570ae504361c6828c81ef47dc009406b8026043403540cba5d65b82035c7d50512004caf5827b002a1a0431586fd0d0a09bc07481350f8e1f040c9822300d60a1c14680f70fca1fc412580cb046208a4119899101d6076c397820103a5032ea83818f03a2262c115823701961cbc100972481ef1bf413d8013050e0a3414495eb002a1a04342826f01ee08c44c881db2f0e074a07bc013050e0a24af5827b0c561bf4bc380f6851b0e2417a859683b71d3c06283f3295a5ff20e9cec702f6291a07bd507273a0744a5491ef2e4901ae00a8289002657ac13d8193044604d43e087c70f6203a4340862b0dfa1a14137867b06d219ac331874f0c92074c357806b0fca1fc436d86df01ee076c04391e70849076e763817b0ebe294c0ed90e681ef072c93c81ab084a26c44cc80f7137e285c57b406b90165e1c2b3856100d6479c38b406b9d8e07040bd8a4b14b229745278a51147e01ac52041d394de29845388a7b14f229f421c831315ee06660e990e6832704d41448013002a1a0431586fd0d0a09bc0c982870f8219ec45b9181039e0f3c1c38389033213949ce80c500be0fca0c9c1350f821f1c14480130d0218ac37e8685002a09bc1b4866b0cc61d3c3248193081e03148f6867b116e073c1c3828d2739064e33d81372302073c40584e10ace46ca09ac015002657ac13d828901d21a0431586fd0d0a09bc33d95d50d62135426c9573100a20343ee9181026a08c433585670ac217ec0c9862f0e2e1d3a0c9c17b03250a6676381c102f6276a146c05f003103a678f8dbb1b6e42c40748f928513004c31580e084f7004c15d86fd268d09b6136816502ba3b4a134c269216509de8598141216109be0348dde84db3c7c0ad8ff2821f244c08788f084bf06b4998425d8142414212ac47b091604a4ab440fd8aae03f2128c1372add088e85790a305523c22074d0b3213e03a474641ff81ea156a0f7cb590309076e2f381ee83a307440ed83ef07c62a520edca6f07b229c20e8ca4914860f5c52541939d9e29243af8a4b14b60f6c84f418f8326063a0d5c5310a5e15ca06cc54901b1066621e93b51009064e0c983dd2b4d064e54783e91529061657382f50dd504d6548825f07b60fb45474099813242c2097c45f08b61baa08ac769237102660b2809881df1c0c17687e52951004e0c9801301dd03363d692848027004c946813500261a1403480cd09fa19ec0418507084a16240848184819b04540d586fd0026005433d812f0c5236e493687b10a6e431406696a6825f00547be90c5025e367c6cd819921b906ae0098015022a12747be90b9218a35c46ba8199842e066208ac0130d0a01a408a84fd0d96162404181090a1619ec0c2c6fd2ae647ac4ec87c706dd045608a93b10025045600a81851cee19ec00a80130a1613f4365868500d21dac0d581d10dfa428c13a81152ae615ec04181db01425f7c0ff89d90c22528485c41ff8cd2164c298852f0256549a0edd0b90bce058c13a94a10c2227643d885ad22ee2374b4690c4822b15ec27e808321f642cca5085e12d4e184446c89d9249a1ec401b85ad02a204520e8c0150d0a01a4009876b0356) (ReplayFast.packedGroup 6 0x17d408d81730406121407940d38216034c08ac4fd1ac9034e08580d30216006c079c1290bea00bc04196b3231a05cc91c809301e60b32085d0a50036045408585f51916321c094803101923edc26793d70a9208c43e091eb0e9e198401486470c7908c626791dd04f64a4412a4115822a042c00d82310bea12140a8923f052606948f2429380260a4c15289cf05310a4e0ad82928533056c7e5418582b6061208ac1150456042a08ad0b10552042ca1a801b0216004c91f82992766045214cd42f2e310a363e89616846353c404c4185a9e2403a08ad10d04624412085c185003617bc0948d7b02163c5c6d2828d090a133c9eb81db2af25e1c8ee97cd0aaa1f2408a9291005207d4310860a851b42c40b282988217006c91f81850bde04a42d981cb00c20a341e9848505f2433c5cc810b0dea4332085cbdb17b22b542f4839b121a042c40d836c851b061400d8f0b216205941464299a1e643c48d390e7092a48fc7c594f11fd2160caf880ea852b1254121428d855248fc14682a9224a1ef4a788091201e20bc2c19177285e16ba149d00f200600ac7a6428d812220a48a58831125e4c7c7d69145222d03be27580ef24f5061600d85ef0e4203240c28d5f032107b62f78b7a830b006c7db85ef0e42141c094923f0fc607b4242817523ca0e4c06c81af24f606120f6c01b29e200c42f781290b66072c030809921620b440f6828d16364a9a0f6c5ef0e4204a491f81ed2b2a0bd41c0837904b24d2a0f6c6e103da499a146cb0b15a62c542f440d986b60362143c5830afa4012136c5e104da3092130c2a5005508c686f91451f35006e018823100364b32114d0f1042b0084875404f8bc615f496e804f11e619bcbf3404f831a15f496e816311e623f48a588cf2fce21a4a0c961d014a171c33981e5009e54d422491ba83ff00e400b41778042428a069c17701a5030e06190a483f7008478a404d910a24e48a5804c83bb008409c8f7c839f0b54abf8a7a838f133c14b86230cd50576986946b2eee071a0aacaed067d017e1c1838100be1aaa023c297006604a49b584cf2346007c023403982aa00e412f40f3825217ec9ee81fb040611ec975934b07e603cc1494155a19a00e601c8155039e03120aac03903261be40ae8493045200840aa89b72c32077416180a1181642ba0eeca7b13a60544348863482ab00e40c981dd0452057401081391efa00840aa90af058600842f086f91cee35d46b885fb2dfa08445ea41558df2546446c91f5249a00842f0811d02aa14dc08f8b771fb1077601c819302ba04e4bce86f9014200847be97d1008638120aec03900421f4c8344039839e00e485d40478af207fc2bb403983ba098401c819304520a1c81781d323b642c201cc1391efe08a4146803904c2064c73c90c302ba42c42fd804682bb15f408690cf02ee0b0cb1584d509b64fa445c881c808f15f408690cf07a605cc08f80471fb6085405e81a309c6136c27585b6808f0114023815d103e22e424f80b328fd08560228215017a529a086c493021a4d0a146c261050f41ac73c948b218509860e790bb04c2430a137c837014909860c9813904c209bc1438f7e8513048cbd142878afa124c0288243050e42c481785e3031a506441d89030b8e1bb407887371fb50a1e0e9902e84f72034229880284df3dfc028902f20d65064134c837117645d2130c229005e020c118c5fb0252133c9eb9579305a07fe29681fe845308a41184243821a4512118cf0b046204e40c982ad048640bc7bf8b412185090e1188193055a0234249807d10664ca441688bd04c2129c343824284c3124c03e82ad011a20cc99486710ce620b445e8831114e55dc253853b0a72168c2d0868714ae2b2c53d842921625b3456487772f2a1aea118d0bb039f08c40e7825f8042431a125c80b274a117c0fe42438bf62ae2118c231039e064c12180a10df2573c46c91f5249a17943a58111275e52fc01090af2b9e236492680210bca14dcbaa8d770a863f62121c193039e08c42f086f92aca23648fa924d04860084857956511b247d401086f902ee176c15093af0c2224ac35190c90f6212142354243af8a17440aa423b817a402211bc0211e1108cea35831a8463073c114c193004214f478441cf839e43320e9c18d1169073ea4481ce83a34e149b341cfabbe069c26182cf14e506f6374812f236906ae3f0880a834f0a9c1568efa833318f4b714193826e432a0c7c6f9054e0cea09bc0212189013615686f50cde0b7c047888122d225ac8a294712c6e1b541298643009a112c435410d907e03aa07ec7cf232218dc25940f782360922074d0911e662b0c87640e18c524b8426193870f021982066c0211ced031601090b88187008486e406ba6c6023200bc261214500560669193010e1092009c6850cf6004c00a862b2bd61bf4340826f002e02141e6806b0186038411180c501d222dc3e3878f0d5e4a2c34940ef8bda49ba074d28300d503163f180850cf617d40d689450e7a069a061c50b05e6195205ac555046101ae00b8685002a09bc37e867b0a1655cc00983cd0d0218ac0358b5901c2030c3e387c10ffe1d3c05a848f24be0eac1d282430d5e06ac36540c38026005c1e6862b01c21bf433d850b00d62d64aea80b5091e2bec57c9425026e211c06180c50379030e2b3925c816b))) (q (ReplayFast.packedGroup 6 0x25200ac4550029050626192fd0955007e00f81768253059c08f936082231434079c6f103fd007e00f80cc81c306849e9932b0329025638c88e880e31ed4394401f818a01c400f4015a50a1eac00a40718a1a130403880f3012a125440980e123060a842ee86f30cde130c4ab893702521844b0c915b1fb9038604a80710a1a204c24a84c101e60384379866f0986255c08881298e3e28a2088d6191e19025628684c100e203cc37980e11e12460c27d82a1057a0254050851712560f0c7ae409580e2130407080f31e121bcc2ee84fb007602540a891830542130c4ab82872e822a8207bc4810342167cc3a92792e2e0074b6440f381c203cc28688130986255c07b84fb00764eb404a95bd02a214dc86885e10afa05042d588f3144e04ea07bc50d1026255c26186bd01ee3c3a079c0e101e6494c79840f3a75a431a070c50d0112038400680a101e61bcc08880210112255c85985e104da30940a8922682231434044800d0142255c01081110237178486241118d0a0084af988d9105602344ae91ae81c3110c050851729ee20bc8bb8161184a1bc412f92e10a6e16c43d880e11b7102a605480af003a420a07bc4f90e2a18a4257801103d101c603880f70de6110c050920d11b247d492680210a2e046c75e81111f2622647a594c72ea9046e37984430142483446c91f5249a008428b96051e120444857802111323f6207bc0710de65bcc03880a1276e008407b906880e3494c12f401f80ee03140388199023604a400f802109820bbc384859708062b8c797401f8982007c177850b0e12165c201803f0a8e4e64a168949233e4bf426c86e9129602fc29a86490ca2155c8c49423022f0cb49158a9302f5007e2be80a10042145c177850b0e12130c2cb84031292007c78f92dd11e6233c0c7817d036a06c408b95dd0a9608b497e418f8a160bbc4a487090b2e130c058801d0022016c8cf94450dd61ba44a584d90fa21914aee85c3270a152c0c8401f8a160bbc4a487090b2e120c00f81b503624c2200fc2ef0e12165c261850b0162063c008801f0a7e4e148cf8422833301c408d80a10332008417784c10e12165c57190c483334cbca7b4191829e1ea42e5418f85de142c0588011095a1364bc84185a5fa4e62094c0210a1a004c863411b821601da08bc5e11829042e260821880e303140388076804b17842be802480ef0084864407180e213042fd870d091a602426197870fca1f7403b862107d6045c93c912f0c925d6a03bc70d091a5e1c3ee87e5098617ecc0495dd0cc2045c32281d080e3522426080770216028408d850d0026179c022802102520934a7b816110525044612914b02fa0604378920f05ae165c8038071223504a6286801300423cc203bd48900ee028408dc02129f63cca03bc0472912130405094fb00ed01c601f93990a0e1634b9b919f00e2193203bd6050042320c769870902363cbc03b828482374e646408c7d1906617c027854b1e3e08b445141159aee5f92085c0210a1a3ea40098fa6820b16343fe40f98afa5f9a07bc2b30cde1bccba0922c81e71bcc90c40cfa8ae480ca3840cb899e1c44c228dbf0d5a0de41c2848f1019032637a931f05be24c444392a281871c140ff402382c6178c011406985520aac79b404d889a1144b9b40298b1a5422011c18d1622367200dc4430036030c02680230192006c0fd802900d2032400d802120ee008440a90ea8193006c78b8029019201a483c40c98036205487840298046032400d80290de207ec01090eb234e52ea064c01b2149023e15492b280ab031485d404780423df200dc04d0036011c014401b80aa031400d406f855a00cc046405580460154034806f003600a438280211e6231f475e8f33031e3be2037c02300aa006c079802100d201bc2fd848502ea47940be811b2af203e49eb854100d20084847855b035253c4085406f9f4e20547b640558046046c00d802903960184010805528f2612432d82d514f228f453e81050eaa0e8c40c4055a4aa42d41568f1e8037006c026c02900de2c7c02b94790516133c094802f0bf62b1c0cc404780aa00c408d9632806720c402688288037006c011c7110051006e01486f101e6006c885910d2e8619bc7928f9b05be023c440861104d6234431d86d5126a20ac955401b805203cc9eb85fb0a6e1bc4249801b1e6e032479c866f00463bec79680470486160ca788ed480375d0c01480f327ae14dc378801b01ee00cc30880cf270253c403482ad1ad100ce01484cf0bf604a4abc878300de00cc14b825526d6016446894250c9601a41aa926b141e032a07bc0f7034e04540118e8f0cde061208ad08b1ede00ac84b40f79f5a445c84a8261224903ce382802881b30b7c86440d384d65b02064c1d91d7d01a6094936b003a03da014c029022a006c07980298252006c2fa80d301b21a14034803101923edc2678ac704621f048f580290fce11ecbc340d988860364069821501b2006c06980211abe53c40648f151b4243747f3943d0cde064487640d9803607b406c41a982b60824afe40d9839e006c08d85f502ea12140fe81af035260241c980d903ea4a44267860a839f046c0698203039e42d2101c11b01a6080c0108f310552133cbc986588407034c08d81cf8df25e4c0e7410b80423d2c6718ff9200e3f240c7900881e7) (q (ReplayFast.packedGroup 6 0x55c409988db20a5041e022802122ba452c46b9052817300040ac811d046d003e0008159018205a4016961104f209c413a81cb13ca129c09f86132ee6144c46b914b255e038c022915d11b2584413c827104ea5b4c4f284a500fe124c29c8107109a07dc105800f017256946c2413faee6144c46b914b255e038c022915d2da612942538761020e213442881f7121e1cb430e40258a26235c8a592af008a4574bb996d301c6041c42681f7004a382208ec045023a04fa0b4c5ef00020564060825f0df2488428988d722964abc0be929f046d057e37c80452a42008406c41598002143418080c103b904be28680c2805b0c0428686f1007100660108e77025e03042868001060204e401681590fa61bdca9e95ad11b604cc46c88bb23ea53a40af8537263e020c01b816d01da069c05e929701261634021814d0032102c7b4415f8fa61bdca9e85372b5a236c09988d923ea53a4249819482b314341808139004253a47d3402d8a1a0c0409c94e902b2066437b953d0a6e56b446d813311b222ec46b94e902d2020c01b81a7017a53c494b804302be00b44f081af06b215ec106896083330084a748493053e3d2a0cac29f263e3d0486d8f4682b30c0409c8f82825f008473b80c10a1a0004a7495ad06021bdc01088d9027220ac45d8ebd0a1a0c0409c94bb011604bc91093ff0542054440e8f72825f023ca5d40c1804239dc000812f02b2344c010850d0026432427e80210dee56b4b7688d90c220304a0082c702a206540ce8fd8832b124c28b81d081830284ad688df110a008485780c120d1063e010850d0307004c8644159932a04be0108f090002008428680132192008418086f72b5a2d14b76953d11b20a9430885371056022c0a8812f0f8a41a2097c0890445047608e85132c22235c1819832823b0c141878835241d03de384930881db00dc041816d2c62024c26c80ec800300040bb40e1804241a2036c77f0685000600080e100421e54863400181c2000400f84c100da060c10c80f72616016c02192510a160bbc3848597023a06d43d3411d8e12008424981c3077e117c09783330dce19b4135865700ce014c4ce88210c32555c846406d81c24f2c00f80e100da04740ac936d00ee124c14f969511b249340b680211f6a179c14388011fe5056600f806d023a01dc86b969520ca2364926901725ba41b208ec06d01c2000400f84c1279600840c7811d057243240108493053e339c0ac418fa51646042f68b02823b063c7f0818f004244048489175117e45dc08e85e72069063e249829f21ae3f020acc6f32d2a5bb446d861102665cacb9493ec80db03849e580e12e46130400f80e10002255c09e8199054201b4b7e96a70c32236483291f50f7a600c838406d80da404c86b8fcc80db0084249829f22390006023800101c201b408180450042143400981590142608488d415980421434009818e820705cc08f80e680db007c070806d008a008408180a130424312081c021020606a2036c0212e4605cc036917520d1040ea7f817d13964abc07f88372fd22dda036c8bd1176236c188400181c2007c03681031f0a00041608995149a065438c8158832b5a9c466415989fa124c0e6400182b206547c18493053e1bccb4a953d11b2236c29b924d0266436c0008f4f1f6a4b747a34001ad2a238443488db0266236445d853711ae19bc249816d034e2ddc679800102be03fc26c941f0b2a167498694631ebd06560ca94cd11b2235c46d88bb02663e0c0d7c493053e435c3378f711e82507c00081a682b346340b993cb09b23e0c249829f02b202f4a05973282073e140d78103149a073a0e8d24d0b06526c35241cf8e2a0b0427e84931eaa53340e6c8d91176129c30886b50cda1a947a141af804206bc7d38291057200dc0108493053e1bcca9e96ed0a6e1844544972b15063d2c2c694ff0eea06cc0dc9194835f00847d3802121ae3db20cacf6121ae3d4a0acc0211e95040e249899503325c8ca7882a11f0643fc14f8f4080db038400f804500da0564081811b20be085cb5381af1f69046e0229709299a60840d790128207007c08d804500fe124c0ca84fd05821c5405085e729a65334c1081872b76236446b88db0206073445d914b0266283425284a722ba55c42bf853b049e0b844078d8506c1065608d8045032a5c24a669821202206be46c89df11b5069e01b96a0832b046c82e96a711ae452c0ca4159803e038403681590042069c52681a99fb25c2405041a78042063e050970929a605f4a7f900682b3046c03b406d80da265412f406d823601b4b918021212101b630c917500da22e445e80ff2296236c957851102fa177c99c411b80fe124c33786f32d2a5d2ca9e96ed2da6236446f859b23ea24e4c0186d30421038600f84c101c208dc0cf82190ec903de1778709065503860d380e1003e130411b80f729f60284b09895702360afc240815902a2063c04a41599986501208dc02102b2046c45740f7a9f640cc0108ded12ae446cb5388d91056022ca9d8165200e03dc85a41a7803e067c11b40e1803e13040d381bb092614340108f331906003414f80a11da603dc07041a78376124c0108f3318fa320475e86f32d2a01fcb76953d11b25d2c10891f52d21066601b9248832b40ccb5290d083231c7cbc3418f88b21f2c21840958f96) (ReplayFast.packedGroup 6 0x5840fe429d8e3a50da14cc18305be1ae44b14293865e0cd422780708517163c2c886252a0d0a262c691972e6d0a1e3528837299d0a1630c948505620f4201cc6f1007106f63378d1881fb165c0de4041808203f20cdc0e30335030e00980c280730c0401c40b58b1202d206ac37901a909ee38080128467059c1194277855a077a136c80b08da20320adc15b0121099e9a1811a80df3a0c7508c3d187201ba130c1df06a60152034c1810259000600080688133000404c425f80022e6212ac0011f79093e00092c6848b00048924243800237f211ec001216108de0008c848463000479c422d80023222112c0011e6d088e0008df2843700046f042178002416a10ac0011af508460008dfe841b00046fb420b80023772104c0011a99081e0008e1c8407000477441fd80023b520fdc0011c0107de0008df483eb000469041f1800217a20f6c0011d4907a6000909483cf000488b41df800243320eec00122410766000905883a3000487941cf80023cd20e6c00120ad070e0008ea2835f000488541a9800241220d3c001221906660009122832b0004753418f800243ba0c1c001207105de0008d7e82d300047fd415f80023f6a0acc001201904fe000900e826f00047e541318002402a097c0011c9104b60009002823b00047f4411b800239e208cc0011af1045600090c282230004817410780023dfa07ac001219d03a60008d7c81c3000488c40cd80024452063c0011d390316000908a8183000479640b98002439a050c0011bc5024e0008e5a80eb00048494047800239a2012c001203d0086000906a801f000484b40059e1600060009743008e000400781310009007e38c94de801f003c010850d03060012007c01f0dee05dc03a809d033e003a00fc0250126007c010850d000a004c05080890bce03a2050c0250126007c010850d000a004c0008f33212243b40178b31241a402446f80c7110a440406c9634804b0094b79801e804b028400f8021000a000411b802503be02e428a88d7229651c40c08fd88173179c00f4025803e038404980210bce009428a40a1803e024c0708021000a000478a81f1005e4834063802591be22140124093803e5bcc03ac001000a553c11b402d82f200bca7f80bd0b1a51ac0d9954330c9001601090c7000a48840bb80050376003a002c001000a0a5c286802d003608dc03a80a1004200046058289215d01d60168176800b03040168111000a01d400780010a1a006c05080212e86024cae788d923ea02e40618fa881730004ba194571ec9024e0608001000a5d0c0108fa480eb0014016869d00010016060802d022200040308075017217940c697d12b9e008400288d911ae23848fa886d1176452c4678869014a05dc00780e1054e024a05cc50d01720002049c6192e6a089c112948509a20c1c12280f503cd01d60608136805b00b40009743008d00b60608001046e00bc180835d0536031409b802d0142179401084cf1bd60464096807501fe010c02c93cd2fa2054437894030126135426d82bd1ad644046c88df1009d0316000802f05361bcc09b802d01425f4402191a481831434060800f027208dc0bb8021018a3df4000850d0036028401086f91662302c7ec8737215d03162868139008e1434000801b0142008437c8b31241a23648fa88bb20d218641539457290a1a8c29b87b10cba4a0c80440c1afa60002016d2f50001003e062850d001e004c01090c70a1a0004016801b01420304377802d02ed030611b96eb000102e600d80a080ef10a4209402d80020d1c00784c505361c24b5c8deb2e26016402b812d289e0ba423c8332804b428c85782df2c69003e0009435001e007e050850d0002006697a801a801f01dc00786f304bd003e00785e70a2a23648fa80210002460c15084fb24ea1844c0090c6801f003c00082372d7a0a8410d400f8bce145446c882b004200640078ef8803346bcb5e400fa18e546c7844001819a03040078025017200b4007802509865a6c05c95bd0a6e24dc3088001003e008400c86f90a1a041c09e83bb268a054413b8001003e0064143864e805b5a6c03b84c3126e1844000801f0042006437c8f7d1ae208f48344025804a00847848001004242e4000801f00320c0434284c32d3624dc3088207005a041e28b8001003e008400c80e1054e24ac864402d805a030601080251e1100b6000801f004200641808685005a0c9c85c402d800200843a581152171009606080250002007c0168019055a023441588d91052452c418892f0042041c02280d922b9041e000801f00320ab40108fa9197632dc8ab95612be60c843ad87b30932125cafa89c0805b00b4060c001003e0064156808d1056236401086f92a32431205cc001003e00641808685025d00b600795df001e130c2848001003e0064156808d105a04cc01086f9005a0094848934f04ea0b5c8be85ed0086018c07f85470af100960448001003e0c0400c82ad0df21a14012402d8032000400f82ad2f81009638287e30faa17b4940826714f5006601090c7003200049d880c48033003c8fb818f0002007c0108f0900421044834400f818a0006066850d00020c04060800f02b2006405c8107005a584413882790186046c0124107808a041c28988d72296457495782d702fa097c238815e820f008437c81070612)))) (q (q (ReplayFast.packedGroup 6 0x15c02fc4f3097a1c3c102405780025224002404f800212fc088804f00ae024c02b8223002607740fb804f0002151c01f80bd02c253dc41888a700be05f404d823d0f7a0ad49cc86210c5a1844bfe8d0f0766075c1fe409b817a05bcb74968501ba01d420582b31485017e027805700be070c9b194f680bf015c00981dd009e00040b0805f012704c4a0980cc80bf151c902861104fa08f468785df16f5015e0278057049a046a02bc04f00ae063402f88290439017e8a5837102fd015e000935b09b2151c90284c50246013c01f8013013a02f413e815d01b608f40a882392356010ca0c88371056024415a81de809f0004a4480130d7a080c0e78225045a08dc0c6857d0bc6015c0fe829f00be081c02296a50b9a20ec481804f2d5d017e1018057053e07f403085e30afa063400084a12266091c9b880c111e6079442c97552d460e6caf3875d00061b24b0a4057802608941018001017a015c10396a5106e493496e823d02de48ac07f985c80af004c112800104fa08f496e924d01810136028849300fe0ab4955957727ea4ff441487610c260b64462833d0fee5534aaa8527122a04d448d922d111e1e4c48240018e0a0002023d6570035000613d8000805b044c092942305d24c8a000d5d1005a0224023800100ae17bc27f94f10b66047c0e583f50132022c4188829114e01348d3805f05aa262c5218a770212562c0f88a6f0fc624245008a8080bf469c11e85b304261f8c3ea928308c21ec420083fd085e2aec5678add03e1013616881e68003015c2d98047005a022427f8001009a0b54839898b021217b43f1928302aa2a0453e919114de051453a404d8a0e02742f687e30faa4a0cbe68409014e013407840018112084c02f823d02ca022c41888a70faa4a0c23087b10126000415a82288127100421782a680bf1a04c24803d1f6e02742f687e30faa4a0c39081c500be1f0a02bc1ff008f0154093802d805a011c9388f07005a011c28192710bf21c1c264851909b6047c78493e9117210ec2524047805a011c02a94f1092617bc03f815f022a160c382863930b619b4a404047818600b408f800502e6039a016d5d100aa015c16d80570146037c149802d008e024c11481e903b209d4a79817d030253fc0ac4093808e0274016809301361f545748d5309d618e405c949f0189024e04e80bd2c62136c1554047a3b6141c04e80470fc61f543828ae91aa6013627581ee808f476c026402d8526141c249802d020a011c0ac81e703da090c6fc81d900a2133c143866d0bda1f540ed870516b202da023c02d020a03f404980c7008e04bc1348dee81fb133c091809d013617b4beb80fc813700dc04e817925061f5420f8475013613640784105813a046c09184cf052e1db4bd1960901fb4a0c3ea87cf15d2162c6a9402d823605b404e8c450246133c02681770059013602687d480a71844135805281e3492c0df8d52816f048c01892912ad25f6430540a380ae037cae882c901fa04140ec81592ba2055c2c18181041a090c022830107be3edc28384930d7a1c240f3812101e237bca5280a3051653cc1438839016e07a43cd88c90c3637a4aed410581fa04147da85832ba209740fa870906020f7c7db85070242094414588b922ea0092082d5d1022a0414a4189cb106e20e407f88bb119212946de954c820b57442838709020a08f4090830107be3edc0be818110ae0a2c09b82e70bbe0754167428b85721a04148874f2fee18ba082c0452ba200dc0bc82bd0136136c9f4881f117251fc8ba881d016650a409b40fda9fe06cc0be80bd02da574401b830107be141c17180a101fa041426d828a85c7011459c94828593574417140fd8e1200dc15e954101360ba407e40df80ae0a4c002405784f6015c06bd5d10221015e06b805701be57440c995d103be574411e88752d49037e06f82c902f200dcae882bd0e12077404d84d509b603349f488b922ea0bfc03a40df81be0b2616480c281bf05e401b95d1057a1c2404d84d509b65a9441d8903031a15f42f185c70fa2037c08a40d79dbe015c06b95d10185035e78680050e1e140cb52883b120620e4464883f031a01fc2be85e303a6171c33680d683a7124c99440d78fa21b9431d95db1e11015e13d82e505920b9402b8e131dbe3c3406b81230bc63b2c446913311e610ecbaa414b8a96052a06bcf0f1e1a035c0e9818d213e4b74479914b29063c5206bc0bd024600c4b9d816f01ae14dc786818d1de2521445c94b31e11015e1728e1306020f7c02b42e581860b8ebe9811a8183063441b948301810b762f1890684f7004c264827a85b717c400942d18a0e5712167c5072b6e571440f42cd8e0e2cfa164c4f70a061c2a149c70729190a2e3f1870d0a0e2b9c8c4977c85074bd4088423388ce1ef41fe4087817a059c043871b057600f414582332c160a0c14942c58602006c08d4251892a01fc447866d27d103f626d80fc82eb05d41ac874d04a214dc07f96c285870b14bcf42b7855a4352026c037017a01340b692d283a73c340e98f04855f0c7c0af42ab8b1a141c3f1870518262b9c8f79667029d05fea41812c808319a4020405780ae0aaa090c68302fd0416283810480af1c3c1478503099a5b84610970700b2015c09084db1ad50aae38784cd0536370c3a097f4854f0b4453e429f82ae) (q (ReplayFast.packedGroup 6 0x7a01ac2b5248a03f200fc01f001e045200fc03500a2007c000828f001e048c0af973b29ee20a48a588c501de520c0c9817d2e6e46042f683c90a9612ec31d871f059500d60078110803f0004147800f022a504c088804f04c20aec00f40318b1a5e4401a400f80f60006c2480310942000400792cd008600e406280e101722ad49ff4039808e003c01880170942000407a820f02c20412007d849008e003c01885f10072012402688292296520c853818d204d01360458161204d01262508001009220dc41581888093520c8a290d3031a40d201cc4a10002022483481eb011a20a48a58039223a43b482a80d9296900e604481eb011a20a48a590a328e240b40c690c4806b14042f5828880670aa400b400faba2003c01a8017011a20a48a5802b01ce082c10d8032806b09dc00b400f806212840008061001e595c061400f8062003c01a84a100020ada01ac03109420004855400f8062042401a812300621284000808d106220a4453914b0072003c0248e0b223a449c87b8e072136504ca418e05202605f400e973b2c12349c859823307661c740e397fc809300c42508001006a0234414914b009a43b48488e0500860124804818100a5012601a80310942000402690911c0a010c876800f011a20a48a5804902fa014e06c809e809b00c42508001006a003c8388031011a20a48a5948302fa504c25080011fc2012609185eb0a025cec144400fb092003a01cc08d1052452c2508001168252d406c90ec806b00c401a86190942000486a4035a7ea00c601c92b9214200e426580492356010c018803500c245a441b883d105647d44428939009a014c2f890be80a70b7c44082ad0dea546cab081bd04a658dc13f964500d1013601a90bc809300e402490bf0e2600e427a84cb006a081485e404984d600c444090a0807301540188035098a09cc0c7812301a250c403c80750072034a018c04100a6006c0d38217208a00c409184c50a8e038400e8079240a036ca09823904fa04c201ac03500aa048c01885b326b613142a384b109f201e432d81fe806b0104b2b804d006a0122026c06b2cae0132035c0531b3a078441b4053a57203ea026d2b92055012695c9036806b4ae409090e4804f57440c98027231e057a013c193006a0934026823d022200d4126802702ca59440be808b1052452c9a1805302ce59440be811f0091014e0948182809b00d41268027009a0a640b580e4809b00d4026824d0221013601386bd017a4bccc0896c90fda02541304035823639dc73d80351ca201441174035806a39f4013888300a22adc7384035809a20dc415805311060234115803480a7013441b882b29ee3942026ce7b009a0144a0c8e50809b009c8a280510bf21324441951d09c2520c9de817d26663902013c125018e010402280270332069c117918f042e04fc08f8167009a014c0e887150bf61234125405381c2463c09f93c9028e003a026c24506a60744079804d01c1009e02081351fc2031c0208125026a0374013805300d6021c08f85f9011e022c0b2811306a6546c955907e8227427485a93ff109243e2047c82922964abc0be81672db1021e022822f206901ae0638041024a04d406e802700a60114117903504ae01ac046808b011e059455e909e80d702f40b3803d008a20b409988bd28fd014e022822f0afa044c8899001023e014c844803d04ae4c7487e853702ca2c72029c1672a3620a48a592af02fa5b62013c0c7008a037411781350082009c804823b023a17e40b3805321221324441951d21da1384152930d02fa01aa029c5f9023e068c0b3824922020594b28817d261a0f2cb424027818e011406e822f026a04940208d91028a021c0a38cf51f6a56fc08f81511fee009c02982c2828f01141178d911b2a40d4adf825703f1021e04e81131bb63764800808704ae439456c90fd0552258a0a2d0c1013a05147e893c9033e3fba0a2c045045e41c404e93c92786067c957903f02fa17e40b384c9261a1384a8e4135818e0104022839921a504960638041008a04941cc92b9033104960928131a57204fa092c045257260440cc822f042d0486a7b80ef1051047602090548227000482741098942000481a41058d7200aa077c8cf229603ba07ec66f056a458a07dc001218103c63bd877d0976086a077c5e30afa063407c86cf2969039e020824505be453c0f340dfa76e008206ec04121a5033602080f4818f010473f40c380360652060c23d03be0ad400240b781f60912053c203044a003411840a387ca085a04dc1cd03320dcc066409384c20012034c6f506325984974405f842e4c7c0ec4057831a0b74b5240418082110c000404f8696006a020c0690222045400981df009e010402b805f055a0aba02fd4130239013e08a811100ae0584028809b009d015e027800100be015a034c04f0002017e27982cc80830004027805f0222024c000804f00be004c04e80a300d2077c044817b00be09544be823d0026141c15a87bd1486296c16980b7008101a602780930146000402f80c1014e01a4000805f0602051c0f088370bda1f8c38684830e4220243e480ef24660b5cac280c68183013c0518001013a4d6c05bc4d909b62c3407840a78002017ca09815e8147024c02780010146017c08a40a380a2058404dc58d0ea25042049c001009e) (ReplayFast.packedGroup 6 0xcc024802701ea057c0408583006a0a84163802104ea04548b0802f0276207a01ac049149a265401993b100aa13f40af821502ee124c01a9843032500d62c18081049e178cbae88650e222832019c0331a2608f2019c14900635744000402f8096119c4118066805700cc002402782365d0c000c001020d009609f88130259008e28284f70a3d007e33780f48037162c3d2842480035744000400b8bf61c7c246826c800300040154003891a0642000c0010206000a003c5ed0069000e0008003279608f2001c01b019a01fc1e9800302c628dc0ec866f0016009400383f90351001e3de82850b3a001a005c00302a24db4000400380060442003c493112200c2001c0cd0016000c0af8007001600dc05e80cd0cde014c3de819307a6000418084c101060334020809d13f616340dc81b3169a502c94291810e861d1c5bc8071164a1b4411a8b6c8017006c0ef400782da057c00d80cd03be000e00180070016000a00dc03700020c04260809d0d0a13f468982c12a9e27f411e819d02a2046c022811102ee057c01785830302516ca1481c10326091c2e68837016600242f1985f249a21b40f2854b0e320f5c1ed83d500362dfc2d882270f8e14dc308868e8037057c08885830d0a033403f809d0302516c41f80210e3200bc8fb81c1032601545be80570d82074a000c0cd002e0b7c01b8001017a05b400f801b0b1a53fc0a6817d014a20dc8fa931f047a009c1408359081600842ed80cf00a9006e00d809d01da000200dc01f003608f40008017009a095c010401f800229340ef4001803e00bc0008192803f0004011801f0325008e06680170cde0b7c088803902bd006e00b80cd009e0324088400182be008c066801700b220dc8fa883f0afa16cc16f8041013a065c00081c100a208f40bc82f915b627a40ab80eb03b1000601180170afa522400d800103be011c0074023819a005c011805985be4d0ca3893fb025e006c05d4023802e0334689823d004616cc16f8041013a20dc42c815f032e01cc05981111a2600dc0b9811f230e4fac17c81c914bd000e2c1866f050e03ac001885d25cd014e96e80f911e501460668041263e017c011802f03b9013e00d80cd263e24a48a58266809b033444d82c4808f0334086811a807300e4003800b801650a201ac71f06e9009e2c6802b0106009c04e8171188e05dc01b8c2329fe02f4a35805502fa06ccaa08115006a0b8c12d811b024655a2017c1df0056344c013804700420334015802f02362954024c03728ca005a017c115047a044427e8041013a553c017801704be025c1518467228a20f444285ed062a09ac0654047a30e00aa01cc1810d4a09ba01ac0bd02de55040f140278002009c002801f803e009c00b85ef091a5f3a018c2b12fb9007e0138301008e010400f811b008a03d49a18839119203c441b88bb0926295425384a50a7614e4018889d04d64d0c41b88bb094e18448fa8175230e08f498f81de80630824a7886750d4a04da013c027003e17bc0008031110600d42f884c900723c6c3378f15009253c47664049892601fc2c186a509a6231c45e954d023e052c2524039803e17bc9a18839119204cc41b88bb23ea0114000889d14aa129c252806504d6184429b80ff0ae2152caa68f311df24c7c0ba8f1e806b010400080350be23cfa01ac031110600040208f1d09923ccc02080011932364400f849329e23b6c01a88c7119622ec3528827107e129c25286730ce256dcab892af0c2e14e4071827104f20c3201ac11f30ce5532018c88300020104b2b85ef1c2a17c471080011c46562470d82950002388c37a866f05be14042bd85831c1e069414685d8803f007cad7801f154600ae0008004803f015401585ef0082000427a965709ee3ca47958e190cde01144418f1305be1bd400f96170b061f4476881a50e7900ae02a84c90be60152013c4c92745007e00082951e45003e783927100a900060078001004e17c4000811b013a003c00f819f24a6015200fc017003e000401382df2686258c41b882b2a7653dc35c94f102bd003e0078039006a00c400f8001055a00ac0374039803e00d40228ab7001f00c40078016806b003c0ef4031800200d408d801f007219bc000803100924c4c71f40499106007c01c866f006201240008fb5287a395a024c0012b5e009a018c001110601340188048809b0584728403180a20004013941102fa00c2024c0011ced00e60008027007205f402494f11cbe058428e9410809300040244039800200e4024ce4b000207b44418e5f28263a8201cc00103da00c40134035806a077c04e819f257242fc01ac0350002009c00f807f29e200e4021882902be160cbe38114808754ec0af4039910600d600f866f006a4ae401c812720564c4c7eb40398002009c95c85eb0a020274c1b817d2ca205842d24035803e19bc0228001004e022408880e902320584a7b93132ca220c4414882d02be05f40c3818b114e452c099858d2e6e483cbc883b305c208f406080350f7a0ff41ff8465033646fc0318871043e28ba00fc0cd001f000401384c905390006020800f01ea010c007801f0082000401094f7024220a40c9914b2292331c08a815f290616340be829b099e2d3cbc88059047a00e40ef87151b7d010e0078283000100e686c88291686486200fc00125ea))) (q (ReplayFast.packedGroup 6 0x584a7b8829105a231409995df00aa0024a0296d522be56dcaed86853055002e009800900490006000802500150006004800d0016273c4ca803d023e4c7404c823d0032006c02595270a96000425b88c710560244002400d8016006400d804b0a6e129445c88c52bb6002431d84a51186209c00c801b0c561c449f086628017000c0058019006a006a005c443001600344ca8004801b00240d7400b88861a14004800e8003000401540098062000409c400780020742001c0170003001c4418031000e0034001800124a6077a000c00b000e0224049800700021c542fd848d023e00da001c003092a0452001c003000e002c34280df04c1000e005800900060acc008812d01c219bcb9c80148023002c00383530012004422181a68023002c159800706a6000c337801102d2606c00ac82902b5004622180068013001c0008192800f035cae880070006057a003d5d1000e004c0284007aba2077c00e95d10052008400581530116001cab18009016620c443795d10566007c02a8031007e151c28595d106021304384942d2732008c26d8611044e0d2406d80110059001eae8801f00aa00c4177870d000e574400a803f0a8e07dc28583010982002c04480030022130c8cf9399030a4bec016864d0ca202fc2bc87f9022d00a6ae8801f004b577c02a401f8376002a00ed5d100a10056384803100820052006c3010215002eae8871f00160014081803100520074011830109820034b68823f00aa011c05180250afa00cc00f88f310025ea411e400d83be00c4006804c803f124c00f9738801b00c400e802306021304001974300360bbc928930b015a003402d8391077e117c19986e70ca218ec32b893700aa0454aed88c7117645d401040298326007600e8050804b00c40018024803b00c400ac023060213042b540118062467c4a5400d86f65102005c30100920012003c0310a161f7434186ea800700c40058015000e004c001871f003a026c006823d057e1f2c241971d100a0ce491d400d822a00c400980a302c6178c2be97430036204c118821129ee4dfc929956d105220b43ae87b700aa231409988bd0a72576c8af8de9094d002e0188007000600742f682630051001e01880150e3e000c011801d060213040058509036e16342f693d11606604c3ef80070dc61554053912f008e06ecc0c80548017005400181110016007400a8004801700540c994f7105e45dc0b0800d0016005438f800325ba5a8c11e87b120821f443f2801529ee20bc8bb92dd047a55b429b8829119e008c01885e30afa0bbc28583010982171c0be80b100220174a119750801b00c400580150e3e000c00e9743003608940ec81dd03ce01f4a7b857d092a20a4462888f0cda58fc97d400b802a000c0238031002a000c00e800b001a0442005c01501e9000e0188301098200040d080030432002c22c80a8803b1c7c00e402380620284409880703f50076526801d0986460c522803b2e260c9469c401d80620c042608043008a007417792510b2e06d4027401d806204f400a801d0142204c0fd401d80620114021801d0bda293418084c123124d2401182eb225e00e433596b717164cfa01cc56d0ace2dda011c03100860c042608333225e06d401180ae803b293418084c10072010c0229189101620343ce801d00a61164a80972e80a700c417787e501ed00ee018813d002a0c04260803b09f65114028850b04410146018804d81ea204c08a4047816e00c2022c03100460352021c04700471354b18401d80624a2c9b78154802b00c439185f7004600c400a84ef0a0a011c021804501aa1c8c2fb8039003a3eca01cc73b0e8660247019872802b005401c401d806217dc28287230a3e136c26c84ef008e010c02280d526160bbcab9801d07224624acb833100ee013201cc031007217dc39184ef0a0a011c00081b72516334c4558b03005202bc0a184150022565c036404fa31203da026c333066234a416940478062016c0d880aa808b00c428282eb036a02ba021cd330061005600a803080831c3ca464039810a00c201bd787274a06aca808200805306dc58191810051006eae8811a8003574400d8000806b4f24010401b80361304180837f006a06b4284832305ed006e02281ad0bea5f242848043035a17d4be48509008a006c2b295d88037006c0f980b5008200e40d685f52f92011c26c8037231a08ac1a740478bea15e4095801b03e602d402081ad2f9214249c5963d0fbe49e4579825904ca199c02a91eb0271006e05a81ad0bea5f242848085098615e402381410b16006c9c540478256130c05a81ad0bea5f2428484d90e7a58f43ef927915e64bf412c82650ccd01160d685f52f921424aec81ad0bea0f243f397c924f20174a734041835a17d4be4850918225764020946708ba01141e440418bea06b4be495a10a12160201cc1ad0bea5f2428480390082568427795d9008a58f493c40458aca146a020c039008206b42fa97c9042a1424021c55f2bb101062eb81f30082461c01b4041a47e539c00e80390a9617d402180410235010e0d6858d1606053cb639180808300140218829118a54fc08a403983e6539c2fa81ad07921f9c01a9629182100d601a8730806f04e402a403589de085200ac4f70a0a06dc945936f002a02ba019c09b0bc6028a017c013149a) (q (ReplayFast.packedGroup 2 0x24088802f000700140138007006a000a003d5df00aa002c00380090c5622940008111004e084c03e816129ee5014b6a8831105220b441785370a72229c462813310ce457cadb953f04d609e413880ff02021df412095ab047a0d2423382a9080221ec4b285a12d26043c93b4007842600040888027000e) (ReplayFast.packedGroup 0 0x574408a80012912000a000c00100aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41572 : (runProg 6 (evenMask 217) (s41572,get4 s41572 0) p41572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h39 h46 h52 h72 h74 h85 h99 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s41572 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3310 128),Z7360,(R u1 Z8 1)⟩,⟨(R Z828 u72 72),Z4312,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1526,Z5816,Z1526,Z1526⟩,⟨(R u57 Z2490 57),Z6624,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3546,Z7512,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1015 u52 52),(R (R Z4812 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1646,(R Z6067 u99 99),Z1646,Z1646⟩,⟨(R u101 Z2738 101),Z6819,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z570,Z3752,(R Z7703 u99 99),Z570⟩,⟨Z1201,Z5086,Z1201,Z1201⟩,⟨(R u101 Z1986 101),(R (R Z6299 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2888,Z6957,Z2888,Z2888⟩⟩,⟨⟨Z726,(R (R Z3982 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1384 91),Z5233,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6429 u21 21) u85 85),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7102 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z7406,(R u65 Z27 65)⟩,⟨Z901,Z4512,Z901,Z901⟩,⟨Z1542,Z5965,Z1542,Z1542⟩,⟨(R u116 Z2570 116),Z6728,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3598,(R (R Z7568 u21 21) u85 85),(R (R Z322 u8 8) u39 39)⟩,⟨Z1095,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1095,Z1095⟩,⟨Z1712,Z6113,Z1712,Z1712⟩,⟨(R Z2778 u38 38),(R Z6853 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z605 74),Z3791,Z7809,(R u74 Z605 74)⟩,⟨Z1232,Z5111,Z1232,Z1232⟩,⟨(R Z2062 u72 72),Z6320,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u116 Z2904 116),Z6990,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z752,(R (R Z4013 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1403 27),Z5341,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2341 46),(R Z6460 u99 99),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3137 121),Z7135,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3401,Z7434,(R u65 Z71 65)⟩,⟨Z930,(R (R Z4752 u8 8) u72 72),Z930,Z930⟩,⟨(R u27 Z1564 27),Z5997,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u52 52),Z6767,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3639,(R (R Z7595 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1137,(R (R Z4890 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1857,Z6139,Z1857,Z1857⟩,⟨Z2808,Z6896,Z2808,Z2808⟩⟩,⟨⟨Z648,Z3832,Z648,Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5158,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6358,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2934 121),Z7054,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z772,(R (R (R Z4039 u8 8) u72 72) u124 124),Z772,Z772⟩,⟨(R Z1473 u21 21),(R Z5400 u124 124),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,⟨(R u128 Z3186 128),(R (R Z7307 u21 21) u85 85),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z7486,Z141⟩,⟨(R u91 Z977 91),(R (R Z4784 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R (R u116 Z2694 116) u124 124),Z6791,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u27 Z515 27),Z3696,Z7647,(R u27 Z515 27)⟩,⟨Z1167,Z5065,Z1167,Z1167⟩,⟨(R u101 Z1895 101),Z6256,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2850,Z6934,Z2850,Z2850⟩⟩,⟨⟨(R u46 Z686 46),Z3874,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1362 27),Z5178,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2254 108),(R (R Z6403 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2954 57),Z7079,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4175,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1507,(R Z5660 u124 124),Z1507,Z1507⟩,⟨(R u46 Z2437 46),(R Z6571 u99 99),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R u128 Z3241 128),(R (R Z7330 u21 21) u85 85),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3314 128),(R Z7368 u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z840 1),Z4344,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1530,Z5871,Z1530,Z1530⟩,⟨Z2511,Z6683,Z2511,Z2511⟩⟩,⟨⟨Z247,Z3564,Z7529,Z247⟩,⟨(R u116 Z1022 116),(R (R Z4821 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1650 128),Z6071,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2755,Z6827,Z2755,Z2755⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3758,Z7743,(R (R Z589 u10 10) u44 44)⟩,⟨Z1208,Z5093,Z1208,Z1208⟩,⟨(R u101 Z1999 101),Z6304,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 Z2892 116),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z731,(R (R Z3988 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1389 91),Z5308,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),(R (R Z6437 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7109 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R (R Z7412 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z910,(R Z4573 u36 36),Z910,Z910⟩,⟨Z1546,Z5975,Z1546,Z1546⟩,⟨(R u116 Z2579 116),Z6734,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3604,(R (R Z7575 u21 21) u85 85),(R Z347 u72 72)⟩,⟨Z1109,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1109,Z1109⟩,⟨Z1755,(R (R Z6118 u21 21) u85 85),Z1755,Z1755⟩,⟨Z2794,Z6875,Z2794,Z2794⟩⟩,⟨⟨(R u108 Z609 108),Z3810,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1245,Z5129,Z1245,Z1245⟩,⟨(R u57 Z2074 57),Z6339,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2917 57),Z6998,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z757,(R (R Z4020 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1423 91),Z5352,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6483,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3144 121),(R Z7143 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3408,Z7445,(R u1 Z91 1)⟩,⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨(R u27 Z1571 27),Z6021,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2627 116),Z6771,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3645,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u74 Z491 74)⟩,⟨Z1141,(R (R (R Z4898 u8 8) u72 72) u124 124),Z1141,Z1141⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6159,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2815,Z6918,Z2815,Z2815⟩⟩,⟨⟨Z666,Z3841,Z666,Z666⟩,⟨Z1307,Z5163,Z1307,Z1307⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6366 u99 99),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2941 121),Z7058,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z776,(R (R Z4045 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1494 u85 85),Z5417,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2412,(R Z6534 u99 99),Z2412,Z2412⟩,⟨(R u128 Z3197 128),(R Z7311 u99 99),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3475,(R (R (R Z7492 u21 21) u85 85) u99 99),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z985,(R (R (R Z4789 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨(R Z1628 u64 64),Z6053,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u116 Z2698 116) u124 124),Z6798,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u27 Z531 27),Z3718,(R Z7655 u99 99),(R u27 Z531 27)⟩,⟨Z1181,(R Z5070 u124 124),Z1181,Z1181⟩,⟨(R u101 Z1899 101),Z6261,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2855,Z6938,Z2855,Z2855⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨(R u27 Z1368 27),Z5182,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2262 108),(R (R Z6407 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2978 121),Z7084,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4199,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1511,Z5703,Z1511,Z1511⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6590 u99 99),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3251,Z7335,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7389,(R u65 Z19 65)⟩,⟨(R Z878 u85 85),(R Z4360 u124 124),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1534,(R (R Z5902 u21 21) u85 85),Z1534,Z1534⟩,⟨Z2541,Z6717,Z2541,Z2541⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3575,(R Z7537 u99 99),(R (R Z272 u2 2) u38 38)⟩,⟨(R u116 Z1028 116),(R (R Z4827 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1659,Z6090,Z1659,Z1659⟩,⟨Z2762,Z6836,Z2762,Z2762⟩⟩,⟨⟨(R u74 Z593 74),Z3775,Z7761,(R u74 Z593 74)⟩,⟨Z1216,Z5098,Z1216,Z1216⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6309,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z6969 u21 21) u85 85),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z735,(R (R Z3998 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1393 91),Z5318,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R (R Z6441 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),Z7118,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3378,(R (R Z7418 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z920,Z4680,Z920,Z920⟩,⟨Z1550,(R (R Z5980 u21 21) u85 85),Z1550,Z1550⟩,⟨(R u116 Z2583 116),Z6738,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z352,Z3616,(R (R Z7580 u21 21) u85 85),Z352⟩,⟨Z1113,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨Z1762,Z6128,Z1762,Z1762⟩,⟨Z2800,Z6886,Z2800,Z2800⟩⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,⟨(R Z1251 u72 72),(R Z5135 u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2102 121),Z6344,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2924 57),(R Z7006 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z761,(R (R Z4026 u8 8) u72 72),Z761,Z761⟩,⟨(R Z1446 u124 124),Z5361,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6494,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3158,Z7170,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3436,(R Z7453 u99 99),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R (R Z4760 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z6030,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2677 116),(R (R Z6780 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3665,(R (R Z7624 u21 21) u85 85),(R u74 Z501 74)⟩,⟨(R Z1145 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1885 37),Z6238,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z6922,Z2824,Z2824⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨Z1344,Z5170,Z1344,Z1344⟩,⟨(R Z2193 u44 44),Z6371,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z7065,Z2946,Z2946⟩⟩,⟨⟨Z781,Z4128,Z781,Z781⟩,⟨(R Z1499 u85 85),(R Z5478 u124 124),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,Z6557,Z2427,Z2427⟩,⟨Z3211,Z7318,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3508,(R (R Z7499 u21 21) u85 85),(R Z188 u72 72)⟩,⟨Z995,(R (R Z4802 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1632 u64 64),Z6058,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u37 Z2706 37),(R (R Z6806 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3724,Z7664,(R u91 Z548 91)⟩,⟨Z1193,Z5075,Z1193,Z1193⟩,⟨(R u101 Z1904 101),Z6282,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2859,(R (R Z6946 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨Z705,Z3884,Z705,Z705⟩,⟨(R u27 Z1376 27),Z5188,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2271 108),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2982 121),Z7090,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z813,Z4260,Z813,Z813⟩,⟨Z1515,(R Z5755 u36 36),Z1515,Z1515⟩,⟨(R u128 Z2469 128),(R Z6595 u99 99),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3293 128),Z7343,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z7399,(R u65 Z23 65)⟩,⟨Z890,Z4406,Z890,Z890⟩,⟨Z1538,Z5954,Z1538,Z1538⟩,⟨Z2560,Z6721,Z2560,Z2560⟩⟩,⟨⟨(R Z297 u72 72),Z3589,Z7558,(R Z297 u72 72)⟩,⟨(R u116 Z1033 116),(R (R Z4843 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6095,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2771,Z6845,Z2771,Z2771⟩⟩,⟨⟨(R u108 Z600 108),Z3784,(R Z7774 u99 99),(R u108 Z600 108)⟩,⟨(R Z1225 u8 8),Z5103,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2058,(R Z6313 u99 99),Z2058,Z2058⟩,⟨(R u128 Z2900 128),Z6977,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z742,(R (R Z4006 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1399 27),Z5329,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2333 46),Z6456,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u57 Z3118 57),(R Z7128 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7426,(R u65 Z67 65)⟩,⟨Z924,Z4730,Z924,Z924⟩,⟨(R u27 Z1554 27),(R Z5993 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,Z6745,Z2592,Z2592⟩⟩,⟨⟨(R Z429 u10 10),Z3632,(R (R (R Z7588 u21 21) u85 85) u99 99),(R Z429 u10 10)⟩,⟨Z1133,(R (R Z4885 u8 8) u72 72),Z1133,Z1133⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6134 u99 99),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2804,Z6890,Z2804,Z2804⟩⟩,⟨⟨Z642,Z3824,Z642,Z642⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5148 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2122 46),(R (R Z6352 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2929 57),Z7014,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z766,(R (R Z4034 u8 8) u72 72),Z766,Z766⟩,⟨Z1457,Z5372,Z1457,Z1457⟩,⟨Z2389,(R Z6498 u99 99),Z2389,Z2389⟩,⟨(R u46 Z3175 46),Z7296,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3443,Z7465,(R u65 Z117 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4765 u8 8) u72 72) u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z6041,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2685 116),(R Z6784 u99 99),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3690,Z7640,(R u74 Z508 74)⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨(R u101 Z1891 101),Z6245,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2839,Z6929,Z2839,Z2839⟩⟩,⟨⟨Z679,Z3864,Z679,Z679⟩,⟨(R u74 Z1350 74),Z5174,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2203 108),Z6391,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),Z7071,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z789,Z4154,Z789,Z789⟩,⟨Z1503,Z5538,Z1503,Z1503⟩,⟨Z2432,Z6562,Z2432,Z2432⟩,⟨(R Z3234 u64 64),(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3514,Z7504,(R Z192 u72 72)⟩,⟨Z1006,(R (R Z4807 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u128 Z1641 128),Z6063,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2722 u21 21),(R (R Z6810 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z557 91),Z3746,Z7685,(R u91 Z557 91)⟩,⟨(R Z1197 u85 85),Z5081,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1937 101),Z6295,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2875,(R Z6950 u99 99),Z2875,Z2875⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z3974 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1380 91),Z5192,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2275 108) u124 124),(R (R Z6417 u21 21) u85 85),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7096 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4300,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1520,(R Z5811 u124 124),Z1520,Z1520⟩,⟨(R u108 Z2479 108),Z6618,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨(R u128 Z3300 128),(R Z7353 u99 99),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3311 u124 124) 128),(R Z7362 u99 99),(R u1 Z9 1)⟩,⟨(R Z829 u72 72),Z4314,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1527,(R Z5866 u124 124),Z1527,Z1527⟩,⟨(R u57 Z2493 57),Z6678,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3547,Z7519,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1016,(R (R Z4814 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u128 Z1647 128),(R Z6068 u99 99),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u101 Z2740 101),(R Z6820 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z582,Z3754,Z7724,Z582⟩,⟨Z1202,Z5087,Z1202,Z1202⟩,⟨(R u101 Z1987 101),(R (R Z6300 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2889,(R (R Z6959 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z727,(R (R Z3984 u8 8) u72 72),Z727,Z727⟩,⟨(R u91 Z1385 91),Z5281,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6430 u21 21) u85 85),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7104 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z7408,(R u65 Z29 65)⟩,⟨(R Z904 u2 2),Z4532,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1543,Z5966,Z1543,Z1543⟩,⟨(R u116 Z2571 116),Z6729,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3599,(R (R (R Z7569 u21 21) u85 85) u99 99),(R (R Z323 u8 8) u39 39)⟩,⟨Z1106,(R (R Z4857 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R Z1733 u36 36) u38 38),Z6114,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),Z6858,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3792,Z7810,(R u108 (R u74 Z606 74) 108)⟩,⟨Z1236,(R Z5112 u124 124),Z1236,Z1236⟩,⟨(R Z2063 u72 72),Z6329,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u128 Z2905 128),(R Z6992 u99 99),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z753,(R (R Z4014 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1404 27),Z5345,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2342 46),Z6461,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3138 121),(R Z7137 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z88,Z3403,(R Z7435 u99 99),Z88⟩,⟨Z931,(R (R Z4753 u8 8) u72 72),Z931,Z931⟩,⟨(R u27 Z1565 27),Z5998,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u52 52),Z6768,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,(R (R (R Z7597 u21 21) u85 85) u99 99),(R u65 Z447 65)⟩,⟨Z1138,(R (R Z4892 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6151,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2810,Z6898,Z2810,Z2810⟩⟩,⟨⟨Z650,Z3833,Z650,Z650⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5159,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2152 74),Z6359,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2935 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z773,(R (R (R Z4040 u8 8) u72 72) u124 124),Z773,Z773⟩,⟨Z1476,Z5401,Z1476,Z1476⟩,⟨(R Z2403 u39 39),Z6523,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u128 Z3188 128),Z7308,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3469,(R (R Z7489 u21 21) u85 85),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z979 91),(R (R Z4785 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1608,(R (R Z6050 u21 21) u85 85),Z1608,Z1608⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z6793 u21 21) u85 85),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u27 Z518 27),Z3707,Z7649,(R u27 Z518 27)⟩,⟨Z1168,Z5066,Z1168,Z1168⟩,⟨(R u101 Z1896 101),(R Z6257 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2852,Z6935,Z2852,Z2852⟩⟩,⟨⟨(R u46 Z687 46),Z3875,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1363 27),Z5179,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),(R (R Z6404 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),Z7080,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4178 u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,(R Z5670 u36 36),Z1508,Z1508⟩,⟨(R u46 Z2439 46),(R Z6572 u99 99),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨(R u128 Z3245 128),Z7332,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R Z3315 u124 124) 128),Z7372,(R u1 Z16 1)⟩,⟨(R Z852 u21 21),Z4348,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1531,Z5878,Z1531,Z1531⟩,⟨(R u121 Z2516 121),Z6684,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3566,(R Z7531 u99 99),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u116 Z1025 116),(R (R Z4822 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1651 128),Z6072,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2757,Z6829,Z2757,Z2757⟩⟩,⟨⟨(R Z590 u44 44),Z3763,Z7745,(R Z590 u44 44)⟩,⟨Z1210,Z5095,Z1210,Z1210⟩,⟨(R u101 Z2000 101),Z6305,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u128 Z2893 128),(R (R Z6963 u21 21) u85 85),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z732,(R (R Z3990 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1390 91),Z5312,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R (R Z6438 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7110,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,(R (R Z7413 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z911,(R Z4612 u124 124),Z911,Z911⟩,⟨Z1547,(R (R Z5977 u21 21) u85 85),Z1547,Z1547⟩,⟨(R u116 Z2580 116),(R (R Z6735 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3613,(R (R Z7576 u21 21) u85 85),(R Z348 u72 72)⟩,⟨Z1110,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨Z1759,(R (R Z6120 u21 21) u85 85),Z1759,Z1759⟩,⟨Z2796,Z6876,Z2796,Z2796⟩⟩,⟨⟨(R u108 Z610 108),Z3811,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1248 u72 72),Z5131,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2076 57),Z6340,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2918 57),Z6999,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z758,(R (R Z4021 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1425 91),Z5354,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6484,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z3149 121),Z7147,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3410,Z7448,(R u1 Z92 1)⟩,⟨Z935,(R (R Z4757 u8 8) u72 72),Z935,Z935⟩,⟨(R u27 Z1572 27),Z6022,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2646 u99 99),Z6776,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u74 Z497 74),Z3651,(R (R Z7607 u21 21) u85 85),(R u74 Z497 74)⟩,⟨(R Z1142 u85 85),(R (R Z4899 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1862 108),Z6160,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2817,(R (R Z6919 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z668,Z3854,Z668,Z668⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨Z2170,(R Z6368 u99 99),Z2170,Z2170⟩,⟨(R u121 Z2943 121),(R Z7059 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z777,(R (R Z4046 u8 8) u72 72),Z777,Z777⟩,⟨(R Z1495 u85 85),Z5431,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,Z6538,Z2414,Z2414⟩,⟨(R u128 Z3199 128),Z7312,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z175,Z3477,(R (R Z7493 u21 21) u85 85),Z175⟩,⟨Z989,(R (R Z4799 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1629 u64 64),Z6054,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6801,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u91 Z541 91),Z3719,(R Z7657 u99 99),(R u91 Z541 91)⟩,⟨Z1182,Z5071,Z1182,Z1182⟩,⟨(R u101 Z1901 101),Z6262,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2856,Z6941,Z2856,Z2856⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨(R u27 Z1371 27),(R Z5184 u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2264 108),(R (R Z6408 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2979 121),Z7085,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z804,Z4254,Z804,Z804⟩,⟨Z1512,(R Z5710 u36 36),Z1512,Z1512⟩,⟨(R u108 Z2466 108),(R Z6591 u99 99),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3257,Z7338,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,Z7390,(R u65 Z20 65)⟩,⟨Z883,Z4364,Z883,Z883⟩,⟨Z1535,(R Z5919 u99 99),Z1535,Z1535⟩,⟨Z2547,(R (R Z6718 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨(R Z294 u72 72),Z3577,Z7541,(R Z294 u72 72)⟩,⟨Z1029,(R (R Z4836 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6092,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2764,Z6837,Z2764,Z2764⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3776,Z7766,(R u108 (R u74 Z595 74) 108)⟩,⟨Z1219,(R Z5099 u124 124),Z1219,Z1219⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6310,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u116 Z2897 116),Z6972,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z737,(R (R Z4000 u8 8) u72 72),Z737,Z737⟩,⟨(R u27 Z1395 27),Z5326,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2325 u110 110),(R (R Z6442 u21 21) u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3111 57),(R Z7119 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,(R (R Z7420 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z921,Z4688,Z921,Z921⟩,⟨Z1551,Z5986,Z1551,Z1551⟩,⟨Z2585,(R Z6739 u99 99),Z2585,Z2585⟩⟩,⟨⟨Z406,Z3618,(R (R Z7583 u21 21) u85 85),Z406⟩,⟨Z1114,(R (R Z4869 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1763,Z6130,Z1763,Z1763⟩,⟨Z2801,Z6887,Z2801,Z2801⟩⟩,⟨⟨Z621,Z3818,Z621,Z621⟩,⟨(R Z1252 u72 72),Z5136,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2109 121),(R (R Z6349 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2925 57),(R Z7007 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z763,(R (R Z4028 u8 8) u72 72),Z763,Z763⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨Z2382,Z6495,Z2382,Z2382⟩,⟨(R u46 Z3166 46),Z7293,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R Z7458 u99 99),(R u1 Z104 1)⟩,⟨(R u27 Z945 27),(R (R Z4761 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1586 91),Z6031,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2679 116),Z6781,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3668,(R (R Z7625 u21 21) u85 85),(R u74 Z504 74)⟩,⟨(R Z1146 u85 85),Z4906,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z6241 u21 21) u85 85),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R Z2827 u39 39),(R Z6923 u99 99),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z673,Z3861,Z673,Z673⟩,⟨(R u74 Z1345 74),Z5171,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2194 u44 44),Z6372,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z783,Z4132,Z783,Z783⟩,⟨Z1500,Z5480,Z1500,Z1500⟩,⟨Z2429,Z6558,Z2429,Z2429⟩,⟨Z3225,(R (R Z7320 u21 21) u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3509,Z7501,(R Z189 u72 72)⟩,⟨Z1000,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1000,Z1000⟩,⟨Z1634,Z6060,Z1634,Z1634⟩,⟨(R u37 Z2708 37),(R (R Z6807 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3742,Z7665,(R u91 Z550 91)⟩,⟨Z1194,Z5076,Z1194,Z1194⟩,⟨(R u101 Z1932 101),Z6286,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2862,Z6947,Z2862,Z2862⟩⟩,⟨⟨(R u74 Z708 74),Z3885,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1377 27),Z5189,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R Z2998 u124 124),Z7092,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z815,Z4269,Z815,Z815⟩,⟨Z1516,(R Z5759 u36 36),Z1516,Z1516⟩,⟨Z2470,Z6610,Z2470,Z2470⟩,⟨(R u128 Z3294 128),(R Z7344 u99 99),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7400,(R u65 Z24 65)⟩,⟨Z894,Z4448,Z894,Z894⟩,⟨Z1539,Z5955,Z1539,Z1539⟩,⟨Z2561,(R Z6722 u99 99),Z2561,Z2561⟩⟩,⟨⟨Z298,Z3591,Z7559,Z298⟩,⟨(R u116 Z1034 116),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6096,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2774 u38 38),Z6846,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u74 Z602 74),Z3786,(R Z7788 u99 99),(R u74 Z602 74)⟩,⟨(R Z1227 u8 8),Z5106,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2059 u72 72),Z6317,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2901,Z6979,Z2901,Z2901⟩⟩,⟨⟨Z744,(R (R Z4008 u8 8) u72 72),Z744,Z744⟩,⟨(R u27 Z1400 27),Z5331,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2335 46),(R Z6457 u99 99),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u57 Z3123 57),Z7129,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,Z7429,(R u65 Z68 65)⟩,⟨Z926,Z4732,Z926,Z926⟩,⟨(R u27 Z1558 27),(R Z5994 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z6746,Z2594,Z2594⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3633,(R (R Z7589 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1134,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1134,Z1134⟩,⟨(R Z1789 u36 36),(R Z6135 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2805,Z6891,Z2805,Z2805⟩⟩,⟨⟨Z643,Z3828,Z643,Z643⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5150 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2134 46),Z6353,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2930 121),Z7028,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z768,(R (R Z4036 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1469 u21 21),Z5385,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2392,(R Z6499 u99 99),Z2392,Z2392⟩,⟨(R u46 Z3177 46),Z7297,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3446,Z7466,(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R (R Z4766 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),Z6043,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2686 116),Z6785,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u74 Z509 74),Z3691,Z7641,(R u74 Z509 74)⟩,⟨Z1156,Z5059,Z1156,Z1156⟩,⟨(R u101 Z1892 101),Z6248,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2841,Z6930,Z2841,Z2841⟩⟩,⟨⟨(R u46 Z680 46),Z3866,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u74 Z1352 74),(R Z5175 u124 124),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2222 u99 99),Z6394,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2951 57),Z7072,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,⟨Z1504,Z5568,Z1504,Z1504⟩,⟨Z2433,Z6564,Z2433,Z2433⟩,⟨(R Z3236 u64 64),(R (R Z7324 u21 21) u85 85),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3539,Z7507,(R Z193 u72 72)⟩,⟨(R Z1011 u52 52),(R (R Z4809 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1642 128),Z6064,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u101 Z2729 101),(R (R Z6813 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3747,(R Z7688 u99 99),(R u91 Z558 91)⟩,⟨(R Z1198 u85 85),Z5082,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1938 101),Z6296,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6951,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z3976 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1381 91),Z5206,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R (R Z6418 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7097 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4301 u124 124),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1521,Z5812,Z1521,Z1521⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6619,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,⟨(R u128 Z3304 128),Z7354,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R Z3312 u124 124) 128),(R Z7365 u99 99),(R u1 Z10 1)⟩,⟨Z830,Z4320,Z830,Z830⟩,⟨Z1528,Z5868,Z1528,Z1528⟩,⟨(R u57 Z2497 57),Z6680,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3550,Z7526,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1018,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u128 Z1648 128),Z6069,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2753,Z6824,Z2753,Z2753⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3756,(R Z7733 u99 99),(R (R Z587 u10 10) u44 44)⟩,⟨Z1205,Z5088,Z1205,Z1205⟩,⟨(R u101 Z1988 101),Z6301,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z6960 u21 21) u85 85),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z728,(R (R Z3985 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1387 91),Z5283,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R (R Z6431 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7105 u21 21) u85 85),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z7409,(R u65 Z30 65)⟩,⟨(R Z906 u2 2),(R Z4554 u36 36),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1544,Z5969,Z1544,Z1544⟩,⟨Z2574,Z6732,Z2574,Z2574⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3602,(R (R Z7570 u21 21) u85 85),(R (R Z324 u8 8) u39 39)⟩,⟨Z1107,(R (R Z4858 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6115,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2784,Z6860,Z2784,Z2784⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3803,Z7815,(R u108 (R u74 Z607 74) 108)⟩,⟨Z1238,Z5113,Z1238,Z1238⟩,⟨Z2064,Z6332,Z2064,Z2064⟩,⟨(R u57 Z2915 57),Z6993,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z754,(R (R Z4016 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1421 91),(R Z5349 u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2345 46),Z6464,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3142 121),(R Z7140 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3405,Z7441,(R u1 Z89 1)⟩,⟨Z932,(R (R Z4754 u8 8) u72 72),Z932,Z932⟩,⟨(R u27 Z1566 27),Z6009,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2621 116),Z6769,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3642,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u65 Z450 65)⟩,⟨Z1139,(R (R Z4893 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u108 Z1859 108),Z6157,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2811,Z6899,Z2811,Z2811⟩⟩,⟨⟨Z656,Z3835,Z656,Z656⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5161,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),Z6362,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z7056,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z774,(R (R Z4042 u8 8) u72 72),Z774,Z774⟩,⟨Z1483,(R Z5415 u124 124),Z1483,Z1483⟩,⟨(R Z2404 u39 39),Z6524,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3193,Z7309,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3470,(R (R Z7490 u21 21) u85 85),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z980 91),(R (R Z4787 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1618,(R (R Z6051 u21 21) u85 85),Z1618,Z1618⟩,⟨(R u116 Z2696 116),Z6794,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3708,Z7650,(R u27 Z522 27)⟩,⟨(R Z1170 u21 21),Z5067,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1897 101),(R Z6258 u99 99),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2853,Z6936,Z2853,Z2853⟩⟩,⟨⟨(R u46 Z691 46),Z3876,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1364 27),(R Z5180 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2258 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2956 57),(R (R Z7082 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4180 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z5676,Z1509,Z1509⟩,⟨Z2444,(R Z6581 u99 99),Z2444,Z2444⟩,⟨(R u128 Z3246 128),Z7333,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R Z3316 u124 124) 128),Z7374,(R u1 Z17 1)⟩,⟨(R u65 Z859 65),Z4354,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1532,Z5890,Z1532,Z1532⟩,⟨(R u121 Z2529 121),Z6713,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3572,(R Z7534 u99 99),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1026,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1026,Z1026⟩,⟨(R u128 Z1652 128),Z6082,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2758,(R Z6830 u99 99),Z2758,Z2758⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3764,Z7746,(R (R Z591 u10 10) u44 44)⟩,⟨Z1212,Z5096,Z1212,Z1212⟩,⟨Z2011,Z6307,Z2011,Z2011⟩,⟨(R u128 Z2894 128),(R (R Z6966 u21 21) u85 85),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z733,(R (R Z3992 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1391 91),Z5313,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R (R Z6439 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,Z7113,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R (R (R Z7414 u21 21) u85 85) u99 99),(R u65 Z34 65)⟩,⟨Z914,Z4614,Z914,Z914⟩,⟨Z1548,(R (R Z5978 u21 21) u85 85),Z1548,Z1548⟩,⟨(R u116 Z2581 116),Z6736,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3614,(R (R Z7578 u21 21) u85 85),(R Z349 u72 72)⟩,⟨Z1111,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1111,Z1111⟩,⟨Z1760,Z6121,Z1760,Z1760⟩,⟨Z2797,Z6881,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z611 108),Z3813,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1249,Z5132,Z1249,Z1249⟩,⟨(R u121 Z2093 121),Z6341,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2920 57),(R Z7001 u99 99),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z759,(R (R Z4022 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1426 91),Z5356,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6488,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u121 Z3150 121),Z7149,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,Z7450,(R u1 Z99 1)⟩,⟨Z936,(R (R (R Z4758 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨(R u91 Z1580 91),Z6023,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2674 116),Z6777,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3661,(R (R Z7609 u21 21) u85 85),(R u74 Z498 74)⟩,⟨(R Z1143 u85 85),(R (R Z4900 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1863 116),Z6162,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2819,Z6920,Z2819,Z2819⟩⟩,⟨⟨Z669,Z3858,Z669,Z669⟩,⟨(R Z1330 u10 10),Z5165,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2181,Z6369,Z2181,Z2181⟩,⟨(R u121 Z2944 121),Z7060,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z778,(R (R Z4048 u8 8) u72 72),Z778,Z778⟩,⟨Z1496,Z5445,Z1496,Z1496⟩,⟨Z2418,Z6550,Z2418,Z2418⟩,⟨Z3202,Z7315,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z176,Z3489,(R (R Z7496 u21 21) u85 85),Z176⟩,⟨Z990,(R (R Z4800 u8 8) u72 72),Z990,Z990⟩,⟨(R Z1630 u64 64),Z6055,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2700,Z6803,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z544 91),Z3721,(R Z7658 u99 99),(R u91 Z544 91)⟩,⟨Z1183,Z5072,Z1183,Z1183⟩,⟨(R u101 Z1902 101),Z6273,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2857,Z6943,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z702 74),Z3882,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1372 27),Z5185,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2267 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2980 121),(R Z7086 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z806,Z4256,Z806,Z806⟩,⟨Z1513,(R (R Z5714 u36 36) u124 124),Z1513,Z1513⟩,⟨(R u128 (R u108 Z2467 108) 128),(R Z6592 u99 99),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3263,Z7340,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7395,(R u65 Z21 65)⟩,⟨Z884,Z4368,Z884,Z884⟩,⟨Z1536,Z5934,Z1536,Z1536⟩,⟨Z2551,Z6719,Z2551,Z2551⟩⟩,⟨⟨(R Z295 u72 72),Z3578,Z7543,(R Z295 u72 72)⟩,⟨(R u116 Z1030 116),(R (R Z4838 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6093,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2766,(R Z6839 u99 99),Z2766,Z2766⟩⟩,⟨⟨Z596,Z3780,(R Z7771 u99 99),Z596⟩,⟨(R Z1222 u8 8),Z5100,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6311,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u116 Z2898 116),(R Z6973 u99 99),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z738,(R (R Z4002 u8 8) u72 72),Z738,Z738⟩,⟨(R u27 Z1397 27),Z5327,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2330 46),(R (R Z6443 u21 21) u85 85),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z3112 57),Z7123,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R (R Z7421 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z922,Z4716,Z922,Z922⟩,⟨Z1552,Z5988,Z1552,Z1552⟩,⟨Z2586,Z6740,Z2586,Z2586⟩⟩,⟨⟨(R u1 Z417 1),Z3619,(R (R Z7585 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1115,(R (R Z4870 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z1786 u36 36) u39 39),Z6132,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2802,(R (R Z6888 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z631,Z3820,Z631,Z631⟩,⟨(R Z1253 u72 72),Z5137,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2112,(R (R Z6350 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u57 Z2926 57),Z7011,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z764,(R (R Z4032 u8 8) u72 72),Z764,Z764⟩,⟨Z1450,(R Z5370 u124 124),Z1450,Z1450⟩,⟨Z2383,Z6496,Z2383,Z2383⟩,⟨Z3167,(R (R Z7294 u21 21) u85 85),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,(R Z7459 u99 99),(R u65 Z115 65)⟩,⟨(R u27 Z954 27),(R (R Z4762 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z6032,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2680 116),Z6782,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3670,(R (R Z7630 u21 21) u85 85),(R u74 Z506 74)⟩,⟨Z1147,Z4975,Z1147,Z1147⟩,⟨(R u101 Z1889 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2829 u39 39),Z6924,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z674,Z3862,Z674,Z674⟩,⟨(R u74 Z1347 74),Z5172,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2197 108),Z6389,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2948 57),(R (R Z7069 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z784,Z4134,Z784,Z784⟩,⟨Z1501,Z5490,Z1501,Z1501⟩,⟨Z2430,Z6559,Z2430,Z2430⟩,⟨Z3227,(R (R Z7321 u21 21) u85 85),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3510,Z7502,(R Z190 u72 72)⟩,⟨Z1001,(R (R Z4804 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u128 Z1636 128),Z6061,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u37 Z2712 37),(R (R Z6808 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3743,Z7679,(R u91 Z554 91)⟩,⟨(R Z1195 u85 85),Z5077,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1934 101),Z6287,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2863,Z6948,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z709 74),Z3886,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1378 91),(R Z5190 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R (R Z6415 u21 21) u85 85) u99 99),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨Z2999,Z7093,Z2999,Z2999⟩⟩,⟨⟨Z819,Z4271,Z819,Z819⟩,⟨Z1518,(R Z5772 u36 36),Z1518,Z1518⟩,⟨(R u128 Z2471 128),Z6612,(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨(R u128 Z3298 128),Z7350,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z7401,(R u65 Z25 65)⟩,⟨Z896,Z4456,Z896,Z896⟩,⟨Z1540,Z5956,Z1540,Z1540⟩,⟨(R Z2563 u52 52),Z6723,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z300,Z3593,Z7564,Z300⟩,⟨(R u116 Z1035 116),(R (R Z4847 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6105,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2776 u38 38),(R Z6848 u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u74 Z603 74),Z3787,(R Z7789 u99 99),(R u74 Z603 74)⟩,⟨Z1228,Z5108,Z1228,Z1228⟩,⟨(R Z2060 u72 72),Z6318,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z6980,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z747,(R (R (R Z4009 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨(R u27 Z1401 27),Z5338,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2336 46),(R Z6458 u99 99),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u121 Z3132 121),Z7132,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3388,Z7431,(R u74 (R u65 Z69 65) 74)⟩,⟨Z927,(R (R Z4736 u8 8) u72 72),Z927,Z927⟩,⟨(R u27 Z1559 27),(R Z5995 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,Z6765,Z2606,Z2606⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3635,(R (R Z7592 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1135,(R (R Z4887 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 Z1855 108),(R Z6136 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2806,(R Z6892 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z644,Z3829,Z644,Z644⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5151 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6354,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2931 121),Z7029,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z770,(R (R (R Z4037 u8 8) u72 72) u124 124),Z770,Z770⟩,⟨Z1470,Z5388,Z1470,Z1470⟩,⟨Z2395,Z6514,Z2395,Z2395⟩,⟨(R u46 Z3178 46),Z7299,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,Z7480,(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R (R Z4767 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z6044,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2689 116),Z6788,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3692,(R Z7643 u99 99),(R u74 Z510 74)⟩,⟨Z1157,Z5061,Z1157,Z1157⟩,⟨(R u101 Z1893 101),Z6249,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2847,Z6932,Z2847,Z2847⟩⟩,⟨⟨(R u46 Z681 46),Z3868,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u74 Z1353 74),Z5176,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2251 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),(R Z7073 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z793,Z4168,Z793,Z793⟩,⟨Z1505,(R Z5584 u124 124),Z1505,Z1505⟩,⟨Z2434,(R Z6569 u99 99),Z2434,Z2434⟩,⟨(R u128 Z3239 128),(R (R Z7327 u21 21) u85 85),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3543,Z7509,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1012 u52 52),(R (R (R Z4810 u8 8) u72 72) u124 124),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1643,(R Z6065 u99 99),Z1643,Z1643⟩,⟨(R u101 Z2732 101),(R (R Z6815 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3749,Z7695,Z560⟩,⟨Z1199,Z5084,Z1199,Z1199⟩,⟨(R u101 Z1941 101),(R (R Z6297 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 Z2886 116),Z6954,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z724,(R (R Z3978 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1382 91),Z5218,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6419 u21 21) u85 85),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z826,(R Z4303 u124 124),Z826,Z826⟩,⟨Z1524,Z5813,Z1524,Z1524⟩,⟨(R u128 Z2481 128),Z6620,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 Z3305 128),Z7357,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R Z3313 u124 124) 128),(R Z7367 u99 99),(R u1 Z11 1)⟩,⟨(R u1 Z833 1),Z4324,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1529,(R Z5869 u124 124),Z1529,Z1529⟩,⟨(R u57 Z2499 57),Z6682,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3551,Z7528,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1019 116),(R (R Z4820 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1649,Z6070,Z1649,Z1649⟩,⟨Z2754,Z6826,Z2754,Z2754⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3757,(R Z7736 u99 99),(R (R Z588 u10 10) u44 44)⟩,⟨Z1206,Z5090,Z1206,Z1206⟩,⟨(R u101 Z1998 101),Z6303,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2891 116),(R (R Z6961 u21 21) u85 85),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z729,(R (R Z3986 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1388 91),Z5305,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6432 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7108,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z7411 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R Z908 u2 2),(R Z4561 u36 36),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1545,Z5973,Z1545,Z1545⟩,⟨(R u116 Z2578 116),Z6733,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z343,Z3603,(R (R Z7573 u21 21) u85 85),Z343⟩,⟨Z1108,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1108,Z1108⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z6117 u21 21) u85 85),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2790,Z6861,Z2790,Z2790⟩⟩,⟨⟨Z608,Z3805,Z7846,Z608⟩,⟨Z1242,Z5114,Z1242,Z1242⟩,⟨(R u57 Z2067 57),Z6337,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2916 57),Z6996,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z755,(R (R Z4017 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1422 91),Z5350,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2348 46),Z6481,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3143 121),(R Z7142 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3407,Z7442,(R u1 Z90 1)⟩,⟨Z933,(R (R Z4755 u8 8) u72 72),Z933,Z933⟩,⟨(R u27 Z1570 27),Z6018,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2624 116),(R Z6770 u99 99),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3644,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u74 Z488 74)⟩,⟨Z1140,(R (R Z4896 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u116 Z1860 116),Z6158,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2813,Z6917,Z2813,Z2813⟩⟩,⟨⟨Z665,Z3839,Z665,Z665⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5162 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6364,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2939 121),Z7057,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z775,(R (R Z4044 u8 8) u72 72),Z775,Z775⟩,⟨Z1489,(R Z5416 u124 124),Z1489,Z1489⟩,⟨(R Z2406 u39 39),Z6526,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R u128 Z3195 128),Z7310,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3472,(R (R Z7491 u21 21) u85 85),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z982 91),(R (R Z4788 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1620,(R (R Z6052 u21 21) u85 85),Z1620,Z1620⟩,⟨(R (R u116 Z2697 116) u124 124),Z6795,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u27 Z524 27),Z3716,(R Z7652 u99 99),(R u27 Z524 27)⟩,⟨Z1180,Z5069,Z1180,Z1180⟩,⟨(R u101 Z1898 101),(R Z6260 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2854,(R Z6937 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z698 74),Z3877,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1365 27),Z5181,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2260 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2977 121),Z7083,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4196,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1510,Z5678,Z1510,Z1510⟩,⟨(R u46 Z2450 46),(R Z6583 u99 99),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨(R u128 Z3247 128),(R Z7334 u99 99),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3317,Z7375,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z866 65),Z4356,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5894,Z1533,Z1533⟩,⟨Z2537,Z6715,Z2537,Z2537⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3574,(R Z7536 u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨Z1027,(R (R Z4826 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1653,Z6084,Z1653,Z1653⟩,⟨Z2760,Z6834,Z2760,Z2760⟩⟩,⟨⟨(R u74 Z592 74),Z3774,Z7760,(R u74 Z592 74)⟩,⟨Z1214,Z5097,Z1214,Z1214⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6308,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2895,(R (R Z6968 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨Z734,(R (R Z3996 u8 8) u72 72),Z734,Z734⟩,⟨(R u91 Z1392 91),Z5316,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R (R Z6440 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),Z7115,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R (R Z7415 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z918,Z4616,Z918,Z918⟩,⟨Z1549,(R (R Z5979 u21 21) u85 85),Z1549,Z1549⟩,⟨(R u116 Z2582 116),Z6737,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3615,(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z350 u72 72)⟩,⟨Z1112,(R (R (R (R Z4865 u8 8) u36 36) u72 72) u124 124),Z1112,Z1112⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨Z2799,Z6885,Z2799,Z2799⟩⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,⟨(R Z1250 u72 72),Z5134,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2096 121),Z6343,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2923 57),(R Z7004 u99 99),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z760,(R (R Z4024 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1428 91),(R Z5360 u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6493,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3155,Z7164,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z7451,(R u1 Z100 1)⟩,⟨(R u27 Z938 27),(R (R Z4759 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1584 91),Z6029,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2676 116),Z6779,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3663,(R (R Z7610 u21 21) u85 85),(R u74 Z499 74)⟩,⟨(R Z1144 u85 85),(R (R (R Z4902 u8 8) u72 72) u124 124),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6233,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2821,Z6921,Z2821,Z2821⟩⟩,⟨⟨Z670,Z3859,Z670,Z670⟩,⟨(R Z1331 u10 10),(R Z5169 u124 124),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2188,Z6370,Z2188,Z2188⟩,⟨(R u121 Z2945 121),Z7063,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z780,Z4126,Z780,Z780⟩,⟨(R Z1498 u85 85),Z5476,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2424,Z6552,Z2424,Z2424⟩,⟨(R Z3209 u110 110),Z7317,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z181,Z3495,(R (R Z7498 u21 21) u85 85),Z181⟩,⟨Z992,(R (R Z4801 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1631 u64 64),Z6056,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u37 Z2703 37),Z6804,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3722,Z7662,(R u91 Z546 91)⟩,⟨Z1184,Z5073,Z1184,Z1184⟩,⟨(R u101 Z1903 101),Z6274,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2858,Z6944,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z703 74),Z3883,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1375 27),(R Z5187 u124 124),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6412 u21 21) u85 85),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R u121 Z2981 121),Z7087,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,Z4258,Z809,Z809⟩,⟨Z1514,(R Z5754 u36 36),Z1514,Z1514⟩,⟨(R u108 Z2468 108),(R Z6594 u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u128 Z3292 128),Z7341,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7398 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z887,Z4374,Z887,Z887⟩,⟨Z1537,Z5953,Z1537,Z1537⟩,⟨Z2558,Z6720,Z2558,Z2558⟩⟩,⟨⟨(R Z296 u72 72),Z3579,Z7544,(R Z296 u72 72)⟩,⟨(R u116 Z1031 116),(R (R Z4840 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6094,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2768,Z6843,Z2768,Z2768⟩⟩,⟨⟨(R u108 Z598 108),Z3783,(R Z7773 u99 99),(R u108 Z598 108)⟩,⟨(R Z1224 u8 8),Z5101,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6312,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u128 Z2899 128),Z6974,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z739,(R (R Z4004 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1398 27),Z5328,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2332 46),Z6454,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z3117 57),Z7125,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3384,Z7424,(R u74 (R u65 Z66 65) 74)⟩,⟨Z923,(R Z4724 u124 124),Z923,Z923⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨Z2587,Z6743,Z2587,Z2587⟩⟩,⟨⟨(R u1 Z424 1),Z3620,(R (R Z7586 u21 21) u85 85),(R u1 Z424 1)⟩,⟨Z1132,(R (R Z4874 u8 8) u72 72),Z1132,Z1132⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z6133 u99 99),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2803,Z6889,Z2803,Z2803⟩⟩,⟨⟨Z640,Z3823,Z640,Z640⟩,⟨Z1254,(R Z5138 u36 36),Z1254,Z1254⟩,⟨Z2117,(R (R Z6351 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u57 Z2927 57),Z7013,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z765,(R (R Z4033 u8 8) u72 72),Z765,Z765⟩,⟨Z1451,Z5371,Z1451,Z1451⟩,⟨Z2388,(R Z6497 u99 99),Z2388,Z2388⟩,⟨(R u46 Z3168 46),Z7295,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3441,Z7463,(R u65 Z116 65)⟩,⟨(R u91 Z964 91),(R (R Z4764 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),Z6038,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2683 116),Z6783,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3689,(R Z7634 u99 99),(R u74 Z507 74)⟩,⟨Z1148,(R (R Z5018 u36 36) u124 124),Z1148,Z1148⟩,⟨(R u101 Z1890 101),(R (R Z6244 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2830 u39 39),Z6927,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u46 Z675 46),Z3863,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u74 Z1349 74),Z5173,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2200 108),Z6390,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2949 57),Z7070,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,⟨Z1502,Z5508,Z1502,Z1502⟩,⟨Z2431,Z6560,Z2431,Z2431⟩,⟨(R Z3233 u64 64),(R (R Z7322 u21 21) u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z191,Z3512,(R Z7503 u99 99),Z191⟩,⟨Z1003,(R (R Z4806 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1640,Z6062,Z1640,Z1640⟩,⟨(R u37 Z2714 37),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3745,Z7680,(R u91 Z555 91)⟩,⟨(R Z1196 u85 85),Z5079,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1935 101),Z6293,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2869,Z6949,Z2869,Z2869⟩⟩,⟨⟨Z711,(R (R Z3894 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1379 91),(R Z5191 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R (R Z6416 u21 21) u85 85) u99 99),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7095 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z822,Z4298,Z822,Z822⟩,⟨Z1519,(R Z5777 u36 36),Z1519,Z1519⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6617,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,⟨(R u128 Z3299 128),Z7351,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7403,(R u65 Z26 65)⟩,⟨Z898,(R Z4460 u124 124),Z898,Z898⟩,⟨Z1541,Z5960,Z1541,Z1541⟩,⟨(R u116 Z2568 116),Z6726,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3596,(R (R Z7567 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1036,(R (R Z4855 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6112,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2777 u38 38),(R Z6851 u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3789,(R Z7794 u99 99),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1229,Z5109,Z1229,Z1229⟩,⟨(R Z2061 u72 72),Z6319,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R Z6983 u99 99),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z751,(R (R (R Z4012 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨(R u27 Z1402 27),Z5340,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2339 46),(R Z6459 u99 99),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u121 Z3136 121),Z7134,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3390,Z7432,(R u74 (R u65 Z70 65) 74)⟩,⟨Z929,(R (R Z4751 u8 8) u72 72),Z929,Z929⟩,⟨(R u27 Z1560 27),(R Z5996 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2613,(R (R Z6766 u21 21) u85 85),Z2613,Z2613⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3637,(R (R Z7594 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1136,(R (R Z4888 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u116 Z1856 116),Z6138,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2807,Z6893,Z2807,Z2807⟩⟩,⟨⟨Z647,Z3830,Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5155 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),Z6355,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2932 121),Z7034,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z771,(R (R (R Z4038 u8 8) u72 72) u124 124),Z771,Z771⟩,⟨(R Z1472 u21 21),Z5389,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2398,Z6521,Z2398,Z2398⟩,⟨(R Z3180 u64 64),Z7304,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3462,Z7481,(R Z139 u99 99)⟩,⟨(R u91 Z973 91),(R (R Z4770 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z6046,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2692 116),Z6790,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u74 Z511 74),Z3694,Z7644,(R u74 Z511 74)⟩,⟨Z1158,Z5064,Z1158,Z1158⟩,⟨(R u101 Z1894 101),Z6250,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2849,(R (R Z6933 u21 21) u85 85),Z2849,Z2849⟩⟩,⟨⟨Z685,Z3873,Z685,Z685⟩,⟨Z1355,Z5177,Z1355,Z1355⟩,⟨(R u108 Z2253 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2953 57),Z7077,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z796,Z4172,Z796,Z796⟩,⟨Z1506,Z5586,Z1506,Z1506⟩,⟨Z2435,(R Z6570 u99 99),Z2435,Z2435⟩,⟨(R u128 Z3240 128),(R (R Z7329 u21 21) u85 85),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3545,Z7510,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1013 u52 52),(R (R Z4811 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1644,(R Z6066 u99 99),Z1644,Z1644⟩,⟨(R u101 Z2734 101),(R (R Z6816 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3750,(R Z7702 u99 99),Z565⟩,⟨(R Z1200 u85 85),(R Z5085 u124 124),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z1957 u110 110),(R (R Z6298 u21 21) u85 85),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u128 Z2887 128),Z6956,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z725,(R (R Z3980 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1383 91),Z5220,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6420 u21 21) u85 85),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7099 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4308,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1525,(R Z5814 u124 124),Z1525,Z1525⟩,⟨Z2488,Z6621,Z2488,Z2488⟩,⟨(R u128 Z3306 128),Z7359,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41572 ok41572)
