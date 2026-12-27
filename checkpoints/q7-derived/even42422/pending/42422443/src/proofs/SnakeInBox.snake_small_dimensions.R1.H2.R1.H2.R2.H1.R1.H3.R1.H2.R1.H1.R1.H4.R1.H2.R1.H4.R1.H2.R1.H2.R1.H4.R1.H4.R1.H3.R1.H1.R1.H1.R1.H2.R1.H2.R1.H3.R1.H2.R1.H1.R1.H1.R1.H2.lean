import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41011 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211535) (lf 7231817312605183361044) (lf 155655)) (node (lf 55528088969251) (lf 138550008963196) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862534689) (lf 1135017068803883080) (lf 70922862534689) (lf 70922862534689)) (node (lf 15101206689) (lf 13154803780) (lf 15101206689) (lf 15101206689))) (node (node (lf 92919001325701) (lf 3359035) (lf 8707745992987516633114) (lf 92919001325701)) (node (lf 130304007577765) (lf 1135023663659057236) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 9372081019704308629600) (lf 13490512009) (lf 13490512009)) (node (lf 1080990369708572840) (lf 5903624711100845686792) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10671562903) (lf 3424615) (lf 107763145932836) (lf 10671562903)) (node (lf 1466515) (lf 98967321215016) (lf 1466515) (lf 1466515)) (node (lf 1513271053890756680) (lf 135799082319884) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023603) (lf 7674485122781442850828) (lf 2023603) (lf 2023603))) (node (node (lf 1548429) (lf 16107266160) (lf 999907977518104646) (lf 1548429)) (node (lf 34638710399003) (lf 900814493675225112) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711950537) (lf 882793495881351200) (lf 16711950537) (lf 16711950537)) (node (lf 16980599021) (lf 8191020979543525720078) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1335435) (lf 3522841) (lf 7674584206371291693076) (lf 1335435)) (node (lf 8412526037914533249156) (lf 954862086377865268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194036617376) (lf 9150422825756193669166) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 64328208785445) (lf 16577511494) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1171471) (lf 3260741) (lf 10335813658) (lf 1171471)) (node (lf 3288719375) (lf 1117015862219309152) (lf 3288719375) (lf 3288719375)) (node (lf 1486246157188972610) (lf 846775145363636232) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788193594314408036) (lf 693629117995892744) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 7231970450385677025328) (lf 10330320810210796666888)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1062947927880466446) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 6493974566855176880140) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 1008913529116033048) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 900814494748966952) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 806241101328810020) (lf 1827035) (lf 1827035)) (node (lf 70927023841401) (lf 6493974567954688507918) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7674737328758622568468) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1144021520219095098) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 8265042163909842763828) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 16577708126) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812127763) (lf 3211601) (lf 103364830920736) (lf 1812127763)) (node (lf 62125695688745) (lf 1117024658312331376) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432133) (lf 135798813884424) (lf 14027432133) (lf 14027432133)) (node (lf 8855504637150434525356) (lf 7674638242969750470664) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416458905) (lf 3441023) (lf 1062946277673500720) (lf 12416458905)) (node (lf 1466519) (lf 109964048269376) (lf 1466519) (lf 1466519)) (node (lf 1745045) (lf 1062947928283119636) (lf 1745045) (lf 1745045)) (node (lf 2040055) (lf 8191147079233580695564) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 810740301231980584) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 9150449844055423057960) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690034719) (lf 11006828580) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926621089889) (lf 90169483231246) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 87971265249306) (lf 10134610055)) (node (lf 97318121808009) (lf 954873085252239432) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 9371954901322555981888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128745) (lf 7305541231908302716936) (lf 16175128745) (lf 16175128745))) (node (node (lf 1243039680132456466) (lf 3539287) (lf 8707863089876363362336) (lf 1243039680132456466)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989263) (lf 891789696731340812) (lf 6375989263) (lf 6375989263)) (node (lf 958563) (lf 108860778528776) (lf 958563) (lf 958563))) (node (node (lf 1319067) (lf 13087752250) (lf 891820486949388356) (lf 1319067)) (node (lf 3825541145) (lf 131955757547606) (lf 3825541145) (lf 3825541145)) (node (lf 14430036119) (lf 1062947928685772826) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 8707800028486463782924) (lf 8255135803) (lf 8255135803))) (node (node (lf 12953329817) (lf 107214062059566) (lf 12953329817) (lf 12953329817)) (node (lf 12953575611) (lf 1135006073687605300) (lf 12953575611) (lf 12953575611)) (node (lf 9371950412022486253726) (lf 98418102894640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3383707) (lf 7674737325460087685134) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 693635715065659412) (lf 548899)) (node (lf 1315106070263537698) (lf 878307492130979886) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 96718788228421268288241696) (lf 1144037462198173792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806307) (lf 936857579513495603) (lf 6778806307) (lf 6778806307))) (node (node (lf 7379454317793297612932) (lf 3244349) (lf 8191246166121964421146) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 1026938372113596502) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 9372063014101892137072) (lf 1646789) (lf 1646789)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3178861) (lf 108862657576996) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 131952670539816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360118984) (lf 806232303759261710) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859763) (lf 639588121490604044) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 16912572540) (lf 8707863116264642429008) (lf 52229017165851)) (node (lf 4228341787) (lf 9371729699350954491928) (lf 4228341787) (lf 4228341787)) (node (lf 1117015867253227720) (lf 936847139521822752) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104664527037) (lf 5903651735997144842254) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597603) (lf 3277083) (lf 7305703368091958116372) (lf 1597603)) (node (lf 3154452519) (lf 1080971125033140276) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 8486367060699206123566) (lf 581699) (lf 581699)) (node (lf 13134604253569890156580) (lf 1112511167710609488) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1216014783430770703) (lf 3211591) (lf 8707601881097975398432) (lf 1216014783430770703)) (node (lf 4228243471) (lf 1144037459983581280) (lf 4228243471) (lf 4228243471)) (node (lf 1925325) (lf 891811141637423112) (lf 1925325) (lf 1925325)) (node (lf 1639378441600868452) (lf 7674566185375712411656) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10330428900450345582600) (lf 3408249) (lf 8191237171017337569328) (lf 10330428900450345582600)) (node (lf 516147) (lf 131953073193006) (lf 516147) (lf 516147)) (node (lf 64327135043605) (lf 16577052686) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 7674566187574735667212) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 1423205656064114740) (lf 7084333443002902364200) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14967070931) (lf 882795694904606756) (lf 14967070931) (lf 14967070931)) (node (lf 70927023808625) (lf 7674566188674247294990) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 891794098670321684) (lf 2617319431)) (node (lf 31339370061833) (lf 1008911878976176192) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 9371810782835944980538) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 129750962896947) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403094675) (lf 3342673) (lf 8707745996286051516448) (lf 10403094675)) (node (lf 11216124835161333678120) (lf 1144046256076603504) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1679557) (lf 806229005090111500) (lf 1679557) (lf 1679557)) (node (lf 1974385) (lf 7231970428395444469768) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 13087473688) (lf 8191246184813662093372) (lf 50031738740763)) (node (lf 1368215) (lf 126456722931776) (lf 1368215) (lf 1368215)) (node (lf 16443416773) (lf 12013699092) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 7305757406889440149516) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293657) (lf 954855489308098600) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091061) (lf 9372062974519473537064) (lf 16980091061) (lf 16980091061)) (node (lf 69825364418591) (lf 135800692932644) (lf 69825364418591) (lf 69825364418591)) (node (lf 116061638510497148122693696) (lf 8191147080333092323342) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 7674584209669826576410) (lf 13356032135)) (node (lf 11342749833) (lf 1035937878545055816) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453641) (lf 9372026958916594040896) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081637) (lf 630578723212591112) (lf 16712081637) (lf 16712081637))) (node (node (lf 14295670933) (lf 3277151) (lf 10738466848) (lf 14295670933)) (node (lf 1080961229026328744) (lf 11544018974) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14966972615) (lf 936847138179645452) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 936823497874341896) (lf 1007667) (lf 1007667))) (node (node (lf 12684845197) (lf 13422911560) (lf 8707863109667572662340) (lf 12684845197)) (node (lf 12953526453) (lf 131956697071716) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 98416626499610) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 122055186694156) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008911880453079192) (lf 107215270019136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 1135009372222488634) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329633) (lf 1112496872717058108) (lf 70925010329633) (lf 70925010329633)) (node (lf 3211529) (lf 891790800135438350) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 7231844334202947633172) (lf 1204357)) (node (lf 99517413499043) (lf 1035935128356700206) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 1135043457082949752) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 999907980940656710) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171595) (lf 3350935) (lf 8707800036183045177370) (lf 1171595)) (node (lf 846773498580074636) (lf 1117010368419266646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399305) (lf 129754385539180) (lf 14027399305) (lf 14027399305)) (node (lf 876643) (lf 5903651732698609958920) (lf 876643) (lf 876643))) (node (node (lf 1253401) (lf 3309933) (lf 114360215797796) (lf 1253401)) (node (lf 101716973625493) (lf 12886310976) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 891790796242968590) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 8707529812508821061644) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165839) (lf 878294296514854936) (lf 1062963869859545168) (lf 52229017165839)) (node (lf 855787295844221082) (lf 837764099294576670) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117015867253129368) (lf 1112518861070893088) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089087) (lf 7231817309306648477710) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 7231970434992514236436) (lf 11074084997)) (node (lf 6912598055) (lf 878307492936286266) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 15369789605) (lf 13960110160) (lf 15369789605) (lf 15369789605))) (node (node (lf 927828394254614662) (lf 3490121) (lf 7305703374689027883040) (lf 927828394254614662)) (node (lf 855780697969049742) (lf 1080989267981631588) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925327) (lf 999897532694511624) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 7231862342004387381256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805780631) (lf 3506553) (lf 8191246178216592326704) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 123157382692916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308434414017740820) (lf 846758097833058324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 7231862344203410636812) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 954870333990141982) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559227) (lf 9371729708147047514152) (lf 12953559227) (lf 12953559227)) (node (lf 2072795) (lf 936838887815667748) (lf 2072795) (lf 2072795)) (node (lf 70927023743041) (lf 720654014295048206) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 8707863083279293595668) (lf 4764852231)) (node (lf 10920724719606218145800) (lf 1080969473014235200) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217821735768226848834) (lf 9150485886046581620800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1612353544697462822) (lf 1048627) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 8191246169420499304480) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 1144050657881211000) (lf 97318524526761) (lf 97318524526761)) (node (lf 1679501) (lf 806234502648332300) (lf 1679501) (lf 1679501)) (node (lf 70926083956785) (lf 7305793433487435923464) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1270064576834289691) (lf 13087604776) (lf 114361826410556) (lf 1270064576834289691)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 792718200235491354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623416) (lf 8707745985290935238668) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1297089473536073758) (lf 1008913530189774888) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4362592315) (lf 1116988376643207214) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862871) (lf 891811144321777712) (lf 140202833862871) (lf 140202833862871)) (node (lf 3252619) (lf 7305757407988951777294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 7674638252865355120666) (lf 40134926082057)) (node (lf 12416524425) (lf 1144024269602144328) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 8412724213885960978504) (lf 13490512069) (lf 13490512069)) (node (lf 16711983273) (lf 6936615357632695353352) (lf 16711983273) (lf 16711983273))) (node (node (lf 2080579607) (lf 3514795) (lf 96768029491236) (lf 2080579607)) (node (lf 1466419) (lf 105563719991326) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1112518859728715788) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 129751499767816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894357) (lf 14362435670) (lf 1062957272789778500) (lf 12684894357)) (node (lf 12953526441) (lf 139654083887216) (lf 12953526441) (lf 12953526441)) (node (lf 15101255833) (lf 738678307805233184) (lf 15101255833) (lf 15101255833)) (node (lf 16846119099) (lf 9396289548) (lf 16846119099) (lf 16846119099))) (node (node (lf 6644080675) (lf 117659288035414) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 1008911881190768704) (lf 17114325167) (lf 17114325167)) (node (lf 1585337444088807456) (lf 12616958003) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3326217) (lf 936826796409225230) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 87970862596116) (lf 1204359)) (node (lf 125906229502117) (lf 1144021519413788718) (lf 125906229502117) (lf 125906229502117)) (node (lf 7121298999747529801888) (lf 7084360467899201519662) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 55531981545509) (lf 1112518863621029958) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2195469) (lf 3547567) (lf 122056126218266) (lf 2195469)) (node (lf 1062952877763625100) (lf 1026943873429831776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 745551) (lf 806225706286743560) (lf 745551) (lf 745551)) (node (lf 137454793089250) (lf 7305604282303086018568) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 18143619751945) (lf 3482023) (lf 999889285820432420) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 15302230116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 936847138313863182) (lf 5839151123) (lf 5839151123)) (node (lf 8389566565) (lf 6936669403027247153164) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882882575) (lf 878307490654584856) (lf 14899216478) (lf 52228882882575)) (node (lf 1548349) (lf 1144008873956327454) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 16577200160) (lf 6376087579) (lf 6376087579)) (node (lf 140204511772894) (lf 8707556835206096961550) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 13221601413) (lf 3326241) (lf 7674728321559367811092) (lf 13221601413)) (node (lf 15503581351) (lf 1026927929907249210) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 9372062977818008420398) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 135803645722704) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3260747) (lf 96767761055776) (lf 1204243)) (node (lf 855780697969049742) (lf 1080990367493259366) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 12013600776) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 90169080578056) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268876937) (lf 3375485) (lf 114361021104176) (lf 10268876937)) (node (lf 1515671) (lf 109963645616186) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 891811142442729492) (lf 14295916693) (lf 14295916693)) (node (lf 991351) (lf 90169349013516) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104918) (lf 1080971123556745246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138605) (lf 9297969753449839362088) (lf 106115557138605) (lf 106115557138605)) (node (lf 2072781) (lf 999897534573559844) (lf 2072781) (lf 2072781)) (node (lf 70926889590849) (lf 7305649321597894688782) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 1062930884510711828) (lf 9597689991)) (node (lf 97318121824393) (lf 1135012668542779456) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 8855401031261475225664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128805) (lf 5239505895649074839560) (lf 16175128805) (lf 16175128805))) (node (node (lf 46732801122323) (lf 3408215) (lf 8191291205416773091360) (lf 46732801122323)) (node (lf 132503030849705) (lf 92369177608216) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376005711) (lf 846753699786547212) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 882780302345797640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660251) (lf 13087653934) (lf 7674737355146901635140) (lf 12550660251)) (node (lf 8120639541) (lf 131954818023496) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 936833390257528858) (lf 14430134471) (lf 14430134471)) (node (lf 8523849851) (lf 8191246158425383026700) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953329823) (lf 1080971124227833896) (lf 12953329823) (lf 12953329823)) (node (lf 4228341791) (lf 900818893063913524) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 999897535378866224) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326211) (lf 8191237152325639897102) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083657170950) (lf 3473719) (lf 7305757414586021543962) (lf 9740205152083657170950)) (node (lf 163834346553390) (lf 1026937276360065108) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027399367) (lf 9298240000213807661152) (lf 14027399367) (lf 14027399367)) (node (lf 16174882985) (lf 8190993954647226564616) (lf 16174882985) (lf 16174882985))) (node (node (lf 5838659603) (lf 3506533) (lf 7305793448880598712356) (lf 5838659603)) (node (lf 417811) (lf 131951999451166) (lf 417811) (lf 417811)) (node (lf 12396716473473078771784) (lf 16577036300) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007251) (lf 6051171644292049518604) (lf 2007251) (lf 2007251))) (node (node (lf 1548449) (lf 15301959780) (lf 114362497499206) (lf 1548449)) (node (lf 16711622825) (lf 8412471985918548705304) (lf 16711622825) (lf 16711622825)) (node (lf 16711950549) (lf 846775146974248992) (lf 16711950549) (lf 16711950549)) (node (lf 68727732019261) (lf 6936642382528994508814) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15235063971) (lf 131952939196528) (lf 15235063971) (lf 15235063971)) (node (lf 35738222010401) (lf 1008916279237279816) (lf 35738222010401) (lf 35738222010401)) (node (lf 15101321425) (lf 936856486645727300) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 129751902421006) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286727) (lf 3244303) (lf 7674539170375017906196) (lf 286727)) (node (lf 55528894308389) (lf 138551552737404) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 1144024268058640456) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101206689) (lf 13154312260) (lf 15101206689) (lf 15101206689))) (node (node (lf 756688309476966532) (lf 3440955) (lf 107762474844186) (lf 756688309476966532)) (node (lf 103915728511117) (lf 1135023667417153620) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 9372063007504822370404) (lf 14027399365) (lf 14027399365)) (node (lf 1117019166727536808) (lf 6936642379230459625480) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10268893319) (lf 3457383) (lf 7674737337554715590692) (lf 10268893319)) (node (lf 1482805) (lf 102265856147496) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 806225706689396750) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 8190993956846249820172) (lf 2056419) (lf 2056419))) (node (node (lf 846764701211852940) (lf 16107724912) (lf 129755660517446) (lf 846764701211852940)) (node (lf 4094124059) (lf 1135001674298916888) (lf 4094124059) (lf 4094124059)) (node (lf 15101141145) (lf 1112496870838009888) (lf 15101141145) (lf 15101141145)) (node (lf 139105067180221) (lf 8707529813608332689422) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597579) (lf 3162395) (lf 8707601874500905631764) (lf 1597579)) (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869298094524989600) (lf 9297996778346138517550) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134604257418382426180) (lf 108863664685126) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1215997190170861574) (lf 3293509) (lf 7231862355198526914592) (lf 1215997190170861574)) (node (lf 26941189316623) (lf 1117015865977405536) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 882803942382665736) (lf 1695949) (lf 1695949)) (node (lf 1639371844329750628) (lf 6051252706886319079432) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10330428900450345598996) (lf 3539315) (lf 103365904662576) (lf 10330428900450345598996)) (node (lf 466995) (lf 102266258800686) (lf 466995) (lf 466995)) (node (lf 8043744303020015894674) (lf 9529876494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 6936696424625011425292) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326807) (lf 1026927927625547800) (lf 122606352326807) (lf 122606352326807)) (node (lf 1423172670715281460) (lf 1008900885806055464) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1794259) (lf 846775147242684452) (lf 1794259) (lf 1794259)) (node (lf 70927023841393) (lf 6936696425724523053070) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3326245) (lf 8191246162823429537812) (lf 1105927)) (node (lf 31339370061861) (lf 900827140743299136) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 8855446060660679245876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134706081079493) (lf 15838576691) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 5570256915) (lf 3244369) (lf 7305793446681575456800) (lf 5570256915)) (node (lf 62126769446959) (lf 1117024662070427760) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712333) (lf 806222408020246540) (lf 1712333) (lf 1712333)) (node (lf 9298240007368015970476) (lf 8191147077034557440008) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12416393353) (lf 3211649) (lf 11812208688) (lf 12416393353)) (node (lf 1564839) (lf 117660629778496) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 1062930883906732052) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 8707655913298387664908) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 878300894658461736) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980123837) (lf 9298023796645367906344) (lf 16980123837) (lf 16980123837)) (node (lf 69825498701911) (lf 90168543830052) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089857) (lf 738668412804562958) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 6493992588950267789338) (lf 11208351879)) (node (lf 11879653541) (lf 963880284506996808) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 9371981922920320254016) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 7674476113383164837896) (lf 16711999689) (lf 16711999689))) (node (node (lf 1243039680132481045) (lf 3490139) (lf 122056528871456) (lf 1243039680132481045)) (node (lf 132504104607913) (lf 109961363914776) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448519) (lf 891811141905858572) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 891787501600555016) (lf 958547) (lf 958547))) (node (node (lf 10403094669) (lf 12886040640) (lf 8707800059272789360708) (lf 10403094669)) (node (lf 8120639529) (lf 131956428636256) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 10335182874) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114833147) (lf 114358605185036) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100813465) (lf 107214464712756) (lf 15100813465) (lf 15100813465)) (node (lf 12953575599) (lf 864793394579767354) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 882808885621522483) (lf 1843297) (lf 1843297)) (node (lf 3424519) (lf 8191246159524894654478) (lf 3424519) (lf 3424519))))) (node (node (node (node (lf 1161964990027153414) (lf 3358995) (lf 6051252713483388846100) (lf 1161964990027153414)) (node (lf 1315106070263562277) (lf 900815592314437678) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 96718788228421268019740704) (lf 1117019162968784998) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 936857586157355078) (lf 15504023779) (lf 15504023779))) (node (node (lf 900812294652502150) (lf 3277117) (lf 8707755000186771390490) (lf 900812294652502150)) (node (lf 130304812884133) (lf 1026938375871692886) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 9372081028500401651824) (lf 13490495625) (lf 13490495625)) (node (lf 7315742819) (lf 8707529810309797806088) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429708439) (lf 3195245) (lf 891802894763343908) (lf 14429708439)) (node (lf 93091568025198314593337364) (lf 11678351406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898670284) (lf 806234502782550030) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1728691) (lf 6936642381429482881036) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 16913031292) (lf 122059750096976) (lf 18144022421519)) (node (lf 8254906427) (lf 8855301930079440338968) (lf 8254906427) (lf 8254906427)) (node (lf 1008923978503880856) (lf 1062937480237834272) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549821) (lf 6051225688587089690638) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7158066364012550996100) (lf 3293467) (lf 7674638249566820237332) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (node (lf 13134604257418382180388) (lf 1062963873282097232) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 9961593105864873598982) (lf 3227975) (lf 90170691190816) (lf 9961593105864873598982)) (node (lf 11142112670088899641358) (lf 1144037463741677664) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679499) (lf 1112497968739041288) (lf 1679499) (lf 1679499)) (node (lf 139104396091627) (lf 8707583853505326350344) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84122774184073) (lf 3424633) (lf 8707746005082144538672) (lf 84122774184073)) (node (lf 417831) (lf 102266661453876) (lf 417831) (lf 417831)) (node (lf 1531287650685304900) (lf 98415821193230) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114357) (lf 8707583855704349605900) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 1144021517937393688) (lf 87421577519247) (lf 87421577519247)) (node (lf 1423205656265465908) (lf 8264925063722461151272) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 16846151899) (lf 1112496871106445348) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808609) (lf 8191075022739054264334) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 8707800032884510294036) (lf 4764803079)) (node (lf 10920724719606218145828) (lf 1008913531800387648) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670172895966150788) (lf 7822320312737077985344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 129754385612908) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3375445) (lf 107762877497376) (lf 14161191059)) (node (lf 1369155862660497448) (lf 1144046259834699888) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 15906480325) (lf 720652909616037900) (lf 15906480325) (lf 15906480325)) (node (lf 70926084186193) (lf 7305757404690416893960) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50031738707987) (lf 10604339230) (lf 8707755018878469062716) (lf 50031738707987)) (node (lf 2023591) (lf 131954281152576) (lf 2023591) (lf 2023591)) (node (lf 14295802005) (lf 98416223846420) (lf 14295802005) (lf 14295802005)) (node (lf 1693423836756623476) (lf 103363488743436) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1297071879269629976) (lf 954870334661230632) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 16980091053) (lf 810743601981456430) (lf 16980091053) (lf 16980091053)) (node (lf 69825364353055) (lf 846775148047990832) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162371) (lf 8707655914397899292686) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 90170288537626) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 1080973874818842696) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 9298276011418640646208) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175112393) (lf 5682236760618164142088) (lf 16175112393) (lf 16175112393))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7231916400593078714404) (lf 7822230218758660702340)) (node (lf 1080969475564880044) (lf 95668115193886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13893165199) (lf 1112503466565697548) (lf 13893165199) (lf 13893165199)) (node (lf 811091) (lf 8707863076682223829000) (lf 811091) (lf 811091))) (node (node (lf 1269901) (lf 13423370312) (lf 122058944790596) (lf 1269901)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 135800021843994) (lf 14430150809) (lf 14430150809)) (node (lf 17114816747) (lf 999876091680899084) (lf 17114816747) (lf 17114816747))) (node (node (lf 1335331) (lf 109964250415176) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 1144016571477246010) (lf 12819325087) (lf 12819325087)) (node (lf 70925010214945) (lf 891816092325429308) (lf 70925010214945) (lf 70925010214945)) (node (lf 3227913) (lf 8191291195521168441358) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7305631310497920057364) (lf 1335429)) (node (lf 99517413531813) (lf 1080971124630487086) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171377) (lf 1144050656337707128) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1062958370958917683) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3375425) (lf 114359544709146) (lf 1269899)) (node (lf 1062952877965025444) (lf 1135024763170685014) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399305) (lf 806221308240166920) (lf 14027399305) (lf 14027399305)) (node (lf 1007723) (lf 6493947543058389352456) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768341) (lf 3342701) (lf 936838891037130788) (lf 18143619768341)) (node (lf 103915996881045) (lf 13423181896) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 891811142040076302) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 81373255860236) (lf 8121131109) (lf 8121131109))) (node (node (lf 17044242358287) (lf 107213927677976) (lf 13959692368) (lf 17044242358287)) (node (lf 1126004373065261234) (lf 900814494077878302) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867118911640) (lf 10737836064) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023595583) (lf 7305604285601620901902) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 7305757411287486660628) (lf 13221568645)) (node (lf 11745435815) (lf 900827140340645946) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 9150620984139798331438) (lf 1728707) (lf 1728707)) (node (lf 130307497681093) (lf 13959618640) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 927837190347636870) (lf 3162443) (lf 7674638256163890004000) (lf 927837190347636870)) (node (lf 104465417232550) (lf 1117018065000661092) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695883) (lf 1062947927477813256) (lf 1695883) (lf 1695883)) (node (lf 139104396091621) (lf 7305649318299359805448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893321) (lf 3539321) (lf 8707755012281399296048) (lf 10268893321)) (node (lf 1515699) (lf 131953475846196) (lf 1515699) (lf 1515699)) (node (lf 1531287650685190164) (lf 846775146168942612) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443547829) (lf 7305649320498383061004) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 1008913529518686238) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 6862999535715749363752) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843413) (lf 936847139790258212) (lf 1843413) (lf 1843413)) (node (lf 70927023611969) (lf 6493992582353198022670) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764917767) (lf 3195179) (lf 122055723565076) (lf 4764917767)) (node (lf 10920724719606218129416) (lf 1080971125838446656) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 98530627489893313900199942) (lf 8265096213702441074752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 1466496) (lf 15504007367) (lf 15504007367))) (node (node (lf 1220629) (lf 3490133) (lf 8707755003485306273824) (lf 1220629)) (node (lf 106114751783085) (lf 1144052853146370172) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480269) (lf 738667312688955404) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200706608) (lf 8191237149027105013768) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1270064576834265106) (lf 1409163) (lf 122058407919676) (lf 1270064576834265106)) (node (lf 4362543157) (lf 117661166649416) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 806241100657721370) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040053) (lf 107761535320076) (lf 2040053) (lf 2040053))) (node (node (lf 10625756967207516225560) (lf 1026927928699289640) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 1144009974407479342) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862815) (lf 1112497971423395888) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260675) (lf 8191201123528620867598) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188972293469052934) (lf 3359031) (lf 8191147086930162090010) (lf 1188972293469052934)) (node (lf 6789194545579406164104) (lf 963886881576763476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 9372062998708729348180) (lf 13490512069) (lf 13490512069)) (node (lf 15369576617) (lf 7231763262812585050120) (lf 15369576617) (lf 15369576617))) (node (node (lf 1677910023) (lf 3375461) (lf 7231970443788607258660) (lf 1677910023)) (node (lf 434227) (lf 109961766567966) (lf 434227) (lf 434227)) (node (lf 53331750412361) (lf 9395658764) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 1062924287440945160) (lf 2023669) (lf 2023669))) (node (node (lf 1319061) (lf 14362894422) (lf 13154385988) (lf 1319061)) (node (lf 12953526425) (lf 139654620758136) (lf 12953526425) (lf 12953526425)) (node (lf 16711868617) (lf 792721498770374688) (lf 16711868617) (lf 16711868617)) (node (lf 9372081034554964132026) (lf 5682263785514463297550) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 319523) (lf 123156846174304) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1116998272247857216) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 12617932860) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 8707863079980758712334) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 720657312829931540) (lf 1335431)) (node (lf 6641602578041397330052) (lf 878304193998700596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305118384) (lf 9150395804158429397038) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 64328745918533) (lf 13288128563) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 2195469) (lf 3178821) (lf 999883788262293530) (lf 2195469)) (node (lf 8707709976289488437388) (lf 1035951072684589152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876623) (lf 806229004821676040) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 7674539163777948139528) (lf 1941613) (lf 1941613))) (node (node (lf 31338296188949) (lf 3359091) (lf 129753378816036) (lf 31338296188949)) (node (lf 9002857885867424759972) (lf 15436447846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 1112503466699915278) (lf 6107586579) (lf 6107586579)) (node (lf 8389566549) (lf 7305604284502109274124) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 900803497686532120) (lf 15838740588) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 6862999530218191224862) (lf 35738222026805) (lf 35738222026805)) (node (lf 6107586587) (lf 98417029152800) (lf 6107586587) (lf 6107586587)) (node (lf 140204511772862) (lf 84671925010446) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 8707745989688981749780) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1080971125435793466) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459212463588810818) (lf 8265006135112823734324) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 15906676901) (lf 1062971569863491678) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3293515) (lf 7231970441589584003104) (lf 1543675923)) (node (lf 104465350049934) (lf 1117019164512288870) (lf 104465350049934) (lf 104465350049934)) (node (lf 1794187) (lf 9127780360) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 738665114269679624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 3391869) (lf 8707863098672456384560) (lf 12416393365)) (node (lf 2023609) (lf 123157785346106) (lf 2023609) (lf 2023609)) (node (lf 14295916741) (lf 936847138716516372) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 738667313292935180) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104910) (lf 1144021518340046878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559221) (lf 7084387486198430908456) (lf 12953559221) (lf 12953559221)) (node (lf 1135030266031145164) (lf 1062947929356861476) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70926889525345) (lf 7674584203072756809742) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 9933160468) (lf 10134560903)) (node (lf 11879653543) (lf 1135014321366990912) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 8855446067257749012544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999717) (lf 5903588682303826657288) (lf 16711999717) (lf 16711999717))) (node (node (lf 46732801155093) (lf 3424599) (lf 8707800039481580060704) (lf 46732801155093)) (node (lf 132504104607919) (lf 11543969816) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465167) (lf 846775145632071692) (lf 5436465167) (lf 5436465167)) (node (lf 16174948529) (lf 7674737322161552801800) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618172539877081226) (lf 12080734260) (lf 8191246189211708604484) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 138551887888456) (lf 4362543145) (lf 4362543145)) (node (lf 14430134423) (lf 936847139119169562) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 8707754992490189996044) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910169) (lf 1116999921246863400) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 1008905284121002036) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161194654) (lf 11811577904) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3416479) (lf 8707745986390446866446) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728962057) (lf 3506487) (lf 103364428267546) (lf 1188989886728962057)) (node (lf 163834346553378) (lf 1035944475614822484) (lf 163834346553378) (lf 163834346553378)) (node (lf 114912455614601) (lf 9372026976508780085344) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711753897) (lf 8707502788712033533960) (lf 16711753897) (lf 16711753897))) (node (node (lf 5838725143) (lf 3539301) (lf 7674728330355460833316) (lf 5838725143)) (node (lf 1482931) (lf 138549069316126) (lf 1482931) (lf 1482931)) (node (lf 1513262256791076936) (lf 76974404296716) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 6493893502061884063756) (lf 2007219) (lf 2007219))) (node (node (lf 12684796045) (lf 15302418532) (lf 936857582734803014) (lf 12684796045)) (node (lf 9150449853405299277976) (lf 810742501127651352) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101239449) (lf 846764698862321696) (lf 15101239449) (lf 15101239449)) (node (lf 70926889492541) (lf 7231790287708884205582) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1017911383462019235) (lf 131954482970736) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221944865) (lf 1026930677746794568) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101321377) (lf 999906881429028932) (lf 15101321377) (lf 15101321377)) (node (lf 3293453) (lf 1062927585975828494) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286739) (lf 3260687) (lf 8707556838504631844884) (lf 286739)) (node (lf 1315079681179164706) (lf 139649520590974) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 96716463925156082222497824) (lf 1080987067414872160) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913040483) (lf 16577495108) (lf 6913040483) (lf 6913040483))) (node (node (lf 900803497552822404) (lf 3178813) (lf 882790197950447642) (lf 900803497552822404)) (node (lf 130304812916909) (lf 1144030866671910996) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 9372063008604333998182) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664419893416) (lf 7231790284410349322248) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10671546515) (lf 3506535) (lf 8191246171619522560036) (lf 10671546515)) (node (lf 33538930286613) (lf 105564391079976) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 693632411363393550) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056403) (lf 8707502790911056789516) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 16644137080) (lf 1062958372301406278) (lf 1302559)) (node (lf 8254890043) (lf 7084333434206809341976) (lf 8254890043) (lf 8254890043)) (node (lf 16711950489) (lf 891811143248035872) (lf 16711950489) (lf 16711950489)) (node (lf 16980598973) (lf 81373390077966) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335443) (lf 3195163) (lf 90169885884436) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1597507) (lf 7379562416274619760686) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 135802974634054) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1216014782356905990) (lf 3342661) (lf 7305649331493499338784) (lf 1216014782356905990)) (node (lf 34637904994319) (lf 1135030260728823904) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679555) (lf 1112496869227397128) (lf 1679555) (lf 1679555)) (node (lf 1639378441600868458) (lf 6936696422425988169736) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 7305793455477668479024) (lf 10330428896601853558792)) (node (lf 466983) (lf 105564793733166) (lf 466983) (lf 466983)) (node (lf 1744981) (lf 12013649934) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 7231844329804901122060) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 1080947482781679640) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696767540) (lf 1144008874627416104) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2056411) (lf 882795691481915428) (lf 2056411) (lf 2056411)) (node (lf 70927023841377) (lf 7231844330904412749838) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3375401) (lf 8707754996888236507156) (lf 1006706695)) (node (lf 26940786647049) (lf 954870336271843392) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 8265006138411358617658) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079461) (lf 15839158380) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 82814444134824463330082835) (lf 3260753) (lf 7674728328156437577760) (lf 82814444134824463330082835)) (node (lf 62126769446953) (lf 1135039056821846128) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906513101) (lf 1112467182681440268) (lf 15906513101) (lf 15906513101)) (node (lf 9298226494919463764140) (lf 8707655911099364409352) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6789122479188201341064) (lf 3309953) (lf 7305793462074738245692) (lf 6789122479188201341064)) (node (lf 1564823) (lf 123158187999296) (lf 1564823) (lf 1564823)) (node (lf 14295802005) (lf 1112518860265586708) (lf 14295802005) (lf 14295802005)) (node (lf 2023655) (lf 96766418878476) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 878307491728326696) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058221) (lf 9371810772940340330536) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 98417297588260) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 7231916388498450808846) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 7231862351899992031258) (lf 13355835527)) (node (lf 101716168319113) (lf 1008916280780783688) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 9150666030031676768320) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999657) (lf 8707493781512778776584) (lf 16711999657) (lf 16711999657))) (node (node (lf 14295408787) (lf 3539291) (lf 129753110380576) (lf 14295408787)) (node (lf 864788446912544936) (lf 123155503644696) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14966989007) (lf 891789700019830796) (lf 14966989007) (lf 14966989007)) (node (lf 958515) (lf 8707800026287440527368) (lf 958515) (lf 958515))) (node (node (lf 12684845205) (lf 12885450816) (lf 114362363281476) (lf 12684845205)) (node (lf 8120639513) (lf 136354475212896) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 12013748250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 936825696897597452) (lf 16980599019) (lf 16980599019))) (node (node (lf 15101075617) (lf 107214867365946) (lf 15101075617) (lf 15101075617)) (node (lf 12953575583) (lf 900822191598796858) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 882808893070671932) (lf 70925010329681) (lf 70925010329681)) (node (lf 3490055) (lf 8707754993589701623822) (lf 3490055) (lf 3490055))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 6493974571253223391252) (lf 1106053)) (node (lf 95119098552483) (lf 900827139535339566) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691421873) (lf 1144040760733057126) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 936857582130823238) (lf 15369789603) (lf 15369789603))) (node (node (lf 900812294652502148) (lf 3309885) (lf 108861986488346) (lf 900812294652502148)) (node (lf 130303739076749) (lf 1080981567642140758) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 9372081032898448162936) (lf 13490495625) (lf 13490495625)) (node (lf 8255283307) (lf 81372987424776) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429642887) (lf 3244397) (lf 8191291207615796346916) (lf 14429642887)) (node (lf 93091568007182266614972436) (lf 12081004596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1080987069898670280) (lf 846775145766289422) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9224480056518695862450) (lf 7305577262904345001996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165847) (lf 17046790270) (lf 999913475076243536) (lf 52229017165847)) (node (lf 8254873627) (lf 783720903766032414) (lf 8254873627) (lf 8254873627)) (node (lf 1117015867253227672) (lf 1062947929088426016) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980484285) (lf 6493947546356924235790) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 8707655917696434176020) (lf 9463472261)) (node (lf 3154436131) (lf 1135014320561684532) (lf 3154436131) (lf 3154436131)) (node (lf 811075) (lf 8265042160611307880494) (lf 811075) (lf 811075)) (node (lf 15906676963) (lf 1112518864292118608) (lf 15906676963) (lf 15906676963))) (node (node (lf 113811198828687) (lf 3375433) (lf 738678308409212960) (lf 113811198828687)) (node (lf 97318524477583) (lf 1035953271707844708) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695939) (lf 936847137911209992) (lf 1695939) (lf 1695939)) (node (lf 132507057873069) (lf 87970057289736) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268893333) (lf 3449251) (lf 107763951239216) (lf 10268893333)) (node (lf 417815) (lf 105565196386356) (lf 417815) (lf 417815)) (node (lf 1531270608053633044) (lf 806229005626982420) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549861) (lf 87970325725196) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 878294296917508126) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 9150368779262130241576) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070875) (lf 891811143516471332) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808577) (lf 8707583856803861233678) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543626759) (lf 3506473) (lf 114359142055956) (lf 1543626759)) (node (lf 10920688686960707141640) (lf 1026927930309902400) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 1612353544697692198) (lf 129750962987116) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 14161207443) (lf 3391829) (lf 882793496485330976) (lf 14161207443)) (node (lf 1369155863667154990) (lf 1135043458626453624) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 13758931085) (lf 720652914179440652) (lf 13758931085) (lf 13758931085)) (node (lf 70926084186161) (lf 8191201120230085984264) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1270046982769172498) (lf 13087522846) (lf 108864268189756) (lf 1270046982769172498)) (node (lf 2023575) (lf 136352327729216) (lf 2023575) (lf 2023575)) (node (lf 1761367) (lf 720660610760835098) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 846753704350023692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1297089471455674392) (lf 963862688562855976) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9298023808194401697964) (lf 864786797510000686) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105784551419033653416149022) (lf 882803945067020336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 96766553096206) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3473717) (lf 7231916395095520575514) (lf 1122313)) (node (lf 12416589993) (lf 1117002671837872200) (lf 12416589993) (lf 12416589993)) (node (lf 1477220814650114056) (lf 9372062987713613070400) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175112361) (lf 5903597689503081414664) (lf 16175112361) (lf 16175112361))) (node (node (lf 1237015) (lf 3440993) (lf 7305703376888051138596) (lf 1237015)) (node (lf 1080969475564880040) (lf 98966650126366) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14966972559) (lf 999897532962947084) (lf 14966972559) (lf 14966972559)) (node (lf 811059) (lf 122054918258696) (lf 811059) (lf 811059))) (node (node (lf 1548443) (lf 14228217940) (lf 999906878006476868) (lf 1548443)) (node (lf 12416622745) (lf 136355548954736) (lf 12416622745) (lf 12416622745)) (node (lf 15101255881) (lf 738678303241830432) (lf 15101255881) (lf 15101255881)) (node (lf 17114816699) (lf 129751768203276) (lf 17114816699) (lf 17114816699))) (node (node (lf 2617548835) (lf 116559776407636) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 900825490133680192) (lf 17114325179) (lf 17114325179)) (node (lf 1585337444088922144) (lf 999902483382517820) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260681) (lf 8707800029585975410702) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 7674566191972782178324) (lf 1597573)) (node (lf 95119098552453) (lf 1116999921649516590) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557105825) (lf 1144052855360962684) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162520133) (lf 1062958375723958342) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1155085) (lf 3408193) (lf 936833393478991898) (lf 1155085)) (node (lf 1062946280693858444) (lf 1135024766928781398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646729) (lf 806222407751811080) (lf 1646729) (lf 1646729)) (node (lf 15906726115) (lf 6936669400828223897608) (lf 15906726115) (lf 15906726115))) (node (node (lf 13745439023113) (lf 3285391) (lf 8707863092075386617892) (lf 13745439023113)) (node (lf 134702859460773) (lf 14228488276) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933395) (lf 891790799531458574) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 6051225687487578062860) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636696870927) (lf 783709907374686232) (lf 129757271130206) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 1026915283644481566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 12013797408) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577470014) (lf 7674539167076483022862) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 103364025614356) (lf 10000375941)) (node (lf 15503532199) (lf 954870335869190202) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 9298194936729743179822) (lf 1859779) (lf 1859779)) (node (lf 130307497681061) (lf 16577593424) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 927837191354310794) (lf 3195211) (lf 8191147090228696973344) (lf 927837191354310794)) (node (lf 96768768655502) (lf 1135032463510175844) (lf 96768768655502) (lf 96768768655502)) (node (lf 1794243) (lf 1112518859460280328) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 8191093033839028895752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954912905) (lf 3187075) (lf 108863462883376) (lf 88520954912905)) (node (lf 1564857) (lf 138550545711156) (lf 1564857) (lf 1564857)) (node (lf 1745107) (lf 846758101792555028) (lf 1745107) (lf 1745107)) (node (lf 16443416757) (lf 8191093036038052151308) (lf 16443416757) (lf 16443416757))) (node (node (lf 7010483411371519295630) (lf 1026927928028200990) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107381) (lf 7084360464600666636328) (lf 12685107381) (lf 12685107381)) (node (lf 2072801) (lf 936838890433151012) (lf 2072801) (lf 2072801)) (node (lf 70926889590897) (lf 6936714440123032567822) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 999880489727410196) (lf 4765048839)) (node (lf 97318121824421) (lf 1116998270033264704) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 8412670166292385923136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1048695) (lf 15503777959) (lf 15503777959))) (node (node (lf 29138736029715) (lf 3539285) (lf 108862389141536) (lf 29138736029715)) (node (lf 132503030849709) (lf 1144052856904466556) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 1112479277309526028) (lf 1695823) (lf 1695823)) (node (lf 16175177937) (lf 8707745983091911983112) (lf 16175177937) (lf 16175177937))) (node (node (lf 10404369013426501148690) (lf 1597612) (lf 129754989428796) (lf 10404369013426501148690)) (node (lf 3825639465) (lf 123158724870216) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248573974) (lf 882803943590625306) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039993) (lf 882782501369053196) (lf 2039993) (lf 2039993))) (node (node (lf 1297089473536073752) (lf 1035935127954047016) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362592287) (lf 837768498280611892) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 936847140595564592) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293443) (lf 103363622961166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989885655097350) (lf 3408183) (lf 96767358402586) (lf 1188989885655097350)) (node (lf 163831125229602) (lf 1008922877850550356) (lf 163831125229602) (lf 163831125229602)) (node (lf 110514274869385) (lf 9372062999808240975958) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712081609) (lf 7305550239107557474312) (lf 16712081609) (lf 16712081609))) (node (node (lf 5838675991) (lf 3391845) (lf 7305757420083579682852) (lf 5838675991)) (node (lf 483379) (lf 123155906297886) (lf 483379) (lf 483379)) (node (lf 62128917192783) (lf 12013633548) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 9127854088) (lf 2056437) (lf 2056437))) (node (node (lf 12684894349) (lf 15033524320) (lf 8191291226307494019142) (lf 12684894349)) (node (lf 16711688377) (lf 774706007527112728) (lf 16711688377) (lf 16711688377)) (node (lf 16711868569) (lf 792721503333777440) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 5903624714399380570126) (lf 2072701) (lf 2072701))) (node (node (lf 811043) (lf 123158389948512) (lf 811043) (lf 811043)) (node (lf 1581121) (lf 1135012670757371968) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 891820490371940420) (lf 15101321425) (lf 15101321425)) (node (lf 3195149) (lf 122055320911886) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 6493992585651732906004) (lf 1597575)) (node (lf 8412526040113757855906) (lf 878307492533633076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305118368) (lf 9297969756748374245422) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 64328745918501) (lf 13289021510) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 2195469) (lf 3195205) (lf 129752707727386) (lf 2195469)) (node (lf 1433647) (lf 1080987065200279648) (lf 1433647) (lf 1433647)) (node (lf 876611) (lf 806232303356608520) (lf 876611) (lf 876611)) (node (lf 62129722712165) (lf 8707556831907562078216) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 31337759285257) (lf 3391859) (lf 1062939680603734052) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 16107536496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 999877188910473230) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 84671790792716) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 900827138058944536) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 8265006123018195828766) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255135771) (lf 87969521131552) (lf 8255135771) (lf 8255135771)) (node (lf 1148555360443547838) (lf 693632416530776078) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 107762072190996) (lf 13221666949)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 1459221259681833026) (lf 9150449850652492824628) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16443547845) (lf 14898937907) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812111379) (lf 3342667) (lf 7305757417884556427296) (lf 1812111379)) (node (lf 1450033) (lf 1135033563021803622) (lf 1450033) (lf 1450033)) (node (lf 1925259) (lf 16577003528) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167116) (lf 7231916385199915925512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349897) (lf 3416479) (lf 122057602613296) (lf 101715631349897)) (node (lf 1564851) (lf 131953878499386) (lf 1564851) (lf 1564851)) (node (lf 1745093) (lf 999897533499818004) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 7231916387398939181068) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843072142) (lf 107213927809064) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 9297996775047603634216) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826911) (lf 11006271524) (lf 1826911) (lf 1826911)) (node (lf 70926889525313) (lf 8191093037137563779086) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 7305631313796454940698) (lf 11208302727)) (node (lf 11342766217) (lf 1144019867797536832) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 9150593972437638709312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081639) (lf 6051162634893771505672) (lf 16712081639) (lf 16712081639))) (node (node (lf 1243022086067363858) (lf 3473751) (lf 114359947362336) (lf 1243022086067363858)) (node (lf 106114751766697) (lf 98966247473176) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989319) (lf 846753703746043916) (lf 6375989319) (lf 6375989319)) (node (lf 132506990543024) (lf 8191246156226359771144) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10805797013) (lf 12080144436) (lf 8707755023276515573828) (lf 10805797013)) (node (lf 4362543129) (lf 139651399532616) (lf 4362543129) (lf 4362543129)) (node (lf 14967038151) (lf 936833392875012122) (lf 14967038151) (lf 14967038151)) (node (lf 8389615675) (lf 108861046964236) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 1135014319756378152) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341871) (lf 1026919682630516788) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161129118) (lf 12013928496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3514795) (lf 107761669537806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 3522871) (lf 7305793443383040573466) (lf 92919001325703)) (node (lf 103915728511141) (lf 1080980468130512980) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646791) (lf 9298276029010826690656) (lf 1646791) (lf 1646791)) (node (lf 1117024664420122824) (lf 78074452492296) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 8191237164420267802660) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 11544100904) (lf 1532083) (lf 1532083)) (node (lf 1513271052884099144) (lf 98415686975500) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056439) (lf 7231763265011608305676) (lf 2056439) (lf 2056439))) (node (node (lf 1220749) (lf 15436177510) (lf 8707863110767084290118) (lf 1220749)) (node (lf 1531963) (lf 837764098891923480) (lf 1531963) (lf 1531963)) (node (lf 16711852233) (lf 882793492458659872) (lf 16711852233) (lf 16711852233)) (node (lf 14020102025499227619436) (lf 7305577264003856629774) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1351717) (lf 136350985707640) (lf 1351717) (lf 1351717)) (node (lf 70922862567473) (lf 1080973873275338824) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843409) (lf 1062957276212330564) (lf 1843409) (lf 1843409)) (node (lf 3326221) (lf 9530507278) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548883) (lf 3293455) (lf 84672327663636) (lf 548883)) (node (lf 1315106069458231330) (lf 139651064365182) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 96718788228421268288241712) (lf 1117015864433901664) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181475939) (lf 107764153057348) (lf 7181475939) (lf 7181475939))) (node (node (lf 900812293645844612) (lf 3195197) (lf 7674737332057157451802) (lf 900812293645844612)) (node (lf 130304007577741) (lf 1008923977362178134) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 9298276037806919712880) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664285675688) (lf 7305577260705321746440) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14429642899) (lf 3539303) (lf 8707755005684329529380) (lf 14429642899)) (node (lf 33538661720085) (lf 109962437656616) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322191048) (lf 693632415926796302) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 78074720927756) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 16644595832) (lf 13288603718) (lf 18144022454287)) (node (lf 67624059232283) (lf 8264925054926368129048) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711753881) (lf 936836688792412192) (lf 16711753881) (lf 16711753881)) (node (lf 16980549869) (lf 666610818766503950) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597587) (lf 3244315) (lf 7231916391796985692180) (lf 1597587)) (node (lf 1368103) (lf 1026927929504596020) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 13134568224772871192612) (lf 999913478498795600) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1216014783430647814) (lf 3162439) (lf 7674584212968361459744) (lf 1216014783430647814)) (node (lf 3154436111) (lf 1135030264486920288) (lf 3154436111) (lf 3154436111)) (node (lf 1794253) (lf 891787497708085256) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517284) (lf 7305631303900850290696) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10330428900450345598984) (lf 3375481) (lf 7674728336952530599984) (lf 10330428900450345598984)) (node (lf 466967) (lf 109962840309806) (lf 466967) (lf 466967)) (node (lf 46734814781461) (lf 9530433550) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 7305631306099873546252) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326799) (lf 1080971123154092056) (lf 122606352326799) (lf 122606352326799)) (node (lf 1423205656265465914) (lf 6641611585233067819048) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1794203) (lf 882803944261713956) (lf 1794203) (lf 1794203)) (node (lf 70927023841345) (lf 7305631307199385174030) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3408169) (lf 108861583835156) (lf 1543577607)) (node (lf 31338833158153) (lf 963877535526600768) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 9150449853951027707962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 16577822828) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10134659219) (lf 3293521) (lf 8191237162221244547104) (lf 10134659219)) (node (lf 1369129474381430824) (lf 1135039060579942512) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14027432077) (lf 806225706555179020) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007367613317292) (lf 96766150443016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269787) (lf 10201686040) (lf 107764756545596) (lf 1269787)) (node (lf 2023615) (lf 125357211287616) (lf 2023615) (lf 2023615)) (node (lf 16443416725) (lf 9932529684) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 7231970430594467725324) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 900827139132686376) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 8265042157312772997160) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938719) (lf 90168544387108) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926084087873) (lf 7305703364793423233038) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 7305649328194964455450) (lf 13355901063)) (node (lf 12416524453) (lf 1026930679290298440) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 9298239982621621616704) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503794345) (lf 76974940848136) (lf 15503794345) (lf 15503794345))) (node (node (lf 12147957909) (lf 3162463) (lf 1062937481580478496) (lf 12147957909)) (node (lf 8855301943827497320616) (lf 92369580261406) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14027448463) (lf 1112497969007476748) (lf 14027448463) (lf 14027448463)) (node (lf 974931) (lf 114358336749576) (lf 974931) (lf 974931))) (node (node (lf 1269909) (lf 13087801408) (lf 936856483223175236) (lf 1269909)) (node (lf 94300641436780481642561560) (lf 139653010145376) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15101255893) (lf 16577151002) (lf 15101255893) (lf 15101255893)) (node (lf 16980599003) (lf 8707863078881247084556) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454617) (lf 105564660129856) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 1008908582655885370) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 882808889044140092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 6936696429023057936404) (lf 1138821)) (node (lf 125905424130211) (lf 1008913530592428078) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421857) (lf 1144046258291196016) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 1112503470458011718) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3326269) (lf 891797397205205018) (lf 1155211)) (node (lf 130304812884109) (lf 1080981571400237142) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712329) (lf 108863664611398) (lf 1712329) (lf 1712329)) (node (lf 893035) (lf 666607520231620616) (lf 893035) (lf 893035))) (node (node (lf 7895918115861830975622) (lf 3260781) (lf 8707800041680603316260) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 12483657786) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 882803942785318926) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121423) (lf 17047249022) (lf 129756331606096) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 810742501530304542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117010369560772760) (lf 1062937480976498720) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1139548161054703804) (lf 6936669404126758780942) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 96766955749396) (lf 10000343173)) (node (lf 3154436103) (lf 1144021519816441908) (lf 3154436103) (lf 3154436103)) (node (lf 1614019) (lf 8855337970971087274030) (lf 1614019) (lf 1614019)) (node (lf 15369789637) (lf 13959299123) (lf 15369789637) (lf 15369789637))) (node (node (lf 783713206178758790) (lf 3408201) (lf 7231916398394055458848) (lf 783713206178758790)) (node (lf 105015240155279) (lf 1080989264223535204) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794255) (lf 1112503466297262088) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 720650715760164872) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88520954929289) (lf 3473785) (lf 7674737344151785357360) (lf 88520954929289)) (node (lf 974871) (lf 109963242962996) (lf 974871) (lf 974871)) (node (lf 1531287650685304852) (lf 806241100255068180) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549813) (lf 720652914783420428) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 878307491057238046) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 9297942731852075089960) (lf 106115557187757) (lf 106115557187757)) (node (lf 14698569883) (lf 1112497970618089508) (lf 14698569883) (lf 14698569883)) (node (lf 70927023743073) (lf 87970459942926) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617368583) (lf 3522857) (lf 936830094944108564) (lf 2617368583)) (node (lf 10920724715757726105608) (lf 1035935129564659776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687899719) (lf 8855337980866691924032) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 135805524770924) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161240211) (lf 3424597) (lf 7674737335355692335136) (lf 14161240211)) (node (lf 1369155863667154984) (lf 1144050654123114616) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1941709) (lf 738667308125552652) (lf 1941709) (lf 1941709)) (node (lf 62129722499121) (lf 103363220307976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1270064574955216914) (lf 11275427880) (lf 891816088902877244) (lf 1270064574955216914)) (node (lf 9076653869361316282518) (lf 138551351017536) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232641372183) (lf 806234503587856410) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583224) (lf 7674728317161321299980) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10625756967207516225560) (lf 963877533915988008) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 1008901985586118702) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 1112496871911751728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 7231970431693979353102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666164743) (lf 3506485) (lf 7305703371390492999706) (lf 22541666164743)) (node (lf 11879653513) (lf 1135017070347386952) (lf 11879653513) (lf 11879653513)) (node (lf 1477224663142154248) (lf 9372081002112122585152) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16711983305) (lf 6493893499862860808200) (lf 16711983305) (lf 16711983305))) (node (node (lf 1677910035) (lf 3490145) (lf 8191147092427720228900) (lf 1677910035)) (node (lf 1080969475564863656) (lf 102265185058846) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 999913480378695822) (lf 1062947927746248716) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 679987) (lf 999873892657643528) (lf 679987) (lf 679987))) (node (node (lf 10805747853) (lf 14228676692) (lf 129755526299716) (lf 10805747853)) (node (lf 16711622837) (lf 138554572243056) (lf 16711622837) (lf 16711622837)) (node (lf 16711950551) (lf 806234503990509600) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 1062926486464200716) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 116561320181844) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 954868685662224448) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450596896) (lf 1062952878165819452) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293449) (lf 114358739402766) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 8707583860102396117012) (lf 1138823)) (node (lf 125905424130181) (lf 1135014320159031342) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 6862999539014284247086) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520101) (lf 1062958371697426502) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 2195469) (lf 3440961) (lf 8707863086577828479002) (lf 2195469)) (node (lf 1062952877965025420) (lf 1144031966183538774) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647235) (lf 1112467182413004808) (lf 647235) (lf 647235)) (node (lf 16846266603) (lf 7231817306008113594376) (lf 16846266603) (lf 16846266603))) (node (node (lf 18143619768329) (lf 3441009) (lf 122056797306916) (lf 18143619768329)) (node (lf 134702859460757) (lf 15033794656) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107619411) (lf 1112497969141694478) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 6493947545257412608012) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 878297595049787416) (lf 1062971566440939614) (lf 52228882915343)) (node (lf 1126003273486450842) (lf 1035922482899238942) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8255168603) (lf 10738393120) (lf 8255168603) (lf 8255168603)) (node (lf 14093884496544902398014) (lf 8191048001141289992206) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3293473) (lf 7305793440084505690132) (lf 11074117765)) (node (lf 15503515811) (lf 1008913531397734458) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 114361222824016) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600842271574514024582) (lf 3244363) (lf 8707655924293503942688) (lf 7600842271574514024582)) (node (lf 104465417232526) (lf 1144039662764933220) (lf 104465417232526) (lf 104465417232526)) (node (lf 1925315) (lf 9127223304) (lf 1925315) (lf 1925315)) (node (lf 139104396091597) (lf 8707601867903835865096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094446217) (lf 3219847) (lf 8707800048277673082928) (lf 101715094446217)) (node (lf 1515687) (lf 105565599039546) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 882803943187972116) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040562678857908) (lf 8707601870102859120652) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191075032088930599054) (lf 1080950781316562974) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107373) (lf 7379508369780556333096) (lf 12685107373) (lf 12685107373)) (node (lf 2072789) (lf 1112503468176310308) (lf 2072789) (lf 2072789)) (node (lf 70926889590881) (lf 7231862345302922264590) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 79187223900077411688054791) (lf 3260715) (lf 129752305074196) (lf 79187223900077411688054791)) (node (lf 92919941079177) (lf 1116999922857476160) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 8265105220901695832128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108012517094375590) (lf 2023552) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46730922074131) (lf 3359063) (lf 891800695740088352) (lf 46730922074131)) (node (lf 106114751783081) (lf 86871619387416) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 1112485874379390988) (lf 5436465223) (lf 5436465223)) (node (lf 16175177905) (lf 107761266884616) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671579283) (lf 11678081070) (lf 12617515068) (lf 10671579283)) (node (lf 3825639449) (lf 125357748158536) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 891811142845382682) (lf 14967038163) (lf 14967038163)) (node (lf 2056315) (lf 7674737324360576057356) (lf 2056315) (lf 2056315))) (node (node (lf 10805829785) (lf 1080956278874701864) (lf 10805829785) (lf 10805829785)) (node (lf 4228341807) (lf 864790096044884020) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 1112503468981616688) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3318163) (lf 7305793436785970806798) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989886728839174) (lf 3424567) (lf 7231970438291049119770) (lf 1188989886728839174)) (node (lf 163834346455074) (lf 1026937272601968724) (lf 163834346455074) (lf 163834346455074)) (node (lf 14027399367) (lf 9150666047623862812768) (lf 14027399367) (lf 14027399367)) (node (lf 16712081577) (lf 7674485120582419595272) (lf 16712081577) (lf 16712081577))) (node (node (lf 2080563219) (lf 3457381) (lf 103365099356196) (lf 2080563219)) (node (lf 417827) (lf 125354929586206) (lf 417827) (lf 417827)) (node (lf 62128917192777) (lf 9396215820) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 5903597691702104670220) (lf 2007267) (lf 2007267))) (node (node (lf 1319053) (lf 15033983072) (lf 8707800060372300988486) (lf 1319053)) (node (lf 12416524441) (lf 7084306412609045069848) (lf 12416524441) (lf 12416524441)) (node (lf 15101239497) (lf 846764694902824992) (lf 15101239497) (lf 15101239497)) (node (lf 70926889607277) (lf 6051198666989325418510) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 11208532131) (lf 125357413204068) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583857) (lf 1144019870012129344) (lf 70922862583857) (lf 70922862583857)) (node (lf 15101321377) (lf 1112497972765573188) (lf 15101321377) (lf 15101321377)) (node (lf 3244301) (lf 999877191192526862) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 7231862348601457147924) (lf 1204363)) (node (lf 8412490009117514285188) (lf 900827139937992756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305052832) (lf 7084387489496965791790) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 59930162274341) (lf 13288529990) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 918828891447050372) (lf 3227973) (lf 1062934183045595162) (lf 918828891447050372)) (node (lf 4228259887) (lf 1080987068958376032) (lf 4228259887) (lf 4228259887)) (node (lf 876635) (lf 806234502379896840) (lf 876635) (lf 876635)) (node (lf 68727060930661) (lf 84671522357256) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 31338296188937) (lf 3424627) (lf 11006902308) (lf 31338296188937)) (node (lf 9002839869819446395028) (lf 16912842876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 999877190588547086) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 6051252709085342334988) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 954870333587488792) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 8855446048566051340318) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696389844703002650) (lf 135800424497184) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204243140798) (lf 6051252710184853962766) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 882786899415564308) (lf 13221798021)) (node (lf 22542605918217) (lf 1135014320964337722) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221260487139394) (lf 9371810779537410097204) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547813) (lf 14899634270) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570207763) (lf 3178833) (lf 8191201133424225517600) (lf 5570207763)) (node (lf 35737416622121) (lf 1144040762276560998) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226382986) (lf 98415418540040) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368016167084) (lf 7305703361494888349704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805780617) (lf 3383707) (lf 129754184122416) (lf 10805780617)) (node (lf 1466535) (lf 138550948364346) (lf 1466535) (lf 1466535)) (node (lf 2007253) (lf 1062930883168067604) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 7305703363693911605260) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 878297596123529256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 7379562412976084877352) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 12013830180) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889394241) (lf 8707601871202370748430) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 7674566195271317061658) (lf 13355786375)) (node (lf 101716705222821) (lf 1144021520621748288) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 9298167925027583557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128777) (lf 7231754255613330292744) (lf 16175128777) (lf 16175128777))) (node (node (lf 1243039678253408274) (lf 3490135) (lf 936836692013875232) (lf 1243039678253408274)) (node (lf 132503030833321) (lf 102264782405656) (lf 132503030833321) (lf 132503030833321)) (node (lf 5302181903) (lf 882803942651101196) (lf 5302181903) (lf 5302181903)) (node (lf 974965) (lf 8707754990291166740488) (lf 974965) (lf 974965))) (node (node (lf 10805797005) (lf 13087703092) (lf 108864805060676) (lf 10805797005)) (node (lf 8120705081) (lf 123159530176596) (lf 8120705081) (lf 8120705081)) (node (lf 14967038103) (lf 999897533902471194) (lf 14967038103) (lf 14967038103)) (node (lf 8255266875) (lf 891789700623810572) (lf 8255266875) (lf 8255266875))) (node (node (lf 123708011454623) (lf 1144021519011135528) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 1116991675178090548) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918370892693662) (lf 16577331248) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3547567) (lf 882783600880680974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 3227961) (lf 7674728324857902694426) (lf 110512261111943)) (node (lf 97318390243469) (lf 1080980471888609364) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 9372063005305799114848) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122792) (lf 639585922467348488) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10268893331) (lf 3408231) (lf 8707745998485074772004) (lf 10268893331)) (node (lf 1466531) (lf 95668786282536) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756686) (lf 76974404853772) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023651) (lf 7305550241306580729868) (lf 2023651) (lf 2023651))) (node (node (lf 1548437) (lf 15436636262) (lf 122059079008326) (lf 1548437)) (node (lf 4228358203) (lf 864785696656195608) (lf 4228358203) (lf 4228358203)) (node (lf 16711852185) (lf 882803943993278496) (lf 16711852185) (lf 16711852185)) (node (lf 14020102025499227619388) (lf 7674512145478718750734) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 29139809902627) (lf 136352529481848) (lf 29139809902627) (lf 29139809902627)) (node (lf 70922862567457) (lf 1117002670294368328) (lf 70922862567457) (lf 70922862567457)) (node (lf 1843361) (lf 13153894451) (lf 1843361) (lf 1843361)) (node (lf 3162383) (lf 6493947549655459119124) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c92b82970f0e2b1492a41bfa4be279c55481bf03d1279e0478021001e1f1452c89e70e5e1cb43c38221053149261e183cb24910c8617d832094030aec2a0853f249e05e4500525f8f561eb4524523785fa48da92ec7630f1d28065008974a4b709443a79259909624644974a018f821edc52c8ac51401495e1708980a4ab023c010800f05221aec1104a01a4ae2802562c2fb06d20c7252cd25514b128062db808f0042003c5008ac505220a5c35a8220a4af16dc50082e11589493e049808f249e060a92ac7c10f561f1452e89e714a21d8c929c6b90f1d4946359878ea49f16dc920524d8616492e43487db12521d3a924c9e70f8a27ca920d243077e4902923c74f061249169168928a487296455287b9149129663db87c514b149064f987b7140106ee1f981b4836f06dc1a281ba8fbb14443ee88d30a5d48fe0e6923d8fea24dc41841bf87e606fa91dc3e7084148e62fe85ba9037206c093523787c20e420dfc0930122042c0df523591ba240e48c8902923724f440c47e18fc2246c3785233a41a205a918d22d1031225644a922d927a21a2550c76d0f3921ce3f088730661212644b892d109123f649f88fc929f048c19891cf102d206e40d892d112d0aee4a782bb154248b2917c7c70f5e2972916c98d0f5e1e8c4ba85b5131148ae383834ea4530d841288127244b212c48c881c9543489455082bb12ea1eec9148763131148a61f39216a44f1d0c3cf40ff897612cc04980910046008400b800f0bb203fc0ed81b4a44b2a8415d86c90be607941f389850eaa108420e896d077e0ba2449c8930809488e2c28984a443125490fc13f011148763b192178e861e6a90ac46519512a8615d8aa1242a17cc4b6c74312d9485690e82bb0d920bb45508985096612ac0118017001e16142bc856f242e16044b1844508b625a416292151d823afc2328ebc9543258c3e3897494ab29543e38aa0a43b0aec36484b30956486e2478ed092db0fc43cf42bb896612ac15d896d2433123c36d8ed18bfa141240fc7dd103d25b64b68984837f17540df4e638a7a11124bec2fd0e861db4386496d929e26044b6800f002e19d44be80891dce12ac0118669088e3b5c259865d08ba3b842328e6292fb25b433a865d0cd215d42bf897d1cc5397e288852a93371cf410a497d802e12cc22e84ab001e008c22380871cbd25b600b84b30cea197422e80230cd212ac00784471da2266c2ba857f12da398a4bcc79b12e30cf4386496d92e225b44be8979089e10e48af499ba42a266a768c07112d10c6e17d831a863f0bec18f42bb85763b444c05217802e003c769521580e2251a909c2a11f81484600b800f241f04e4044520b852a0ee41104ed1a4223b42769c495010d3b467698ed1096612ac0488023002e003c0418957130a25f43348675088e25e422e89692416113c4b8856912da10e473982a11d79482e0488e7505423afa768c4b30956008c00b800f130a19a433a85750afe111c22e8ed09da712cc25580910046005c0078985129e255c334865d0cea111c4bc897d08ba25a403889470aea15fc4b8896d089e10e47eb82a122493b4604389691cbf25e44be897112da10e42278ed0955f23f449f881693af23f449f8844936f1ecc52849a58d1e1a9215dc4bb096612ac0488023002e003c90784631cbe1d1411c82bb07c60fc41f7921113ae2b045288ac9136e196c9058447155e2a742c285790ade02244d28a7d151a178403884390b923b4a908c65d1309483e4c089851cc719d44b44e5f81220ad472f8e631301483649f88d6a4171efc3d98ac515920fc4904c7630f35398e33489849cbf118c34082d512a50ade7318e5f08ca398215ac2b506860ada409c91510250c6617d831899130bf43b4839688470bf41c8441f88460cd420f4c8798ca321c3d38c8898132fc43d68c08a40f0f9c3ce52058aba116a901c08f051a134c01b809e921b243444fc925113d48061a1841a8aab1cfc2aa51a5807246928ffc2ab0662217c496887688bb10c422e51fd811e00e4266809e959f2b3c55087b314a90dde1b8837703d147ee13f809e81ff040407f85d9097600aa8fcc091016547de04c82cb23eb1fd449b8862846b024405880b3010e021408583ef06ee08d28d7c08f235d47ce49a88508fa302643fb87d1113e10f28f8c0db07552166213861f08791f5e3eb8858a3df1b6428551ed884e10f410491eb914621064758840a3d3139c15d51e787de0d3a8f2c93710a5478e05391b3a366214a8d6d1ad0131478612291df88ce47760258076a3b7006c00991d984de021a8ebc373084147562a886f111b2474e49e891c914f24d445351d18d1e1a8a8e7c93f10e547361308086a39704640e651c990a224d43f951c780a2029a8e2c269010d470e1f987630729470605391bf893609da8dec7f3237724d43ff51b9825e0d3a8dbc935104546d641291b3926e20028d8c91111d61fea8d7c4c7013d46b610391ab8fee20fe492883ea353139c059450f895212c4283450d8a1a128c28748ef91e223ba8d3c5110aa10e563a185d30f3908d63a28235069d085e1f6876d0729083e1078217005546962668446a3471d0c8d0c2390cad467e302862484b709b412d834ea33b019c230440786a60e6c20342158c0a1932106c20d042a00aa3a5c7390e95302e39c873d1815) (ReplayFast.packedGroup 6 0x13c415e841f21a617ac931526f8122452c15e84d51eb6498449b8863059a0b3c14e823d016e003400d80591dbe091404c91070ff623ac446926d87560c0c14b821aa4d70164058526989b217cc8be526789361a948be526589361a9486952638dba316a930c7f51216126c35280991eb5497e23582450a020b3c927d073118d490e24d922e9f231d1c3a185d69ef7132492784cf09b213d426d849b093245cc2f5916b0bc6129c251925f248601947ed8fa50aba17640c2819f1f2202643fd87f311d624d448888230d4a1dec7e7817f14ee3dea92fc4a7094615742ec925f034e1344792525f89a23bf2921c4a50946490a929c3030441493e26b84c922bd49360d381af20b9288604b80bd144120a648a8828a497026c3f99249926a208c923c38302a1490e23e9204a4831fec04b522f8d4a488e8d8809a89571294255920986020bfc01551cf847a0b3a839c8eb10cd3e360d385d8959f2b3c12e834e959f09c409b8088959300f4264854b08892b160d081a5069d0856115821495830274554d1b10d45177e47589108bb7177c25785da954b12c425c85d895431d0c1f68aa08f3b1d0c3ce42bb85f60aea1c8c2fd07212a760f791ac8fff1ffc49a87e6917b22f42504a8d913a23024f6c09909f60fae3fe889111910e461f58390931b0dd41f3841a9313123c283496381321fdc03b8947924a1faa44ac937121512ee44a925681ff450c07f8021131112ce33b859081ff26340e0897512c603fc4a381c513da252a07fca8d12c626343ba84bb095603fc2b585ba81ff12ec25980ff07ce175a546c1c1012602440db8a8d1295258e4c6897512c61efc8a1498d931a17cc546498d931a252a549c26904350e3e17a838e931b07044c689ed12c5294619c8335036927b6049809114a126360e091430f4e27b4927898c93db252c8a187b9030a488c4f64a8d812602445469073030e3f22546c093012206240c88f8c951316640cb814e95030d142104a7d83ca107a53bc0bd029d29764fe809894ab200444ec937113929461f28421067206d2524c7f3012d28860a78a05a36e1fca500c097087627f63fe8891114927e64558925100527ce8de80a493db252c0e1894693cf04e404249c981b6495a440c93f11011d4639c8750930b0fbc15847db8e722972010c5b500411e6e1a2814486f318b4386430b81f614442a940218fb60de418581bf0fb60de44e487410e4a199401184bd004219c43cd49818e860f9c904437987860de24bcc6d10d9a463a438c2f30e2e21c24b8c55d0bb1254e29a870c8fb70de43c587da90e31ce41ac92468fb706fc33b87db0e8621c23edc1bf0cee1f6c438c871130921a609f80848fb7008c25e8021037e19b4330879b8c221d8c3cd89710ec612ec259879f154a1e6a1bcc1bf097a12ec0118021003e16dc4a983790e4a19dc33887db13022a744bc886913f126064c0886912f229243d88aa88fb71c943b187db0a46155c3cf486985ba106c1f38868930312ac25e86c10f1e27cc3b187af1409254e4c281bf12a627241b8898107ce106c16e89e69393272454e8ac10f8a29424e4ca5513921f0452449e792a627f44f987c113f127263e187c51539256e396925092a7254c0df89c9130a256c4ba49c986e20f9c4dbc2e30835254e2db81bf12a60b8c20f81e10cf2164a4a9c953159d26064f387c10f562b22185c97914920c2c5544979a45e26dc564486992ea26343d789808fb71d0c33286710c2225e2185c7b115390aee1b680e7063906fe15d81bf12b60c2a0dfc2bb061621a43ed81bf13da1eac4e483c1140927c639c8715234e1d3c46bd25311ad27b61b983e7139b0f0c20e49c986e6107c20e83e7158927061258331239e2112434c86906170c2c4ba4869857621a44adc7c512c5254e92f924890e325d43d5898c90d307840df47db85760c2c9218a0107ce06fc1b981e124821072185c1bf0576078c18585b5011e024c0c18a81077e254a185c5710af6034c073830b0e2a1c5c510430b93821ce418589c914ba2732185c9c112b61ce4179830b0fb60e6492647db85e61ce42da87db24960c323edc73903fa080c52e808f152627c454487b505321ad4546430b85e61ce4047874f12521f6c434830b061a0e640fe820313da29dc2da82990d6a29f23efc7df10e127061b183591381495e179830a95a71f6c569479f8e861e7a569c8cd0a5d2976288874f0a5e24a452cc93d11991e7e3b18798837f0aec0df879f24ae29649318ad30f722974049808f03ca060c1df8a0494b30aec3cf9257037e499456987b90f6a2974564926103ca0eec52c841ea4c3007c0079260a4cb0aec92b92638f422622930c5b301d5496e17d83bd06d21cbc18e52578b6a06fa3cfc1bf0f3e1d8c3a185f30f31494e49f89268f3f1d0c0df925307ce17cc3cf525586c61ce492d525385762a064c487b912c5212e48c884a94fb2a043da8a7ca49f024c04885d3036d492652e87c5155124ae496892a954b0fcc2ab85d89403280455487a1154928063db87ab15a5279e54e87a9155106fe15d801f001e28040df817f02e603ac25584bb0b761cbc924925f13ce27cc5248aa90f861d8c9298a9ca493107c1b4841d07ce25d4562c7c10f562b2452cc2e1140906fe15d87491402163425584bb0b76024c0479249030606fc4ba87c112a6)) (q (ReplayFast.packedGroup 6 0x111a48dd179119b13648bf438192362332059c3812296490c7a480b302ee42f282ec1851e370a8405140b3870202cc7e8914b24863d2424d8f1b126a24243524f57817a037278dc82302fa05ac8199079030e1f223fec4c30c02141a1c0c38102ee1ff2786c2bd056a250e1508b0a870302cc930893710c60e044a14bbd8ed20e4a4a2c4bf10d710d438647fd8ffa25140598bbd07f6126c166886b1eae218a5dec2a11fcd25160598fa724ca242c49b8863128a2ee615082cc8ffb02cc3fe83fb24c224dc4318943859a126c4a186a5122223ac3fd809b05423bfa4a1c2a11fc9221e49b8886921f2ef41cd8bb891170dcc20c486b870621ac1d38851126a2212435c49b24e1214e8f989088f93126453b40b38f9205dc05947c98f92243a41ac13501091f26059849b09321f240c2819d106a1a947ad924b211520d6488927d11d6490478d47c991160e061fe92788167126c41a80b32292452c85e86a5121624dc4188943229e100c2f487c90b960742059c0b310d620d424d838107f6214c0c2905d1e1a42247abc93712161a947ab5089812220c443181cb03a20b3414e91a900b242242f4816b211d422676e90890232058c8214f0d90d620d41c08853030a0fec24d849924fa499c3528f0d03a220c449b8825029e02f4923c17d2089417624d91770d4a49f40b5908690a70e041fd886b0122135424d80b5053a0b3443189371216214c35292771eaf05ac845438190d64994484890b126a24dc41188631eae06141c0816b20b93d5e04884d5016a0a747ab486b90d6243e8a592431e9121ae41a849b0ffa0fec445818510d6243c93386a51eb6026c3fa893710623c340e8490f87f6135448589371062218c0e582cd053a1e5c4874f0d8bd24612487c91111d61fec04d8f1b1cc204640b38f0c9117024426a849b24c224dc43182cd059e0a7405b800d00360164924823d057a243c488891511d6222c3fd809b1cc209149368f3290d71ff441a849b028e49340c292471eb621ac352524d87f6126c43592498d4a49ba435c91111d61fec04d8f59031249f241ac86b2296024426a849b0d4a242449a8851106a41e40d785ad016202d400c829d02b60df413c4835893621ac8a586a5121624dc4318909126a208c41a90bd0122135424c914f08060b3414e817d016a40cc0c28a7690d720d405984d5093649240c281b3035e21ac1fd924d2116421c35284c7121624dc41881d10bc62622926c3fb057a108c1c1841f166d21ae4359249906a49241fd80910166135424d924d24c61a9470a91772116131c2d680b1016a006400e815b097e0fa43b78392a4c7024405a92851215493604884d5016a0a741668863126e221c41b524981221354932890b016a24dc14e88631eaf0b344a2c3fd21ad20d624d8835229648bc7a44835812202cc24d84990ffa0fec41a8185035e491c7ab8f1b1eb61a94484890b121e24d449b8915104620c4431888b029e072c16682cf075602e405e829d06063c344a292491cc125160888245128a3cca923c7fd07f60244059849b0932026c3fd87f30fea23ac49a89371222219c446882310621a9416682cf0756072c8bb908b053a0c0c0a78a21017241149238edf249301648d45247822209148838945807649fa41ac7fd07f6024426a849b24c2251449b8863059a0a7405b8019106a3c6c7ad85ad02b61a941be8f27921e0e9c74cc915111525163fe83fb093620d47ad86a5121e2454445883787060e9a41ad24324dd1ff693292231e4d067e44887fc8167126c26d926301663f947e886a5121224d441184db106a3e9c26d84d91fc6067c7c98185070120d626d83fb121624dc418818503a217ac7f440b3a4c6061426c80b3034e06748a4926724fa42221c0c499248d02ce9318185093602cc8a590bd0d4a242c49b8831229e17ac20181d08167136426a80b321a2499c1fd890b126e218c166829d07023b743cbc05923f10e0605984d921a2499c1fd890b126e20c48be9263030a490c7ac81cb023205f482140b3a4c606140d780b31d320fec24d83812116423c35285eb121e074436fc91510690e0624d849907024924352438187f6136424c91851c2e384c2f581d1106220dc49b88eb104a221c433894502a2053c1d582cd059e1f241c08387017a03041148249048a1e5c93d86de9d33498c435c18509324994924924c8167498c0c281af10d60fec941809109aa126c8458e990d4a016448580b3250b24dc14e886305994a0e1fd809109aa126c93e86a51dbe0164059829d24ee0b34940c851126a218293fc54101d549f624c9249a4922422435d26309aa4994753924d1212016449a885124ee47e236fc87710d60cc436f830ca4f724b44a05279a30a490c7af5263a4c6461a93bc49b053a49c61c18278a4d316842ee526389b63f9c938808f093649a4352890b126e218c26a926324d63b2c1fe82cd053a02d2935c08f24d5498e938817724e2126c93486a5121624dc460886324c642f42f584030a020b3c231846b048a451487a9275885e133401c9274a4c70af420f849b24d21a94485893724e2023c43184d507fa0b3414e80b7001a007446084d909e2134493b850108c611ac93185f31cc6456a93bc5eb21a949d63208446a4e702449355271a4d2490c7ae526989b63f948a583fd24de05dc8a583fd24d2) (q (ReplayFast.packedGroup 6 0x10ea982c13f0115216e42d827690a707bc30f827710a61a8a42dc85b11794c0e45d88fea60309bc17652ff89d6019414e80b68333066443e412f825e24b22a5c4c9007a152c22552fd8d1e205297dc59914414b7e02280a4a5970114053520589d6019405b51fba376469e15080a8977b1a3c1508278959f177449fc76d07da0e4a49ec197151224ee00080a4926f11f422e4935800602aa496c25904d60d3a492c4eb00ca02c2491c0450fe646ec05349218d1e0a8448fc0a7000609da48ec2a1238d246e02289198542029a47bc02f159d08d602c823491eb135c96548f1884e4b7a185c73f0615085639e821491d713a490248e7811e47ea327c73d0c9d194639e86508c9b1cf4326443b884e10ea21fc427087d10f6213843c8aa31cfc2a848e58e7e469a3a6c7390e991d3e39c874e8aa71cfc2a947958e761e52228c42908a1115e214845688ab10a422a430985e60c22186c2f30619114e2148452880f0f4420348cf85fa2ef2466c91b1133135c466484f9132213a410c899104121fe496887e8fcb24b43f24057925a015a448c92d119d1f6644887d8911f2244447485b9122216a421c89110852026448880890ef24dc43b47cd926e1f3241ec937107921ee478887a8fa723c43e948df91e2237a469c8f111a522c647888b091c7246447b48bb927a247245cc93d127522de49e88f4818b24fc062488d91d622321b3c92506cd03f649280fc8f9f24943e748ab924a22aa40ac93510291f2e49a87ca916b24d447346f192461bc2459c9210de121fe48f86f08b3f23942cf487b91c6167a250c8b9094121e645b84a090ef22d425048759176128240ac8b309410d9e43f8366866321ec198480b90f20cc23f2c87706611f8e43a833081fb205407e40c59016031202bc7e300ad1f4e3f2805680171f4c00547cd8f9a002a3ecc7d900151f563ea800a8f9f1f3c00547cb8f96002a8e3c4df238d4be60198446a40f1d0c903415b8126056a230c43108c111662188458815f024405740b7812202da8cec43123391e663a18798872f0bf41cb45238866148a222c42f0889034618080d0863b0bec18e51a18e8a468232bc7450cad117e218845e88b710c422d4611886a1842221c42f0885112e217844a889310bc2244447885e111a0fdc2ff03f502c604880b0a35302448d4409f811e027a2b2c7470ac92b262178ac8a34b139c9394915885e4692474c91511d14bde44e87e8a587169496152f5886211c456452f3a59a2002978c4e912e14bbe156834ea5db18bc31e870ca5d710bc29e844a9f1b13b42d085f71f1907fe0ff80dca5d31a3c56052e7892a4b22972c03b043d4b8e02884290fd22004454807500ee0294053845301ea4b861ed822925b14b7e30f87d0a5b7016c96d52dd8c961a0296dc05d069d4b6603b807513830d844e052d78eea16542dd49d793ae092a96ac90d0d454b4e96784fc8fe322443f852d18a9a04442c552cf91824b363fa8096a59711a427e52c9827e0236137808b8116003404652c7885e132429e803f0889474e2478590844b0cc437891d310e90876112801304394b160d5834ea587168c38652c1800a054a48dc91b09ba462a95fc49501094af6138834ea5771f5c41552b9860e444243ec331113221f295bc3831675209649b8824a56b009407552b38d0e1a143058656a56325e48c952af8e4a1e3a94bc03104d20892059c0b312f24a5c26b91929cc710bc264848d0066398a94bd1830d9e45e205ac42f09821112059c0b501664a5c26e9152a55b1fa43fac9370fe94aae21984bea55310bc01f8446842f0bf410b52a58ef6490a05ac867254a02d2953d1f5059d4a9626a9267891e1ff2428d26710a14a7e1f882b2922301640178082816b219c2fe80b48fd70f9494f81bc816b02cc433929709ba137c26184d51fea438c8ca83fb12223da40be850720a6118c05a81850fd605ac84c47eba4c6124c77640b5812249cc05a80b11dda0a740218119059a1fac03a49118936026c3fd88eb12221a943bd9198a54726f44f482bf13c14a865a88b450f562d3294fc33908314a761c18e9ea5370c0c0755299866e0aca94bd29710cd208e41180df126a203294bc5f5252b13542618988a5270fec16648678166135c4339150a507190411048678166137c26b88671fdd422609f81e890cf4a0c0bb8866920324b4480486781664a0c24d84d7231e3d8c26a84dd2316069c9398ee701321fec47589110d46184c3f989351046219c9218091057a4a4c16682cf053a08f412280b721124442949c4d709320e749478153017a4a460b9904ca51f058484952838166135c9419150923b2474378528d82a6001413d528b87064252944c01b043d4a1e1fe90dea50b0a740c2914aa5074a0c0594885a36e2212941c2bd083e4a0c1fd82bd0dba2d2a941c4d721b949fe00e84be9217242c49b88c0816702cc8a6527d8fd2203e49b880ea4f704440f45279891e14323f5c7eb124a2192059c0b3230549be24187fc816749bc05952778a7a16ea938c7f90dbe0752937c77b230d20464928810a4db02f40a95267926a226a46dc92d11b5499611982b287270bf41c9526382321f24930c1cb249b208c49a882ea49701640168086a49307544648839912220e28a5c091016945261fd81d0a113003400d8297043d41e621780330916) (ReplayFast.packedGroup 6 0x230c7a6c4fb0bd63d3278cc4631e3227b42f5914ea6570d54101830904963c8e425886c9e33118c9668f0a99bb092c66e86249e17012c96284270fd222a4460807508a613ec08b85e7012e28043fb93af113e1c7c21e40c5a84a03148a64cd9834e07a2062c46319b203140b98f22955f048c5578214818b034c966804b084e1fa4454807500ee115422980f506c2048c39e8819018a296417b86e505f21bbc297932a9a6b012c04c87f30fee229c4a3845500ea01dc1b094449a631684a144cd9884e118c66c8d351e1634c496680c4871312e436040c580961fa4454807500ee115422980f506c2048c1158817103a212c12581ef01321fcc1c487cb0a32031266cccd91e324b347a54f1980961fa4454807500ee115408e8f191e95511e52e843a9e3308ac213809714021fdc29480d7113e50ec21e824b233e337645b884699b3012c213868f288e230445f88c3259e227443b88a7128e336466e8f2310b210f421d845500ea01dc30a861b0a4e0474115824b02c2211478c859d0fc1511e47a86cb288e1fd404c8f4ca88f012c3f488a900ea01dc22a811d1e9a5116115842711e24ec43e854438a6a14fc9b85441a86213ea098c14102620d3a98ed31d0fcd0e2602587fb0fe61fdc3eb88a7128e114c22a91dd071201d2a1fc7410cfd4dbe36386c10eca4dba1c4c0f504560d840918817103a23f4439884b0712092c0f7827b0d2219322a5c6390a9550f6131828105dd50ee0f79342a87313b40d380b0a86f12248a35435807e19042255433a63a22fa404c80911914c6e05e931a9227061c0524843a85a210c48954318fe22322a17c04b2589191e323828108964ca4360542d83de081aa15c8ab118550a627685d8a84f231c27e542589ae4532a11d1bb10c1508627081910151507e00193ee90a3214442c541d883e3092a0dc0190111295626f846725be295421e541983de10f44288276a82f10f445188a510821fc41039415800601daa09c185039550262339408a7770a749dd52bf82724afaa08d1eb040d47fe1eb91fea81f08f4174540da5de502e0d880b0a813478430f91e2a80f00d426693aaa80b16ac25f54038c3e10faa00c05109be02929ffc56108b54ff624a808aa7f70d240de5347891a4d1a9d5c48927554fe62448ac8a7ef49ac1f78796a7eb13b40d9926aa7e70a8413a53f185424fbe3478276a7db09a411053eb822608929f4c47f046b13ac02f845d046a116a9f3c05f086211fc47553e586b21d329f1c1ef0f994f86032933788624cda9efc0bd26a10fb63b683ed242d4f761fa82eca7b70a1c04f53d98c66190c38653d7808a4e2c3f487e7104a46ec3e453d5830e4b7a9e9c53d08e211129e8c0d904114c6e2148051030e1f3498d53cf8072133429e848908894f3611b860f03f54f2602c92ef125a4f229e5c5f30b754f2609b8910a57b097495e53c7828604cc1a749458f024dc44a253c58d1e1a9a9e1c2af015d4bbe05892ef23f14f06291870ca77f1b7434352ef87de4bba9dec03100b247325d1c2bf17454eee0c280b68a871114223862f0a854ee61818208a76f062497d5351831216640a741ff83fe1f2a962d351271506b60d692c4a76b234c45953b384564ec64eb8214a75f14442a8852f14b223629d6c72b0eaa0c6a9d5c5450889493692681cca753006c110413b90e62114128412d827604b41a753a78d1e4e9613d91c9a392026a9d1c18501494e869ca939f839a4e7636f8804a41f00bc907539b806202129ccc069069d4e5627093948f93061c3e480a4a72f02f406f5395832202929c9c5570a454e4602884df030e4e3e97980a4a71b011403a538b823201d298cc61326314e2631c8914a3830a840f791c0a70f1f5c3ea538587120e3411240d583de081406a87cea707204c3fc53818caa117a2c7c54d0a4a163a9bfc19714414d1e2659346a6fb4bcc8e3531f80624c7a9bdc4e1032e02a29bcc3e308354dde0d384ed24e54dd61b5831aa6e702644fe843ca6e31a5c9b7c6950e194db63998320a6d702f45445369a5861c3434b84bea6cf184c21e5365847a01da9afc4cb26bd4d36270934ca6c707e43298610a6c3009410f535f8c8e4aa29aec24526a24772972d2e506394d6e4fc91c6a6b3133c35e93578f0e4aae3c092c325561c329aac64b08a94d3e9a78096a6a747849a8d2ad01314d3e3fb894700e94d360cb80a4a5d700fc975534b891602129a4c05903ae06940d0892d0105247e3fd87f30fae46ec48f53478c724be29a2d2f312394d0e3e58a48a68318e498a533f88e6111a99ec03f0c8e112a99dc80b04290de631b8378a6730fc490b533788fa23aa8dfd1bf25954cd6251933389621b02405c90310154cc60588061069d4cbe41f87f701394bae265864725d54cb641484a0a657109c02584670fb2229421d53298d2e1a542a1c5370a861c328dcc13d23714c9e2318868a64b18ec10f53238dae18ec360530f8066151498753218006028a98fc2690105147e28f80d082130414084802aa63b46ec052531b9002029298cc7750d4d02ae05591b304ed4c5e320931580721344975531383de09da988c47312294c3e2458444a61b017c015530b8aba116293dc3f524f500268f2868f054221dc0048276a6131a3c0f787d911794bde3478876a3c74bdc21e4bbd8542478c5de530788ce)))) (q (q (ReplayFast.packedGroup 6 0x52de48c91bb296d55ee0c383fb023255eaa64c4e129915606150957f9232508c165557d8d920b3aabdd26303964e7496f557985420b2aabbc119249155d601b8289013d55ce27886dcaae304641fd81d4a5af02f44078825110e037c0a983a70a4a4b5aaabc04b08d2555aab7c4eb00ca249422d81850a9a1732aabd55711e955b61b68318a61713a4985556b8aba543aab4c05f010d559e1c1827aaa174b2c1148045014a01d407883db2a155596026818b0149558e09c808aaac31cac15d531da63a01d2aafd1690bca45c2475c00d11d54a260069288aabb138c23d805f08b9519e2719466aab7069412d555989b6011427e9557a86201daaaac8c109fd554e268809eaaa301648d451af805a46baaa7c05904d6096456280aeaa9b1f5c13d554b86d60c62aa4c6450c6a1c32aa3c4ed0161551626c84fe9ef713f47bd8500aa8713648b54f0b89ae3c2a1c4c4a707110f6617a83d910f95506115864f8c0a193aa4ec4df29394aa636a84c50a114226301908890eb130495444a18d1e0e0c250887510521f5c0a98005290954fe1fd82ceaa57131c47354e18bf25382a36c491005a138ca36952aaa7b1b3c34784ff2a77242c351553988d610eaa9bc79727ee5242a9ac4890a7a531a346c6050d1a4c0c4cd549d914e46ec0288475014a1534a4e5429a852266a768c4c31da154ce27185fd28cd54c602584548d431dd4350546788ee141a94ad467209a17f494a552f826207a2a96c63b0d7d54ae263847b0a0d158e2d68563019e148aa94c1a71249549e218847111d554960329523886223aa209c41304be0bbaa33c4d7208e136c7c2806509b24cdc82951ffa3fe09ea371c473255114ce16181d08a5b14cc371852c864f0d5ca33412981f62392090c129064e04829c0c06927014e660339398aa431334222551f812e0faca53551daa2243842f290daaa37138c2728564aa3306bc0ad551788ee3b7aa8ac1af1a61544e499874eaa2317ac2f49188aa1f168427485d6aa1b11ac02284db0fe61fdc8dd8947014e029403b94bb01e20f6c114950b86c2253aa84c04509b65106a208074aa0311dca8055078096119c03a52b580764ad411155058496540e92c874ea9f308a4a7c55018aba1622a7fc6db0a0953f6288852ea9f70f94a7554f984963c8c18654f787ca06e419c841ca9eb13648ca54f38da21402a78c11903a91ffe02284db25be1ffca5d54ef8c0a0892a76c06509d6116aa75c37308392ee68398bb8a9d31d3c45b8928a9cf080c1d554e588e2110aa71c46b09f5535605e94d4a9c3139428354df8db61a1a3cdc3730f361072a6ec3fb1771536e01d80eb29b3009411054d78bce51e2a6ac3830299534e26f8474a9a3012c3e554cf89b613eaa66c0030409532e3c3919aa993065c96f54c78992110aa62c5d307e6489aa61cb1709ee2c4aa60cb3316960e6c59e54bf808a4c7403b4da1817a52c40a94be980ca24da5f1cd2f060e36825f0cbe317ea2f841cd8be897c752fc5f1839f17ad52fe1ce83a117a952f68f194bb88d601d2a5cc4db014d52de45f84fc927b46dc8dd84e1127952d641488c4a96720fc41351eb887a47ac1054e61808a01447304107820e00aaa58c8290ff20272a57c045014521261e982bf04522122a56c4db015152ae26d84fca9532a3427e5481a90213f29f2c71727c9529e26b84fca94b011403b54a38d9e5182a13c2cd10ce41cca1354a1a6f62a268da8a88a93f1b3c27f49f3808a27caa4ec1850bb1526e49d814ea93300b4042549780a21152a4ac3ef05654c8615082cd10c621848f291bb26424fbaa49c4c70a115246042808704664f1aa47c02d27b552362738506a91746dc0a65489882a0baa23ac05108a508d601984750469521e1f584fea90b1a3c13d54838096114aa40ca8d087521261ad8848a7b7134c9ed547f88fe02242ba845aa8fb08ac12746c78cd2087a35fc6bf09521b1aa3dc07124a9212612888490815479e07881c5024d1d9e38386fd0472479a3b2c7650ece12faa3cc46509f551de21784c9097d1f46213846b0fa151d638b874ea8e707941dd841ca8e3019427591f8a8df1c6c1ae83a1139151b602f845b0ae20212a35c3f1243910261ea8408a5f3130497c546987920aeaa33c0db0245519624d88c309f9518e36788f4a8c3136c27e8809014d517e3b1879ca8bb138c23c8443088a1964006845ca8b71b54a2cc4c50a093c663fb87f5113e216478c843ca8af4b0c3c085baa8ab126c3515437a85623d2062d151286e0314767544f87e61e729d9c52326dd07c63ba85ba818b0314a1281f12299239e01b88e683e3118c9d9944f0096226c452889f114e1fc4461845508a64e2c03a807709f623d408b811f0456179c2f581f128a71b4c48b89019202236ca28c64d0dd615420f8c22b084e1a3c43c85170aa2237446c8903109648b410a864d04961b840f8925723d9513e025843d08761c7ca2788bf1186229c4a3845508a64e2ca228076a89f13eca26c5eb22ad512e55285d728930fcc90b542983e608c413b53b382ee43027a6c1ef03eb07d40f98cdc9e33012c3f488a900ea01dc22a836127650316062942508c63c647a68f48a29f4c0c10a4f4d8096453c9c580772852227421e843b0e3e3d3445f88a708aa114ca22c5110a5e232c47e8214a85323047a6514f928e) (q (ReplayFast.packedGroup 6 0x124c8ed562589a658920edc3e503b5525e26f9496a75700f49d5547586b251d29c9c5a927254b5696a843cac7313b40d983f1016d58de2689574ab730ef4adc552180725482a34c72f28d1348e1d28d22ac6b12c436156338f1a1afaacec2852b3958c654684fcab3b133cace52e5a5ca0872b17c05f08f64732546ca8d08794e9623c93a4ac5b133c13786d700624c8c31d821f03ee07e42588495003656de340868728fe195a9f9c2f505ee09ea9d2c4e325514d0e20182cca65f1f5ca4252bf84d2022a83cc1390119390e01792be9bb700c4adb4dbd89c611ec3fe43a5874a38bc6de8dff084e41e467982f905ee025c3f987cb00a2386c2718045196e11ec6ed92a91c85376e17a82f7274d36f683c8cf3074a38bc29e8483258e531c6de8613265e58b2475c46b25ce32da1d2d07919e64b341d248298eea1aa21d2d3f31bb6136c46083a51c864e944758dff08d6119465b8e1b27ce38f441484ff0bce58c2475d07919e623ac9a18e1a91d710bc9d2846311820e9472184db1ca21b2c27f85e51c7a23ac9e953a591820e9472184db09fa20a63658e50874b41e467982f505ee0e9434493a4874b58cc9f98ddb074a20a4267962eac674fcc36b8ddaac634b9c6c9562f8ff6210436086132c5a4c8c6de562d85ee0bcc1044829a0f220a29f9d07919e647249f947d989b6109c17c82f7008a11ac27e87d9119120ce4088832ac57204c0055553857e0e8a988c4cd11cd41e61d29079008a4c4283cc3a520f24c4665b802d2aa541e61d2817d1a8e41e421391fd1bfd41e617c82f70f96203483c81771b2541e617c82f3092f046406e43a585f20bd417b82f3092e376c1d28cb7008a41e4679827f050e36f4721948510aa20fc3e78209084e10a43098dff2622386a83cc2f905ea0bdc04c87fb0fe61f5c3e5849d04f50e9624b8ddb05ea0bdcb158cf3074a36f4140962c874b125c6ed962b19e6490424b8ddb20f2390c267962f1be20bd417b82f310821f5c446820904f609d43098689053a0bd417986d70d7a1dd41d283f5260141e617b82f32c621fec42082090c26187c6ff84c920f158c624b8ddb2c5620a2b17c4971bb658ac67982f505ee0a14b16d3a71c854be624392f8ac570bd417b82f3291e09fc7218dbd290a58ac42a883f041158ae309861f1bfe58a62669078a68701442148e9985f20bdc9a1485785ea0bccb144497a7e61f5c3fd84971053026467944979052125c0228cb700860a849f987d7100e471c70d91f310c2231c01688571c5e3a646de828d1c861b3c27e82cb08c608f40434e9985e60a849f987d7100e471c70d84970086011465b802d10aa20fc17b8205047a12040434857805a138c23d84c708ba1424330808690534fcc42b88290fae1fec74c82a1057a028415a8499013258ac6794497a7e61f5c403885505f20bdc48c84970f9d58ae17c82f505e6054c5918d63076e057c6f88d932c530fec1d153f385ea0bdc9f95627809652eaa46c4d708d254c29e5c4c30bfa52328dcc5a1279504be8dc8085025e021a8dcc05d00b646e4496808aac4b0a3c04f5533898654cab11c4c50db2142241ac02f1069473601891ccac431394768561fa34a5254aa8561d89261b6cb0dc5fd0a1958669e3808890d301644345617834a4af2b0ad2cf09fd584e019848d23b1584696794aaac1f574cb06d4b527bd582e27484beac13119442c4921917e46ec46091e51241581e41f8854ac0b4bdc46051ef898a47bab01c043266d574e26c95d2ac0301149ca55ff89ce57f62478ed0abf712fc435c43310d557e62fc858aabef010cafac185016124e63f08938abe70a3436255f1aa7623d2af7c2452aad57b62718ed0abd700fc9e955e980ca549aaf3c00d27a521d62428874a81f0a74a0748758c8221d2af2c4830889578e3098442abb700e4aed55e18c7254d2aefc48528b5576e26584852bb55776301945aabb718e422355d9899611c431c8442a67b132c99e55d78d7616ea9e9c4c927a5575644d88a5113e46ec3f888c3014e01dc16084fca823504421e55d38bce13ea23ac46708e9574601c853d2a41573e2ae858aab9b120c56455cb89c202928e0c7e723761fa48f291c0ab93180c28653a183224e82addc493098e5382a48c059234a5244aa841db83b653aa9f2d5bb248a4f92ae3c55f0bb11dfe3ae877eab8b171409455c38462266aae0c7130e9b0d8c3a6481b8a820c72204c0f106ba206c20455bf81ea048aadec07104a1495e38e9256ab771c5c18455b986d20c6e397831a910322041c74f899f460e0c7c455b784c2087a4abc2a112ad56d626d89f393e6025a960d1f3236e09e413a849f258156ce3f2889693fb02644fe9402a35746ac10455b1808a258aad1d5a3029d1f96026804f0fc956be1f2841ca37f1fcc8dd87fb0fae46faad6c5252b5702f4070558b86de0c72079c0f32b1556a61c1809d0752569e74c87f8ab4b07bc102558b81e2562cad1c4990149568648586a4ab3f251c039559d8f1a1b0aacdc68f245d25d64bb8975005552461f79490ab330b348fa809cab2f15042c549e7805e279aacac3bf083d564e05494230599564620184ff249e0b32ac7c2cb06b60b32ac6d2cf11e91e2e3c5870cab0b16842729584ab170304078814eab1301940155587861e099c10d55858bea1772ac1d1bb1231) (ReplayFast.packedGroup 6 0xadc7ae40c78256031c087438f8312452214fc75b0a2622ec43f87e111fe236444188cb285214bc22a84510006014c9f794850aa20a7c9ef9149071d0ade02c809108620adc016920927d14efe3479312856f0adc7b64caf90b2187c44f946525a90ade9f38caf006a0adc97fc8591e7132be27584312cc632bc23f9536995f32bc7a24e1989b2179c27c4caf995e3db2707c18525fd32be367803527ce32bc46384fd1b5f13647b44caf8d9e177c018847f09d64744309826928fe4efa01ac0351b5e374c6558caf08ce383a655c46b08ca32aa6e9c4eb281936be01a87410dfe1bcc3a28463086e36bc675924b04d2192436e867c9b5f1d1c3a2846300b2117c2328ce71c32374c92586cf047a09a46d7968d8c3e210e42191d0ad07187c6eac5df0d1e37548e853f389da06bc9f9815aace71dec3524dd58fae2104a1682c126252de62f58ee2856f3d1444f88c30d9e3da4aa28f2c806b10dc04882b706820ccc19f86fb0e1259cc7158ce91baa3624b418cad08ce382c2188065241200dc01a8db30c9209cc69d8145048a187c08c8b78ad0738ac38486fb05f6118c21b809100b200b49258085241204e41348d3b1b66192430f968d144d59ce231846b08ca32e438486fb086e024402c967319c63854016924b241209a46d686490c3e25eab39c059012210c4904802d19e90adeb3982b72d065a2a444c5f309a205f42d09041023205ac84380bd2d1e440ca018525030216ec8a8877507f60c1c1d580dd10222222b47d0872c6e45441fd868f070645ec793c6cd0ef63c9c352568ba2f2119c7735687ac6e107ab41c2b708c60164b43802d249654dc042823d04d2128c276809f0222016472196832d16436c8c4910f2096424405e93df104e204406e968d860e06048a8568ba22207bc30f820721ba462c849904d107646dc9ef48538d1e214ab44c4030bd20742b43cf63056f59cc2358465056e3b82b42c30707555a06232953d88d63b8271ec4031dc50adeb3982b708ca118c27695371eb90ade232846b2ce610dcb4082b71aee3b7c75f8e3d1dba1b3caa288c12a7a5a14759553d8bce187ca9e5685912a1b3c34786a52c6e3b2c3bd8ee2ad0359ccb40802d08c654dc251809f249609a402c84651c865a0c89a846523061194367960da08e43548bf908d2c1a5512b41c16905255a0623296731eb959fe3478890904704649ef80bd104559f60c485990b994cb62cc932d27bd59ee1fd8383059a4b04430567987f60e0c60f5677861e4542b38c4eb2ce159362d6964caceb187c351567389d6118cb38c06508ba59be32a9495924a5254a38566d8372055c015566b87ca1062b34c185240954de02c802d2a6d599e20182ceaa7754ecaa2566587fe0742b31c09100b200c49045661a31a413c9ef9094ac9f087492d82eea6c300449b0564585f60bfc11156358706424ab19c15b0602033c9b8540b80c2502aaadc4a709721b0aa26c065124a0684977540d8e8a1d1c03284609ca30a0436b863b04c650fc10e82fb1ca14f2615781a5015d4da626b8ee09ca34cd472882ad055e4cc495ac41704da0bba728d1f922960ba4030955a922304d44884e3d89ae136476e4df1850a58ca6c3c4d721a935de23584651d4d358e87485e521c504de1379471055e0ab449284eb08620164048802f2c8a24449048137279259243a284609aa3133c9b44a8d899e1af425c85ba91d7128cb1a48b9951a574a448c4d910bf166440a485d86264ad410e8111047a01ea42bc11927161f4e00080dc8efb1b5ca9646ef84be593a376c139122209ac374c4ed00b25032372c59903120542196c059005e47620d5c0b103564bba195c6870a1a0ca62c2808a80af015c691432388ca13f202bc42705ee0be404c87f30f96010c3fd87d700ae0bd413a829d2351015eb30805701321fcc8db87fb111a0be417a9657093e37c442b8d9302c2054c6b142ab88ca529a02bc0571aa238bc21382f705f202643f987cb008650e43fa88c10ff61f5c17a827b093638f44758e510bca13ea02bc0990fea230421382f705f21fcc3e587fb111a1f5cb3084cf074a0cb4195832905ea0bcc34d827b04ea126c155885f10ba22e4372805706461dd41d4944d1aed1b9637486e505ea0bcc6c3915107520e8c1ff877c8647224404c87f51182109c17b82f90fe61f2c377832d06460cac37286ed05e602543e9852500ae178c2dd85a70306034c297405789f6538c23280568fa702643fb889f0ff62104a239539087e11943e9884d11f209441028624acc30be417a80990fe646dcb2b849f02a605b46b1565f89da06bc05855a7813a569c1d153f3803202c2132c265010548e696192389aa30be417a81611aa2025c3fd87f30fae46dc0a9849f27e5597696795458bce5512b2dc4a709721b12b2cc4632a45595e8e493f2acab1b5cb19565389da069c8a55651802a00a410d564f861e0872b26c0c902b5592e25184b10d894cc65629330ac931d1c085834ea87f1d14a1f4a5d94ba10fab23c4e72553124c954564582562442b21c4912c455906189821ca637137c98d45438912150a204c1c3081152f623594bca8ff017ca3f537f8b324dfab16c2812c5958fe24991d888eb137c23a53e586b24f92b1ec7130e9d54062fc9500a87b1b5ca1e545d89825172a39c36928e54c8e1409322ac77))) (q (ReplayFast.packedGroup 6 0x5afc85c966d2ce55afeb5f90b8a95352a442c56bf9d8e43c442c817d114a40bc3f881192716589c02196b1a66e44d2b36c8c1113a2164878560d82c642e40b1960d2cda59ceae9913cacdb058c763960d117e22d40fe9673227a44d403284eb0bce11f422d854d2cfa05ac83a560dac1a42e243dc87b11655836763963709a217cc0be966d29c6448c817811927c205ac89a90752c4e02f43f483832c1959b60be85f31d8e168426884ed006e024446088c3101e22744a39539087a149430985bb2cda5ac481756bb9186538ab39c8c1113a10f44618947117e229c02595312c4e01dc4ebc2150456047c4eb560d904a4b5c0e3814ca88b1a3cb3954138aae1c323b7c76f072d4ed60b1913ea60701dc3109444a2830e0c37244f58bd645020b1c4f5276a058c65790aa99e34cdc87144f599e2058c9da84f50d9e1b7423e8b5889eb1b3c27a84fd2c6e02ca27ad6370166230444e843d0c2a186ca9c88bf114e22543678d971b26435486084f52aae520ca9886a50a2208543bc93028197032c9c953b582c64392632c6d121cd2e2e47292350429058e0b18cf118ca1b3c6578b8b28c6574c28085eb2216498e9f09116971731946788181171531960b18c6519e1383ea0a820498cb319408c8e0f00f61fa441e8181223607bc102830722a9383e122911a98cb05f482b4c4f8d9e54fa112c5970449058e0b186cf19e258dc63295d309fa02cc367816b2c6e313c0be929499af07e43084c4f80ca4cdc8a98c4f213131960b18cf12c6e2e2e46088c91072230c4a391e5171631940be86cf112a269481a877b20b5319608c938b00f6000c9f7829d057e504c9024b8b8d9e230444a89a50eea1a3c44e95390a4a134421380b302fa21dc2ca8b8b0b7617cc0b5960c989f0fecb3d8e0f24c52e2e26b8cd68d1b16842f985bb0eea269227ac04b0d19058eb1b8cf102c6574c8aa919507f617cc0be905702322e2c62787e70fda229c36f81d5039613d40c293b51a6215748c14c4f82324e2cb138043266e460a5c5c8f527c2460a0b1c1630fb71b448cd416399e2230444e843d0c2654e438f8525119220e44618947104a203cb1b96bb2d7e058c20185eb0dba107c62d8c4f0b0215b42c18c6518b22e2c1b287da82c758dc8ca85e720b2058c8aa838f21395afe8ca93df2d7b05ac84e56bb89a200dc04884ed0b4217cc0be85bb2cda415cb58c11910ae01ec1819695847a0882b36c02903f212fc3b28698a9fb1494a6d53b5a906589c2a687ed1a621b7ca09519f8482083228bc517260533c66788eac9e4f0ff47934cf199e23bc46578eb89d9b0dac1394e8f80ca15742304e2d8a224ed4a7e4cf19de21b3c67895d31c5a13f2741c06509b24cdc7764cf199e21364716d3691baf4f847764cf1ac6e230444e8cf10a4a10ea678c6cf0d1e230444a86a5084e21dc2ca817d1bae1b3c34788c1112a1a943ba882519e21dec77a4dd79d061dec7474cf189a216ec0b585f31d2a4f7c7664ceb81ae1f2a673cce71e891a3626b88c1117e230c44e88a7128e54e421e9531290601dc38f822b0a221a32673cce71eda00d479c8caf8d9e32ba673cf2d1eda00d46758ce719e12fa62758be899cf1b3c67b8cf30d1e5ac46738f5d00ca24de2759495047224da678cf6d006a33aca388cf128c63d72678c8c1118622744a3843d0c2633c4006801b00864e2c03b823d28ca3c4a678d47123f213543678f5d19af012c66b4ceb81fa399a673c6150c361b3c213946309ae555c46088bf112a227443b88a70d4a54e4289875b229e54c266bc8f52aae230445f88c3048222744538947087610f4a98948327161c7c4cd94fd11a624121a6c71f041b467c4cd88fd11e503f601a80fd041a33ac7168dd72d565ad46db420d81fa335c37f834b068e0d34106802d00b2024415981fb0f2e02bc25684ed2cd90836159802d00b202443cb80af094612b4276809f0372055c106969a99af03f401a8cf119ae374c67384d70d9e0c8c460889d10b2335444a87410e8a47443098269092a1a0a07ed69501f95ae684984a123155ade02c8e4290a321449df56b590b25a0c45140fd81fa3d8ab59c3c5044103f6b4a80fcad631a3c96a5695ad565a52b57c61f28215ab61f283bf08315aae24a96a984d2492ab53c3a127c95a9620185eb03a55a8e17d82ff044112862cc84a0ad43084c1b583c506315a7e34486a4ad3b13b4b4c569b892a492ab4cc4952a6d5a5e26b9182ad2b00b42689693813e0a4e0c08292ad231b449a1412b852a125458941138806313207ec12b1ed902ee05d80530226153c07e52ff853a4efa14fc495241d04ae7a2803502560a7c26b86cf0646230444e92fea8cb087c1108313052d0a7e14f8f2ca6ab237c472429f825600d49aa829ea84f0feca135355853a135c3678323117e229c46091e5112a09a424a91d127de184c001935528c95866110940d8c2647422e3c873108a093a14fc6cf0256135c19188c1112a474430a861b0c261a3c352842710ee232441c88bf114e22748f2882504d200c402c8035092a483c044940d229613b4a32864b08a233dc6798f690b8e10ec2f3829ea8cb1b74340540d8d9e135c19188c1112a4744309882500625034110821f078a0a5aa06c14305fe07dc9e381ad1e2606cc78e93df1ed1220e2f585e71ed50ade24a96188257) (q (ReplayFast.packedGroup 6 0x1f6c89f8d7701321fd44608bfd2a8935de9f3913c8fb702fc0958465226902fe05f86cf0fb52de63968648877311948c240bf806a04ac232846b08c602fc1dc8b7901321fd44608e8309fe375c697c5e51de92de601a812b08c6119405f953d077304fc045823d077251c414e91f6877308f409f805901321fec3fa907311820b2c14e91f9015e13540d281a109fe178c1388e1d200502fe01a812b08d602643fa88c1017e0ee475695451bad0ee605f80351a5e02643fa88c10ff6177c095846508d60ee4759861f28aa2de427f43b9817e04ac01a8d2f08d6119404c87f5118235dcaa28edd09da1fec83985df16f213fc24d80b30d46184c71e82cd059e0a7411e91f9001a006c94485f304420ee45a24b7988ca11ac5bc40bf806a34bc04c87f5118202fc9f38e1f21a2438c26c84ff24c74f9c6b150d1a7ce02643fa88c10ff6177caa290d1093659d488b50d181321fd4460954509fe17ac9f391989c3f02fc9f3803501321fd44608e1f21c6136427f85e521d1387e05f84eb00b24f9c01a80990fea23043fc86df0ff641ccaa2931f0222498c8cc487b8286592205fc0bf006a02643fa88c10256119443d90d109b213fc2f290d690f702643fa88c108ca55148bf40bf806a34bc04c87fb2d0616f40958465017e1dfa279c1390a82164a05fc12b08ca435402c931f0272044401a812b1a5e02643fd85df0ff21b7c27687f710221f5c05f849b09e64a543518439039a037c0c2800519ce452a05fc059263e04e408880350256119469785bd01321fdc40887fb0bbe1fcc213868f2cae26948e888151c3e411c38c875b0872185406f80bf017a21ea931c4032d4a4a141664d2f806a02643fa88c124c64394aa28d2ea4c704ac23290d3006a02643fa88c12d2e13fc2f59184825704ac89f8bfd006a04acb0692d29b0f13644344bf989ae3c623bfd263221104ae01a877f0d9e02643fa88c109fa490c26c84d509321fec839812b17f201949f0817902e605848fc9153252a426414e8da1073a0b325fcc179016504ae01a877f0d9e02643fa88c109fa1364a53812b1b0e375c9f08bf89b0f135424c93690166361c0bf816d208e423496295f71441354e2f5918096f32de4753477f806a50543ed877e9a5f4f848ca477f81321fd446093e10efd13d60c281a5033a4af46ec8d5325f634ba095c03509ea025407e812a89eb00d427a960527ce42e404c87f5118259cab02c4f527ce00d4b0286cf01321fd4460963589fa140426c90e30bd64662b02c7db006a13d49f392cf0eff53d427e44f5806a1dfc27a91351c3702643fa88c117fa529a49cc61326e513d689984d7216e025c3fa88c109ea13ea3bfc035282a1b3c04c9373288e1fd430d86151182529c27e85010932490c059839921aa386c70f85eb02fe05b494a908d0a4e36843bf875d127150568c180350fb6547a96bc6d124c317ac28051c580624712929c7550b2121a62f389ec82c700c44344035806a05dc0b14bff959e056a0b1c1631ec52ff6365914297f32fe449b917e97f3012c36784d717f12fee14e885082c700d40bb8162926f019449b94708bb71d1c3a185da958b12544344163806a058c235846508c63d74733813f01160974a4a416382c63d121c3c04b070d058e0b18035158a3db25fcc4fd1186251c460889d087a54e445f88a7070f0e1c03b4ac5958a135c26c8f692a523d725c5c1611e392b1656286cf09fa23040b084271e3a166497b4ac58d9e13f445f88a71ed23e342a6855d29063d721c3d48308aa589c07a8b8a84cb581427e416382c6399a09ec031027a09920b1c035027e3db436780590bfe058c929829b1c8612541c3808b17fa2fe45c0835704e2097433b866d0b222ffc5fd87470e261d3c30f893119a2207c56291e71725494e0bc8034a007097424a92bd2c922f663a08590870f12540458bd904e20c620b1c03501fb016409f931e806b00d407e8163070e5afa6aec119060e35748f64f5782320c1c7ab4387870e44e2486c43d121a1a9a6dac1eb24a536c624c859d229e11521c3c38721b9223e0b39090870f05f41c348898756223c45243879dce0e1c8c78889231641348a883fb02321d840b5909291132224b1b91109abb001406e4d59871e20c441291408ec3062493093de870f0e1c8c78d5902d61d8482f4d59ad6a429a3b0d63722a21a3c1c18f2721bd0e1e773918f11120e1c3b0816b20d11d861c3918f1dce05f43b088a50fe205acb6090028ec358dc8a883fb02fa17cc2d084d10b7a109c21d843d0a4a186c30a816b0b76400c6ae8d590eea4f84293968f0166012c9c587e9110e4bdc1d3876110f50e1e773918f111205f4b1a83872041222642c861f048a2294a0887f128290e1e08c8387114a1fc49c5807b009609149f09102870f04642f984d10b7a216421d843d1b6236d429485270c2a4f840c080b31112454402583fb27161fa43f387ed25ae229c36f838708a6072c459812991be04a2b1ad63722a258d434783831e4e413ab1ac1472c6a22943f896c1a716012c9f0968eac6b0464b1b915107f6051c2f984d127c22224025938b0fd258d496b56bf82c63d8ab36c3e7244d14e603a8077022208f4a6d40cb8a72032a9dac7550cfd339e14e93ee82c703f401a8ce702c64ed4b06c4d7226a019426c933722794ed60b193b52c1a) (ReplayFast.packedGroup 6 0x98c60693c50b9609f48a8877b23e21b249ee928e8b97098c2e586c9270a0ba48a8829d174b434494745cb822a098c3478c03084e4b54309861b174a05840b9809d212641343f9859910be172c5104c0d822a05041318c03231604540a0826318061b2c606827d25a6490c3bd9152981b1b2c08a814104c6300c96988cd08fa2c4a601c9391bad2e9613181fd057a4a249e4922718062e94607865f0cea3034609822b2a0b0d8ca824dd7a872069c2fd96531bae003403185db055e0b4cb51952e9baf50e40d385fb09da594c006801b00c6176c157821b05f6336609893310eff105c66c4141828223c488891090d96547a0a0d2e7022a1a6c21b84eb2a52374c492847d034a0684347877f2a7a1b243658e3104b6513420b81408eff11346eb877f2ce6462a9e2c6cb2789243630f890c83bb1b6c24991a5011a0774286553da5aa187c88893c589b24b4a27cc5e509f10456b5f8114a563488c3544d679aca359c1a741418eaa0504343860b0e660dea08ad6c5232602643fd85df2d924f14b62811508c64ac4a9e8ee71fde464c022846722f202643f991bb2d92566c36482631c6a38c421386130d3a1a1c3aa96cb2d7213848c585a10bf64cdc97881a927315ae68dd8815014a06142ca91510bfe4bc40b096b8ad97098c20a827d05ce4a2414e9337259613848c556c98ef638f2b62c11508ca11ac9738e7d1dc23bd404c84db0d961fcc3fa91bb118213fc2f185e51dda168427493370aba010c9d185d8a5630454b6492b102f25b12b64c11508d65b1c30f92e715533bd434780990d962aa2b63d2e71d715b16213846b22223fbc30f804501321fec3f987f7108220440b99151209a0c1c105820900e200140ff568f8c921a0a009c01b00260212a12c01908b54c76022931ca5c31b2c77a4e899dea5b047734dc7a6aa241208ad6bf0229370e25784a70a11045674494252d8a070415e92e72d1e026426d87f30fee23c48dd89471d76371c6e180452c1a01dc965950d014a045497056c59d125094b608312a5634b9c7734e89ad7e509474486c92c22464c36496111c7a1b248f8c77b2b353a269738263270a50940e085ff1d12464c8ab80992c221fec9b994470d3e22346918e551dea5834a8692b101b60fd41d54e898bfe4b9c1319385284a5b048a881730ef65b0477380992c1a4ac4a2387fb07ea22348f8904c9a6b410474484df1a695b0e2d0949cad831b2cb085425a84a5afe36d9675891e5722ab4c135011950967f7942525ce59d436596bf25aa187c7e05425a84a1b247f78ffd2d7e57dc7ea827d2a3e2c4c23e8fe6a84b098c9c294251fdd4f7604e87fb111a43441c1829d27ba0e9aa12cffd0d9655a49698b5908fa5092b5fc49b25a55ad636586a8ad2f1b2c27c568f91e2444ab45c2e9082a0a62b3ace7f1f8659ce30f87d0acaf566c589877b04fa454278cc4df1e31583604c92ad2719581613e9640abef1dec9175385882a4e12ab4d2a525a554f61309304a563026402287f30fee46ec4a3807500ee044411e92b0a9fb23c47dd53a781b60e6c03a8003274d247e48f8098a9631c3429a85590b11519626d945581321fec3f987d72376507c0535415890255a29c2c27d05dd4d0e305872d0d0d18fe31f872f0439182e34386850c161922958c1e905da061414e94aea50b137478c50d187064b0452450038b76254e29f89529d07019422d4db183125a22673c5bb0a4a511a27ac43d0876184ca7e43b3a1b6187c853421187064b020d8c23d0606087205fc495238900d605f80352271054e09c931e806b24dc01a40b387c20ecc4674035817e45e40d88211038200d427a80990fee251c05f84672812012c03a811102a602cc8884ad382462b4c40c415389ea00d40d8846726e6185430d80990fee251c8ef8241049208443f9803508ce511c025807523be229c8db80bf209a149c06b81151c5e38cc0b09093270a36c40a941b1817e06c47734211806a13d40d880bf04225a2c189c8f122210c460c280ae842302fc8bc8035017e06c427a8ee7012a02643fb89470ff61f5c233804b23be4dcca23823d0c261494741803b28ca14e40f5801b04220c4c1888ce7015e2c2c15f966b16213a0e233804b21ba2abe962904c81df1d541bd40b3806a02643fb89470fe6229c01d80d3012a109c233804b23be4dcca238075047a0924309852529b6519418981eb01661f2c22a80ef155d33ae67580749c87137442f48f98c0a1c7c31287dd11f106c60d8813f00b202fc01a84f5092a4714721808b047a4444826861f013a1fec420820b060e38f60bc91508fb752c49a841b1817e437401a80bf09ea02643fc81b10fb6044436f91930bd238a620181d49c3f10d40fc802a8fb700d402c80bf263e02643ed87fa83a717a420181d29aef0d943a747dbad0644420d8c035017e13d40d887da91ef38a471393c68fb702643fd9073231613b48a5829d232606ce3669342836300d404c87f90dbe06140d881110396100c05f91928363125427a8059017e462c0d881b30fb638c471a904d11ee0a7a3edc03500b24c7c0c280bf035e444404c87f3236e1fec2ef909314ee127c958967489eb02fc8c7412b8b4e056a05fc12b08d602fc76380bf0256118c01a80590fb613ac6e993e708b615846bb8835027e49cc27a808a9aef02fc85c8035017e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1229cd3730a722d62950c8f1222202643fa88c111e24a8496acdd7223d4a8608a88f11f3e429cb6090aca50b12549de526185f60bfc10d50798922558a02dc26100621b6c249963b2c7e0bbc209850d0116086c02e805b081a0bec1a785850e8a1a12821c58526853c6624894e088af124c83c438b84c60e2a0cfc45710ba067a76dd39907e6175a744c1871441115e7448263033e1b6c22b8e7d26e6026430987f3114e123c340864b292e57b4770488191022112744c45711e23ae2706c48f2c412d6e2ae80e70b152abe3098b1d2c9e1a7c58f4457833e217422b4857891e4f2a29cc69f16b5115e42b8263033e1b6c04c87f3114e46ec9b98613155e123c340864b08ae14e47068045292e4e549629621208538367c292c500963f9a29ccd35033d13d636d95fc88af215c13193730c26067c36d848f0d02192c55780990fee251c3f988a70ff62234a23852509ea34d422b8045292e14e418191871cea453222bcd3526e6184c1318099288e034c36d848f0d02192c30d82bd0fee251c3f988a71fce012c22b928500ea365e07a93ae9a6b1b6c5fcc48f2bd92abe13186db01321fcc45394470a4a4dcc3098115091e1a043258aaf0db657b2557caaf292e4352557c7f7128e1fcc4538115057a3e9c025845700ea4a142a681112bf23eaa42bc19f0db657fc42b485d8db657fa42bc19f01324dcc30987d10db61fdc4a387f3114e46ec4788857008a4e5403b823d091e1a04325949710b922f62fc95ce90bb57b4b10910490af23c47e047d191e2045485546ef88f2141227ac27d10b90c4e04c87f511821fcc8dd84db2c1a4b7c0e294ce8363046404b93730fee184c4a3881100f606c442b419f86263b9c189819f0dde1f4445e84f501320af48c59285124a45e245ec19f06261bbc3e884f504c602643fd888d26e6184c27688bd016e003400d9289044209f418191511cea464a45ec6ef01321f4418984f50ff61f5c14e88bd22a21a3c86893ef04f2424c001837d2c9a2aba45ec26301321fdc408894726e6184c45e44f581324dcc3098d3522a2061404c87f90dbe1fdc4088947288e2fe427a8d9382ce413269ac2630fee20444a388bc97f302643f991b70ff61f5c1bf9092917b09f4b02821d0606215c82647d191e20c4c88846ef86260e1608a90dc86270c4c1c280990fea23046eb8ef48d3b1b2c757438b927258121c2c313022a3ab2189c31307160e1227ac11910ae4e9c0e5438b81321fd44608dd7057a2fe48c343858626026415e8bf9022a4352189c19f062602643fa88c12ba6375c9f091988627067c47881152156374c131831328e10dfe1c19485000a0532189c0990fee251c3fd87d70fa2185430d8613288e23c408a82bd053a0ab41578d931b2e1a3c9f78279000607cc03b94bb06c2092c422831321820e1486887e120c2149c0b390188627365c6ca8d93057a09f43779605069e4064076852725b20e2c3f0419f833e3b9c0cf82bd1fde0114b06809926e604443fd87f70c2622344a3889f00ee08f4189837f0d3a4b1478c8d352c0a13d48a883031cea45ea34ec099022a0af478c90ce86ff067c08a837f1fde0c4c02280990fee251c03b823d113e1fec446960d02224374962869d05d209f48a891931cea0c0c27a904c8d3b1b248c9847d2cad17b63d093e4833f067c7448115033e39b404c87f51182375c73f419f857a109c4788e0909b6011460787d12c1a0264b0896c113da258c1b087f3033e1a74114824b237622f442680a511de17040e285ec9c1302643fa88c1022a3ebc66ccdd71ff90dfe14e8cd906fe382473b937d1db5382614e8115057a498402288f101321fcc3fb91bb128e471ca5790cf1c1a38240c5818f25b207cc8df5261822a3ea4a7e8fe104c6012c9628f7f26e6511c04c86130a4a1fec3fb9605111a251c8a8853906063fc473ac77b1a2b0ffc1d5437f99b20a741bf94651cea547c688c6cb1cfd0dfe66c829d022a0af460788f10fa2026430987fb0fee2fe43eb89471f723e9c68a8d1104c61a3c9f78279000607cc96280751efa045cb0292d906fe3f426ebc6cb24c1336666c847d022a0c4c58982d304fa2d048a8919307fe437266cc47d053a3364a328e7f0d962d6416a8b1299b311f414e8c0f16260b545ac8cab8d963ff2607c4db1247248c04c4c0d8f224a843d687b316c905060a0917b08ce3ba20a0c46508d63b8a08ad2e72d7e04540a0919308d63bd2601c61f277e581ca164115a5ce04523bfd68b2601172e0ce815a822b5afc08a430f914e520a08ac141022a0af42138ef523261a3c04c8bf90fe6461ca9489252332067444890a0834b16540ad4141ad7e4b9c08a814108c60c3c773846722f213ac6e9892528e23a0c718819d034a068414e82ad2c92424c12d8131082e1d542e590d12cee0dea2e5c4eb1ba62494a388e831c6244440d281a1053a0ab4b2493bf03de187c12d8131082e1d5442a837b107e4ee2187c14108c64b9c08a846b0d96172c77684d92d0213ac6e9892528e23a0c3bf8cb9034a0ab4b2482630d1e04c420b87552bee0dec1878ece8eff04549738427124a51c4b63819d053a1a3c0f78e9f0b32216a2e5c5fb0b95176eb2982af0bf6069c2ed943900c613b466c45cb88d61194973943927c213b4b29940b00c632ac65482af069e04c43bf41418282) (q (ReplayFast.packedGroup 6 0x35ec6a6823d294a3ab4ae985eb2aca3bbc77193af1091353626d89ed1a9a3a442f593dd1d413a469ee8e909a9b253c18993dd1a9935ee8ab85eb1d4a35eca8650bfa2ae17ac2f290be92d3102c14f8968a51b184ca0850438932126c9464feb907a081214fc099288e1fdc292889f087a184c7f5826f0dae00bc24a8139053e1a1c00c801b01d64eb41408dda9fd7511c29280990fee227c21e861304de1b5c14286bf005e04e414f8019079203aa7cacfc11f363b6e0f795669d3317944f649698816367c4b44e79891e13942fc945a9b3f1b5c6c7c48f2c3525a64b4840a962717ecae749698dae02643f987f70fea46dc44f88c1087a184c6f8817312d22c4c6c78d9f1d32059c76d95d31e1639e276dcfeb22823e5274ccfe12ba63f8a6cfcfa91cda3e9c7d584d71b3d363e04c87f50fee227c21e86131be22c4c4a387f3114e511c29285bd0be62a343ba878102ce0e5c6c78e991db639dc73f84d71fa717ac4f64edb81321fdc4a387f51e1647747ca823d27b93a667f08fe91f2638be2f592b69b1f3ea47368fa709ae0e1a589ce7122a23e8c7858fd092d305cc36b80990fee227c21e86131be21fd446087fb0fae25a423e8b130502363c7178e6c9b1f363c2678167036e2bcc74c95d303123e5274ccf971f7a0e0c0f78b3904f6322434486bc9c5f02643fa88c11f5238267d584d91b3f538c2f28fb09b1f45447d195d31fa525a621886d701321fdc44f843d0c26511c29284cf0b4213a423e85f312d22c4c54686b1097d345e6f88393119e1a5c35e46259a26345c386440b88161d2413790790c49362e30992dc8c4b1894a234b5b81321fdc44f843d0fea23043f988a72376511c66c94ce8c4b09bc02d817316b6362c312829f00be45da6c5c0990fee227c21e871f0fea23043f988a72376034c02d84db299e574cab285eb275e534c8c28cb584de0e2a5add0db053e026426d805f0fe627b4869937316a746ec4538cd8911f0f841764625a722223a205c40b16b618945a9862500b63b9426d89ed02e63aac2f58ef298030c0cad4462580b60af4b069447084e02643f9804503fa1fdc4a394a5113e10f41b0871f03ea1f2c28a87fb0fae034c297836103ea2344471884b0c4a092c303822904ed2d6e205826300b639ec5ad86db01321fcc3fb88a7113e123c21e86130d02192c76884d509c654c47f24b5b80b639ec20582631fda0264a2387f70fea149444f81731f5a2304ae98ff3087a184c01d85f31e163f9423e933716b64ea24a7c09906265432205c7490816253c5a9c6db00b602645a987f292e3123c6598cb509ca17e428284a7293a3b7ca8093370aba25c43aa8eda96a72d4c7758167127a3a725a9c4c309ca17d42d0949d2a2e14124a7c6db00b65afc4a749718bf2138c4b8494fac1a511c04c87f32376229c3fb889f087a1c7c02280d321ca045c9ca93af29a6123c768816709aa138c9ea908a91c303c41ed894e88171d24069805b02e6102c7728eab0132136c4f687f30fee511c2f391bb114e227c7759565087a1c7c9d794d31dbe212623e855d16a5102e069805b01321fdc44f843d08160c4c8c7440b9b160ecc6c7950c8753080ca7383a910920f441ad840b2b66029a3a4c05b1ff10e261c493b28a73120422d43f99de617aca674385a9561b241c243b58f1a133c3624385a94a503c96543678dae4cd2182c1912801067e9e381ad2785016e0cf826f00b61b6c112c4930a1a022c2c2893929bd016e0cf83b5250a016a0c7c4950d01016e0cf83b504de016c600853922a202743fb889f087a184c30a861b08761fcc45391bb03fa01b421382bd1fde0e1424a822509be0144a4b94d32802471cab293951d32192c39e8231275e23940c7868311ba23843a4884b10fa093418283f902360d9a112c09d0ff21b7c3f991bb084e45e48268e331c5e2e849f385270d1e04448c5819109c24e5405481cb102a559402782a907f2089266cd49729a650048e38231133648d4ae24539833e09bc29c809926e61fcc3fa8613114e2304ae98dd71c12584436484950d02192ca4b919927ce461a600c19f04de2aba5d0c48100be4e6a557c4952ac522068bf8e210dd114e608a8faf2d8243a21dac8f1033e125429c83b50fa3139c36d8ed0876b44443e888f101321fd446092d48717017c14f432b81321fd446089ed299e135c7dc41eb8922142202dc19f00b64a149b9861f0c26067c13781eb0db6124c19541eba22207ac0cf826f00b623c404c93730fea184c4608dd7223e4ef413e960509022abc8c386c92a3d07ae0cf805b250a1f4202dc53904fa067c130803103fa0e6403682bd00b602649b987f70c262044944821d2c0a58fc18181eb209a125498f8ba102220eec1e483b501ba2fb46008be5017a0d6c3ae83d11102094a0f5c19f04c209f49b98613043a584434f84950792300202dc9390a72067c130827d043a0c0c944838b00b607ac04c87f70fea20444608d9f19b24c7c088816d01ba02f47ca4cd983d602643fa88c119b1367e7bf8dd71f0d07ae29c90431272067c13e805b033e00c4130827d043e07ac08a80990ff61f5c9f7829d21ba067c130827d0062087c0fb928924c20454b0896c10d92367c173840d056d410e08a8fae87170e2c29cc19f25421a6c21b86db092609bc286808b208614e2342c7450e82) (ReplayFast.packedGroup 6 0xfe22b1c46300b209bc043801101160cb497380950ac60ab415786af016212bc45e815b03051bf637e922a917b0bf41c986fd278d1abe2b1846325ce09bc04582af012a4ef41d482990d5e0b6c364832d02860c640998059010e02b404a8091117a06bc0c148bd813a025414c8015119a06e42d38159117a2f848a890bf290d22f62dc8765097e1e3c37b86988ac7118c137808b07524ef404a80590ac602ba3e9c46521a91abea7582ee8ac7076c14c82e487f32f848ab9151217e302460343a988c601641378087002a022c97380910dae0ea4275892528e23a0c1f78101266e15d42b5857103721a1c26785a7097e1abc2dd43a98dae118c137808b25ce025402c838987120e9e267826f0dae1a14045832d055a0abc95993c70b0a15fc38494eb23420bbc34086bb0b76169c0c14389815e53ec1764151829a0544002832b893e09ea194c04527150a7e1ff83a684bf0f14075425591c22922112c5350a4507d62d092f0838f097c12a834e825304a436b81f504de0894195832903ea04a414f83892c5a09bc36b82bd01321fdc44f843d0c2637c40e39151092a1a1c9d69111060e2cba0e3c0990fee227c21e86130fea230440887f323761fec44694470a4a015c5ad84db2c22533c2f18a8d0eea1e1c19083a92ba617ac8ab83f9060e0eac0e381c90fa602921fcd11927ce442a1d4c49509b601b41fc90ab060e0eac5db87c71b3a0ea21fcd0bd27ce42fa1c4c1f506560ca414f904d01321fd44608b5b299e0e24ae985eb20aa4f9c8244389a4c6404a0ebc28103ad0cbe26b9478865307d4094829f06510cae97381f4865324e4b16826f0dae37c497383f9013a1fec3fb87f5111a227c460843b0a4a1254343832b06521b5c6f88a8d0ac61dd445e832f2ba63fdc1c48fbc865f3e7c7d88fab0bca0cba195d62d0dae37c413792e707f2125404e87f7113e10ec29287fb111a4f9c2f98a8d0eea158c19588bd9f763fc47d48749860e3452195c09d0fee227c21d8525151a1dd4340864b10221fcc45387fb111a3ebc19585eb1f863fa418384d708aa0eac00081c901b90cae197832a8ac745447d18fb50712455a1fccf7f1eea3ddc04c87f51182574c7c084950be63e1c1c4c5eb065f1a1c5e38c71275a080c62041f58252367c1978ee703ea0cbc04c87f7113e10f4a23829f00b6109c15e83f9209907d619780990fee227c21e86131022251c3fd8841288e14943f981290dae0a7c02d8427057a3dfc73b8d1b1a3237c48a881f51fc20e2414089711f750e2626786d706ce1afc3c3838883eb1c7c02591dd19d601d40f781f487131b049b8847d0ab250941c4432f8252015c14f805b057a1d2445e8b5b065e02643fa88c1299e178cb0887f7113e10f430987fb111a511c29286d7151a1dd4746856305023b3c77a8eb90f8e5a122b1c5e3151a1e1c3ba84cf01321fec4468ecf1dea32f465c8ee10bca1f1c9b78eed074e158c94e432f81321fdc44f843d288e109c1fc832e917b39f445e874902520a7c4a78129288e02643fb89470e9222f414088110ff621043f984271faa3f044b8c1ef060e33ac4b4c205000201bc06e494f81321fdc44f843d0c261b5c35f87871faa253c0eb83210b6a2c3458b83071f3e17ac7e1494f8dae133c04c87f7113e10f430986c10d121afc3ba87fb0fae05847ca8f9b04c6300410e48bd853e3e123a4c0990fee227c21e861302520a14b2a43f98e3e02643fb894716261fca0ebc6d704c618ecb27877c825304a4b0e81290e92075c1fc805b231d0fe602d84db13da2d6c1fc85eb0bce465c9f3918487f3434c9f3951d21cd075e9738129853e016c21381d71a9a04a4755809714021fcc3fa8525237623041fc8ee50db62fe44b88edf060a3baa094c29f03ae353402d8427057a01144a7960d0132511c3f987f72376229c4a3889f00ee10f41b0871f167614940888045202e34fc0949395208a414423e88bc929f011414f805b057a253c962896921b5253e69f904b1a86253a6a6c05b1f0639ec7d692c50086012c04b8fe50fea4cdc4608ff32ba634d47f641d7ad7e0a7c3a4805b084e0af404c94470fe61fdc4a3889f087a1c7c0eb8ee520962c4eb068045294a0d8459d41d781321fd446094470a4a070402d82bd16b6533c2f189691d163b7c23e81611d3a4dfc77585a125e2075c58949698132511c3fb889f087a1c7c4a387f3084e583402294a506c225a459dcf4d19d525a669f8d432a1907d608e81f492771b64424c4912c351bbe27186ee88170e0c821429f90920a7c20548e189ca17d4b6148498816367c4244129a94a0d8402284df08ea54c4a0091c70e7e03d411583db11c20cc49ca8128865f0c4c19748e186c2011496580a504522382197d44701321fdc44f843d0e3e251cb0694a5129e0d8419786e715a521264b4840b02e624e40bf80d302ce21248a880990ff61fcc3fb87d7111a46ec8db88a7128e227c21e843b16763a6c7548383030e410c49d814c9677149436b8045294a2cec54690dd272a17cc8c54b3b847a58341b080450e3e454436b82bd0eea32246a68117272a4ebca6985b5167607140e494af29ce53e41d54b3b96762c5c5aa928b050211f41ff94e7220535369ee905e90931b5c02b809909b62d6c3f987f70fea27b4a2391bb128e227c46085e30a4a10f4546871f0eea))) (q (ReplayFast.packedGroup 6 0x40f404b87fb0fe61fd43eb91b7116a2304989849b093e29dc841965f22d6179cae984632add09660d580ad04b244048af916509d651c423d829d2c4645bc8e493be84b308d43e99178833f021c042826b04b2067a0d5c0592c2606aa0eec337066a1ba20d5c0ad03ba40f406381ab02fa3d4a0d5c0ad21961bb48b5802f035623dc8b241ab8356361a0eec0ad22020c447a981dd22ca1e5c0bb90ca8f2f02b4a47916f005a0164500916b09da502cb2f93f50f2e24b4841829d010602f49df811110aa20440c0840d228d280626b868f08524cb44b8c16b21050c460569101062202b4aa8829d09ce02743fd87d7277e590c8b74311815a4404188916490d34bec8414311815a0c4497390ca862302b402c80970ff61fcc3fc87f50fae46dc36f88c1062245ac276965f0f2e02c4841829d030a29dc24f9312862301642f395452ba61b24231826f10d2022c08893c7039a0ab41884911885e00cc9044835833a02c4257815a818f00bc02c93c9026a20d4488892d2a9e4d2416b80c70ada07a24a7c48b13cd04be019848b025d23de248949090f717ac27f46e98066122c37447d38066121ca4846e9a78e02122dcc9e3040627da2b5c7050f1d103618380dc87670c1c10441cf83de050e18391ab013902b694280ad039e050c79c43a9a57605321d3c26f1da50e266a28d41069d07768d7955105a2124492541db80b202442188dd311ee48249e340ad815a050e137969a815b050c0ee81cf1ec602b423192c8815b073c9bb8f69015a3db4213805910b2226c5fd80af033a59fc78e4143886e0ea40e78cf51ec6050c23181db09d62494a388e83011a0ab4157887a8287073c0568f6d10b2227c46181cf1e5a02b47b68cf519f209bc24a808b02861ba47b48e19065b1b2c7b840ada5ce02b215bc03124c102b6b5b80ac8357118c19640ad815a118c0d584e72c4506ae0568463291e073c02c84cf03561e5c05882ad055e0adc6e9826f2a4623dc741845d02664f1c2b8856b0ca606e467486d70b72169caeb83f8856f0ab42678463291e09bc36b8685074e022c95982850f1a16142bf83b2835702b4231948f096213ac36b959d074e01640d580ae83b73d8c2328f5c8357118c13786d701160bb4ace81da815b075c206948f039e01640568cd519a20adc0d5826b02864ff215bc4b109d6523c02c826f0dae1254ace8389011502b60568797055e0ab414e948f039e09bc36b849501161a149e387090b7225c430987d2815b103425886d72b3a09bc43484cf291e073c02c894f055a1f4c309943f1a2e02b40088301056d253e25886d72b3a09bc43482ed092a53ac045440da91e073c2068f390f2e0164058894f0dae1e5c14e948f12e212549f383a692e356746f886890c2650624a7c2af0372040445e48f788fe023245ec26f27f922c6ab6808a881b13b427584b1291e016413786d72b3a21a424a83a701161034057486980b20abc05783e505d91f4e0f791ed1e260c1c7a541cf886e0ea40e7478b89224f2a1d4c49307511d9e3c087870d6257ea37fce451c8e0d3a357c7470b19182e6c68d91069d158e26785a10f1a17cc67340ad895e02b40ad440d820206e20e7c49525ce09bc04593bd039e016c21b8563055a0abc20686d70d0a4f1c38489390b731a1c340857529da4682206c08b081a4f1c17d86fb0e1236ec3248b57160e080c597456384de022c02c80af0ac61b5c17482ed050a076a2b1c1cf00b601648fc84ed09aa0cb42b1904b202e21a48284563886e4ef4137840d039e016c02c91f909da1354a38808b0222476c872809d0fea23042b1860b0b72443ca6b91148c1701648fc84ed013a1fd4460860b09aa02bc9e383e505da1b24969918e8c1738ecae98e2a8b7302743fb889f087a20443f988a70476192c22a800101ba080c5834563a2ee574c8be41cf886e118c0e783a9aaa20ab42739623277a09bc36d808b081a14342c292b30ae23a0a128c7850f15073e1d4846304de022c97380590266073c49294712a460fbc12843f9a9862c720e7c46304de022c1d481cf050a1b5c34282e9055a4acc2c2857f099e1e341d9d55b0b75073e231826f011604cc0a183a900b2021c00a832d25ce4ef421b8091039e0ab415786fd081a4f1c17d82fd0df61c248d086490d321a0436482d505b60f343ba816d0b7216c425f83f909da11941d943f9ab3638521d9c8cd076623dc71b85e907f110363a087450de61bfcb4741cf88c609bc04581330752016497391f9015e13b40e7840d04a305b40dc41cf88c60ea402c91f909da12bc25184d5015e09bc045813302220cb497393bd00da0af417282ed0d9209441e5809d0fea23040b685bb0a4a15fc0e78465290e1f4caa28d52839f06e41f9809d0fee227c3f991b7030a0eccb3081cf2a22500c88841cf813a1fe436f83f9039e1ee43d38c7e8803080c43842518d92061408885e3298a16142bd857102da02741fc87f30ff2521c8db86df076659840e784010f721e9c63a8bc9187231cc114843904a2320c426865911623214227846e87f302743fd87f3290e177c8db83b3134a424482593df23110ece1d992e921b50ea6231805904de022c19692e7277a025421b83a90ac6374c275892528e23a0c22e82ad02020fbc14c826f266e050c2ba8571117a4f1c18c87670df6513c30582db0f1e) (q (ReplayFast.packedGroup 6 0x37ac6998d4383de4c6a68ac18709b634541c18ca1008a4b7c401894702fa34cc08c93d72976118cae88de49a2b061c17e8aee9a0736540608ddd1a06345467a8d25067a0d040a381b509b6061c6a18d45050a026c3f991bb236e24f4a0080a5000205341c18ded27ce37aa6a2c18715d1350e0c395b5067a0d040a381b505fa2bbc1c18ca1050a2ba2676c18505fa0c046618cc90322056c2d68cec9a7f4b7ca008d3f19c534566ee80c11b2a340c19e834105fa0c046b280930b4e056c0c281bd1a2a38046928cf509b6025cada87f32376029402189111971345668a8e1d1a8611ac69f80970fe646ec6a293e71929351626d96030149350e0948cf49a7f4f9c6494d1588ca34fc2329401100246ec3fa8d149a7f04a46614d15917e025ca6785eb19f9340e0608d951bba0a1ca478d151a8a350c199834105fa340c0698119028a34b49eb81811a1a0e0c5be4d2d82d63592681cd0302fa05ac6964d03867a0d040a381b502fa0bf46818187030234fc6994d43992a0bf417d818102fa328464c8d4302fa32640c08ca105fe0bec01b822302d6184c64d843d030e02f41c1948b1135351668a948f050e0bf417d846308d61b5c0c0817d14ee328464c8d43993e0c1c5ea816b0706326a69fc38317213456a478d1508c634fc9c48ca29a7f3454231938908c6523c143833306820bec36b818102fa29dc6f28d37028a369c183811916f53456a478d151a1e328c26d804518124b7c401894702fa4e2c69b4c0985fa0c040c28187032235546048dfa98734e540528c3919613456a47833f068200e4047842f1a2a48225eec69b0e121bec17d81fd060e187c3248bdc9a2b01ac66ac03927a5236e17f82fb25050e1626d87f30fee1fd48dd894711820e1215bc46b025106c613082b681874b3445440c19b2a377406080c303623354217809111b634542348ce31c2213b426485a12a6a14f48dc84bf0c2618e43ba8689012e38548d886a691b7345446d842f012200f4904804319ea346e01e82fb060215140758c8582224d3a46dce1d11b633d426b942f190a17ac6a548db818e324c65484d71a8506c606180c11bba031c69f81b111b6346c6a68d451925346e17e830119c638442d095191a3535364408cf49a7b1b2c67e48db8e02328c66f8d37285e37d2380c63f194611a46fa463f88d648520d8c0c70862024417f830100ca00ac020863f266e32c46fd8d3d19da236c0d882811c7518fe063843101220bfc180806500560104384870b0e02118c9f0863f1bf6236c71d4d3f818603046ee8d3f19be025c3fa88c11a9a37d49f08dfa9a9b031c65184d708d213ec2f58e069a7f059c66a8cf51a37031c69f8d1b1a8a11ac4408d57012e4dcc3fd87f30fea184c3eb91b711823534a7185010d9237c42058dea9a9b17ac7114d45818e32a426b84651a873f4c65f4d3f97f6485402d4d1b9c2a22046594cd580ca250256bd3371961250699b8e3e91b732c45fd8cec8187030c6ee479585fa0bec64d8c9f19421d7e18385cf87062caa061c16b067e0cf419983411ace05f468a80c706660d0417e81451a92046456f8383030237ca060cddd067a0d042de8cd5037203040be80c303123592061cd15018e0ccc1a0814515ae04646a440c19aca345467a80078b3206242f384d90fb6001c06180c1012e1fcc3fc87f5236e22d442f86df11821b94b3e85cf0ebe0744ae9954507a21ec43ca84691282236c2a94d17867e0cf419983411acd34560638cb899ab377406382fd0602059c2d3815b02d605b40c28cf51a92179c04b87f90dbe07340e8811919420ffc65f4c8593da331a641d24929c531d617f830108624c32639c46b13d931c62d693f289770164488440786a60e6c25d840698730614604c5ad02b5301e01a8e631b9918fe36b8263050218ec3be821d0d0e18fc17d87550e1a1e0c18e4c01899e4dbc3c386be97ff18dc6a84a7784c60a0431d8a770ef92fee235805a8d43132429e91b90d42531a06fc0df01ba10e41d086a6819f156406741ad835a0d3c15780b68b3f21f42cf4be188ca016a065c09109da16842f98f91019525161319260819716842678541019646e43c389449793012c47a943127152f1e9e78ed4976f0a1c5864b5788c65742112c4d111cd033e0678224967713b4b2f81af00322ffa589c463258d155e25885f30aae512a583c263050218ec36b877d2caa29de10e86870f0e562a500c5970aa107c696181f0925b1904a9a488188ca220247bc04b08ca230445f88c3113a229c4a3843d291a01dc309864b047a19fa440d2cd1e1521a63098a8c8d43184c35047d389121a023cbc0bd28751bb600893928dd346e49c9825088f7184ca9a431186fa056a14fc2850c725952135c469285d0966233942e846b58ac20641dd961a55b456d41db8ef60a7a0d5c3630495067e42c88a11026187c6ae41378e5e0c82097d3710769031e94280c7015a381402c9612818f02b402c8091018e244470040c780b2584c0d580c7015a457c7a984eb28e200b49fb82ad03b5031e0d58059026e4f24063812f26ee02b48af916b207a24940c2819d10d104de12c81ab00b204dc11a819f03ba22020cfc23521aa0164019819f129e411a0cfc059012e1fcc3fa91b711824f7cae9908d08c6067a09bc0ad00b244048af90cb124a51c409b8185053a) (ReplayFast.packedGroup 6 0x255c6864ad780fe336c0608ca101321fcc8dd8b211bd62b5c68684db12352c8603f8cdb018202643fa88c111ea2c06368915695af030415e8a93867e5252459cdf30182365415e833d066610641fd8b108d2317ac2f39198879b10841e644ab851618ec94b40ab88ca32ba03fcb0112964f3c06082bd09e201fc05584ab1ade35fc6c28d0909ae24748dd88b3117e363436783228957060425584d301820af419f833d09e24f3c580807f01560ac419984190d220a84685828d10a51a4645986911b4522ce01682ff05f60a3431d8222895713c406082bd279e2c0403f80ab129600b419e8333116612ac20c8ad709ae2a4c6fe8de51a1e1b3c1fd82a11812564a56bc2bd067e0cf415882fd1a2637ac150967902d6355a549c2ff05f6135c5498d211a1a1b3c19188c1118e225483991d1189e184cb4a4a9389ae24748dd88bf06461b443678e4a9167369c6d68dbb1a1614562328051164112ae01682ff05f60a2454940ab805a023c19982fd05f601642559209013e12b44b0895f24d65ab44b3839b015600d46d395751bc902ae90196251b4501fe580894b005a4f3c04780c1057a0cf419982fd05f602ac28a807f00b24824b12896112be10644b3839b1bd61194312c49512d501fe06093cf160202ac28a894b00fe361468484d7123a46ec45f83230da2366a03fc0c1057a0cfc19e82b1279e2c04055851512960ccc0c0841900fe0a8459283fb1bd6119424a8b2680ff030415e833d066602ac9e78b010a2a060420c84d3129600b404787090e0e1bec17f870b05f60c043128d0d08ca0fec429896715da2d0401586bb00fe2b5c5a34853805a027a28ac2bd067e0cf41a08d7f0a2a343c15882a11812214c0b4828f036a2e32429cd7f057a0cf419984191bca1a461fd8b248a2b35fc016808f057a0cf419980592412589420c8de501f30fec4b340ab83fa2c044a5802d279e030415e80f91afe37f46fa868f09ae02ac687805909565a4a055c1ef0542302402880aa81f303040f782bd09e20bc4213803510a636346488e151a420144232891d0542200440191bb23ca22743e688ab117e4c4c21d843d0a2a534cae986930d221c7c45980f926a9214e3678caf10a611941508d1296470a844294b0183022c02590c6cf05425182580c0c1279e2c8459182bd067a0ccc20c833f04e62c046bc8da3048a2c14581c40322ad2c0606093cf16422c8c199833f057a09cc17e82fb1a2a0fec6b7824516020e6c5814d1581824f3c5908b23057a0cf41998419067e09cc17e8b37160a0e0c122816b1a9d2c8e15e833d0666106419f82730e121bec17d8c9d193e32841fd8b1115ae2bb45a386bb0c912c8606082bd067a0cccb1b8419279e0bf45908d7f1bca0fec59b816b07063552590d20301820af4278833f067a00d4158808f006e345490480c1057a480c278803500860cf4199963708322c842358c9d194232541fd8af69643030415e84f1006a0cf419984191a2e0bf417d8b2116462c941cd8def2946343268bc2bd067a0ccc20c87070df60a846848d0d07f61e3c5764d1581820af419e83332c6e10649e7833f086212b400e87011a2a0a3468b82b108620bf417d896112be259c4ac839b057e0b0c65095571bd5345e06082bd09e200d48fc8d7f1bfa379414e86cf284d345601b84ab013d340e8d993be979311a45e44ced8d9e555a57dc46927152bde1508b2495db0bf417d8ae9965a2cdc1cf8b4e95cf32e41228dbe95bf32a41228dac95af2c141018b2c81bf02f49c39484818337740608d951a06037a4a5c08f1a291656047842f0072482206fc0df1a49053e3658d2a81bf0cf41a080df028e06d456f818709b6026c3f987f5237646dc49e88c1014a5004000814f0b2a2b5c4a584fb0252178c7318df525e237ea4a5cadf01be026c56b84db030e1fcc8dd80a50086500449e833d0682051c0da8095129600cc4a58031005e118c38486fb0c922b9c5748af705be060c57c83cb1a2e1a7c57d4ae78e121bec4a580310c92118c17d8aed15ee2b9c1018cec9a2f3854a918e3a99db36b4a918db897bb036c104494b929a252c9044ad781be061c56f87f309b646ec0528043280224f4ada8ad71951037e56f80df00a233b45ee8cef88d20c4a5eecbdd193533b606f805115be136c04c87f32376029456f80df1872398c6044c3988ca04a25eec4db01361fcc8dd8bdd0149037e56f80df1872358464d8d5717f6355402280990fe646ec9ca8d5f1993579ca934c3981be2b7c26d833d0682026c3f991bb199232a461c804319264cdc0de4c3985fa0c0461c4cc9ab6a2f760c28c9281bf2b7c52480df17ba345c649c2fd060204aa5eec33d06824f9c0de40dfa3762b7c04a84db05fa0c046ab809302ce169c0b68d3902b6025c0c287fb0fee1fe405285df10221b7c0218001122237d409484631bea37ac70a868f01be04449cd8dad05322f7206fc0df039506c613f81b095df07bc1d94adf95be2bbc6964adf95de136c19e834105fa0c046778cc919da059c2d3816d02b6336c0de8adf237634fa56fc82f117e2b7c73193e719be338c69e832295bf331c199834105fa0bec649814502322b7c0e5839b15b934560168c7495df0cf41a08147036a2bbc67a494584fe00dc4a24aef83021344047818705fa3454016817d15de239c63a83831b46)))) (q (q (ReplayFast.packedGroup 6 0x1cf4302914e820b04140ab8c5d0f6231fa0abc7af0f8e31b2082c7c30f821ea463041038202040c05840e5820a055c072851e92871b2c8ab4113883e17ac08948dba3f20fbc05848b389d651323cac0452b951a865848b0505862bfa31fc03d1bf1158ea1b948c8a9f0f9c25dc3e10ee50f361c2803d00fe0454700414f829e00f403f8115079a584403f86cb1b8a0e1470343cd80fe1a3c69586cb0d4234343bd922f00fd0e1601f826311b5053e03f89570d921b2c0a7807f01321fec3eb81fd012a1a6c01e93bf053a0f3465f84bb082a0a641c244bb80fe02643fd87d7277e0a7401e869b012a07f41e68cbf0fee251ca52823d05ce05e414c43cd84de1dfa0a7c07f029e255a17fc06509d6117203fc4bb00fe3802040c4db259501fe03f80810d420bec054803d02c205cc17f40ad815a04a217fcd491be635941e68dbe835f0bec054c28104c618ec10e4081810200f40b980a880770bfc17d803b044102a6054807f0ac6153c0d78cf48a9f02a403f85630c7e00f40af920302ea1e542a788b28ac70cfca4a8943197234942b18ddc92af5844692494388d632e22b1c4db008a52da2a7c4d70646230444e843b087a1c7c4618947117e229c213803d0382012caab948d2906589c1b08387042a08ac2a78905041a207c1008ceb0245102e294820c835f18fc01e809925a65844a8f87fb0fe6136468987d7236e38440d38c930ac606ba1c4c09105fe0c042189588815302a4006802f00620e24204808101321fd44608d2509b613fc20584651c3a25042f28e52810302046ee440b89b64b4c20584db13da02046ec85e51bc1102e20593e716b63742205c6d116b64f9c711440992ae33d21c4c9571bba0e24663849508121194b388ce28813334401e82fb165e0c1c0bc8cda8713352401e83891aca00f4204846308ca102c2758e1c88174ddc939818525f659c4708440981321fec3eb803d26ee102493991f9030a0a7451092fb093e4c4c6dc440989aa020496940a9807a02a45628d24835f37ac2058d56815302a40b9803c8153255c4a18cf5067e028419e82b10732136c4ab803d01321fec3f99073237606bc2318ddd0542029c0548043027e01b4044823d23ee0b1c3688409132a265c90441af867e028419e82b11bba0a840d78481141631d24a1c07f12860bfc17d863b27d906be5498ce3035e5842549c4db007a471c40088032376227445588bf0876534ca3c85250a9a178c4b4c13f092a162a4a1c0a112ae0cfc19e82fb05220ac44a18dcb17c62c324abc177007922ce6f58dad1a720f346ab4835a5ce00f23e9c0c700691d7e265875e8f2b1e5464c475f8c724cfa350c1790079140600189688977578403f43cd85fa0bec3af438985fa0c0441a41af8da2388a060c6390fa501fe19f833d06660d0437f403d89e20cfc19e83330682030415e88b312ae024401a807f1b1a37f421784bb196606bc904803f007a36ec1398389028a091408c8ad8835f22cc03f895701820af427880351bfa12ec6598d8d1526010c0328e1508d250bc68d8d4080ff030415e88b309e2255c01a82ff05f61b3c03f81af0976369c0188b270ff6177c1349618835f2a4c96780c1057a13c454986cf1166255c01a81af0a02529c27e8f7b0bc6136435083cd1c22490c3ba85a124ed1a8604886a0835f030415e84f115261b3c4598957006a02440d786a188620194a389209053a02643fd907305962b9c01f8e00835f118c060807f0d9e0f340d792c71b5906be03f80c128c64b1c64f407f81821b3c5498957012202643fd87f50bbe230460481af28e20f3403f846315be518c64e95451962168435084ed0d1251da56fcc0912ae03040d7947103fa2a4c04c87fb20e61b3c6c28adf059e100c711407f9812255c03f80c1057a06bca38833303fa0cfc1398a9301321fd446086cf1166529c56f829515f90f3606082bd116613c44ab80350e02529c6fa41af9812030454980990fea23043f991b70ff61f5c2ef81fd0d9e0af445984f112ae00d403f833d06660bf417d8059097635fcaa28dfb09da02dc0c281af1aaa0a544d2837f0eea0f346f24c0995262b5e04c87fb0fae4bfa25dc0910975255e4ab80c091670304459895796423022459cb270fea230456b8a9312ae22cc6ca816d02fe31c427f85eb1ca531c624c84d7252a38746b29669144130260608b270ff641cc6ca96911ca52c9e04c8a9295af0304040c6d11ca501f6040807d00552a4e03f8cf492af0cfc06082bd067a0aca488d423058d22ce06082bd067a0ccc20c8d9500fe0cfc459829112220fec4ab8ad715260ac45928b218542349256bc0c11b2a0fec03f82fd19c6026c3fa88c116422b5c5938b372ba60e0c7088c711aad2c8615e833f067a0ac457b8d1292af03046ca891107f601fc15e88b305220cf4199841905fe0bec590803112ae2bb2590c44d0182365448883fb00fe0af4459829103fa0cf4199841905f62bb459686bb0d722d1c5a58721164e0304368807f19fa026c3f987f7114e251c5904b2788c64d7c3804b2181821a6c65c91dd1603467ca464ad7818236541fd82ff05fa0bec0189663143a28c41cf8a5b12af1aec9f6491180fe030415e88b30522336c56b89571bd62c840488059122237942328b012a3d2c869a28d0c92af00c415e833f067a10c463a96630562) (q (ReplayFast.packedGroup 6 0x1c5e17e82fb121e0d6c4ab8c1d184630dc61a839b0e2e1d324abc35b05fa0bec4ab8c331842306c115839d0e3a147a4abc2fd05f61ee44ab9157073a305a487cba7175a255c5d745ed8bda0afc4878df28bdb0cf4383921705fa0bec2f68c6d187e31bc6248c63178a0d8c3888bb5873e1d36115851e8bdb17b45a7822905fa0bec3a68c3d188e0d5438e839f0a3d1d36388914f0f42213c499874c8bdb0bf417d8bb517762f045e1839f0bd94b2692892810062498435a8613051233d495dc6c925d2391295bcb211bb94946330823d252e1b2438386fb067a0ccc33686d5256e377472992bb08361e3c9288df2a577377496492bb19e94b2601b82892c894aee59091f6a55b0cfc19e833325594ade19f833304e6557419e92ad8682377437f8dbf1a4a1e7470e52a7a55a477a950c6b90f42296a94ec46b2ab14a0601896a297670ff416642c9a5020b22487c2fd05f6243c17e82fb073a0e845d952978dba1a6c942c07f1c614a0e2619282980f031c6035283892249fe2fe8506a4f318fc0ba8de4a4ef00dcb515275a37652e2931c4db2afd496626d8ad888f711ec8e85253966a0e6c59f525187fa2bb2926c2a1277d1e761508d03123917562ea83f302161e743828564a4870f6c07888729fcb011426d809906263f944b1523fa3ca07bc97b87cd0296521291ec46b1a1948be02294bca4571b6c93c52158ee621aa8eec92723a9476e1f182db084147561b1874e8e971c543a541f7806207da8d2c3e507c646928e9c46700b54736494874ea39324bc49488e314b218a4375852a9a1b136c6864257806a44aa0fbc25703ed039e1dd80e6a36b08c410651b3894a12dc36251b188d64b4a8d5d2a70131469e4c18959058225428d2c059015d467e92c914f86c608a4127510fa2a23b242349144a207212c12740e781ce078420f50bf83ce107a844c5e71ef5417e2708ad898eb455c8a985e522a1183e307847d0cad0db61f281b881cf0db40f080e703060894ab6436d81ce31d41b6816120bd07de0fb821ea0bf12540a24c7598ea0aea82ac2292a0906ae11481ab06c61c54a8150518e821d143414c758e661bcc828836d05f6039c63a956c9bc3039cab64c7583c2051413080311bc231d48e683e5251209fc0954943a2aa250c8a8412b8256060a828c3e103c253aa824d12d0d9e45927f2c7f7128e1fcc8dd950a9fa752743f34fc3827e4ff27ddc6770a193ed630191509f5304fc02f847f29313dd62ae95231eea4bc2470c46711c13dd60d48f749f2b0a3410f4f7fa5e64e527bdc4db1242527a612cc25185a1ecc6184f75a7024e647a6c13124a5164608885909e47136c44d889f2376229c461940129a6171427d4f0b84260c6a707c76b0f3137f6269808f09d221962f985a11bf906ee183820a80cf17cc2d0855d2a464bc4a8780670375218e4318865107a251c7074eef904a47941bf4ee5870645040f792bb2909183684b81911f3107ee30681fa9d4b1bd438186489d37139c93f91a8911f108c1f4888e9d23113c7704e8386860cd41394e7782de43a2725c48f29c12026a008809065d390e3c086ab0f0e57ea715c93d1491388e9b591b529913866260848329c133f60258cfc9c0f17d4282c4e50a0937f6218855d097e1a5ca254def81ea47526f6c53f237137662538dd89bc3022c043805d278d376621794050a85374600293d086d7082c03880dc86370dac18d481b86de206a643c3e503be06f2634c2132759317e6338c8718be31a26e5d5cd02893716ae98809272936ee21786331aa136e69ca88092a89368e12291dc9a8306246a041eb898e07aa633c79118cd30263d68c089b3f0e249f4418d8852390a05dc18d0175104e13e84129167374c459430d8e460c322d7c4c329c1033e2d780ce8efb0a043be4d89807a36226cec07f1c55366e26f92e28c8f132c3234d9189ce1ff26c6c2452b01361627285f929fd35ee3018d798db614326b7c5fd2b2d359e1228099235a1fdc001959e9ac348f404b4d5d833a24926a9c53d25a1353e0c38d4a9a9b06448d349e788fe279a6a5c4db008a50cca7144dd8b8a454a187c46909ba166404b8a210fe617141874d458db6363a6a0d3df0bce04649264d3f88ca2d6a69ec4652a3d34ce088931e9a5b017c8e24d2b827e125495f4d1b891a49d268bd2030fa53456231930497ff091403b462d8c5a2ffa689c2452949343627e94312719342e2358d0989b61b3c49084fc99db09146764cfd89ae11a4a204ce3851a1b0266dc4b10d79334602280992b061fca663c4832ba132ce26185fd0b4e14f42dd848308861cb421780931da21d949284c9d8a7a5172649c46508753246019934a93f327e4a694c8da0da44a40cb8fc499175acc10f4c75802200640434c7198be321c635cc5f18e1319e6358c8718be319a635c7a90f621e8c6354c718f7a323262fc7c30f5a317a633c7a90f42319a62fc7b9191530263d087ab18bd2f8e09f84910116180c28682d904662f8c33b866123a6164c15c955d0a3a4ddc8d281a10ac92f8e1f183ef21112446150891112312c9ea858076961348fc04b4aff87fe075257ec11927412b7e2ac845a95b30a84a2a4ac58b5a024c218960a95274ca4a3b4a0b801a11124cac18728010f6607883d92a25255e3dc96a68a3f0c24791824e861b0d5c06d830c82af) (ReplayFast.packedGroup 6 0x5232246c48d258d172e38a85111175165638e83a10611142e1b7872b25ca4eb2266c51101b614c2216c30d24620c9a204c72b2b1505660ac8390821b1cac1b7831e820f0434083412581ea04921c6c0f50a22036c2a9923302490e16707879f0d850c061379414829f136c783414b80d606d41c681b500d60e140a58cdf24f20c0420483071b4d052e035814b036a328c2168d0f008a0e146fc84db02c235546ee814f012e388c38087f31bf617fc8dd93a303e910b60da806b085a05e46f2442d836a01ac0bb8cdf02c2355404b87f3236e0e0c868926d053a1664b298dfa881306d403581611aaa0bf417d85ce871b05cc69b43898c2629721a0c46702510cce2339530836b0ccc0da928486670ae4b3a8332867f0a1c99a43339bba123c3e8848f071206d46ee833f067a0ccc1a0890f09ca138c0de838d1c2a34843058e3b08ce10221c6c33d09ca138c24782b9067e0ccc8f4838d085a330c14382eb139a23aa216c33d068206f470e84671c7e3654204c19115e50e361c68128836b06d4202c2b91b1d0e362338e1c8713052c65c4385857259d21b5c61f15390c064a28ddc836307bc30f868f10b224348f688a3073e4cba0a5c1b102960c020d8c1b100fe052c71841b183620ae470681b59bba38c401e81150e2d06c60da81b08603377403588351bf106d69738ddc836338fc01e81b1036a052c674894b1c1506d601e8e311bba12441a080c7067a06f415c82fd0602370c0ad8d251c5635920d8cd951c7e0d046ee80c7067a06f401e806b0e121bec1b5838503220e240a58ce90362523c3248db31b3a187c0da8b94871301ac70043859bba031c692436b9bba031c01e82b905e2212468c42f180a23dfa035ce6300d5052e15c884880d701ac15c8aed00d6052c19983411b95052e035848505721c2c1a085fd2bfa14f4a8d858a80d737741c28dbf1bba01ac1b58e31007a01fc20484cd01321fec3eb814b07120bc20a5c07f007a01ac3fd87d702964bfcb29414b8ff61f5c3f984d7085201fc0f7868f290a224440a8cb10296012ca1d42f19bba00f40e0807f05720bc417d8c8f03de026434787fb0fe61f5c9df9485053a0f5c1c1838d2ca637ac708841511220bb44b2842d0856257411e8353080a46b444b861d10fd1026204819d095e2b5c8a544cd807a01fc64d80990ff61fcc3eb88a70d1e4efc14e965328e2357c6ab84d9085211a440a94830b7e27b2243d535263246e21b5cddd090e05841b543cda37a1e521b5cddd090e13346ee806b012e1fcc1b58173079a325464d893d199232c21e6d3d3001a35244a08d651c4634921b5cddd00d60f340a780970fe605e43fb881123761fec42081c102e60dac64a8c9b193e32846548c9908520144a0080bd060e1f2c0c980dd03da54d4914861304150dae2348deb1b5a355c69c9535017a0c1c309836a899b121c68c8d5b070a36cc656806b02e634ec71180bd1c4e17dc2d080970fee2044af0817902e634ec26487070df6454418380e10a4a1e3c2dd448780d600f46c48cad1a3201141c28db3090e356c52491bb236e26543e48e0b25ea34ea243c03d195a3624199834105f6059c0b681451a76454408c830715b9102617e83010b9501ae204806b19d2120c204806b0572586c674406b807213342ca8cd515ce57942d982b9067e0d04286850b090e139c0354aed8c06120c2864ae782ee00e46c48ae7018e47f4656894527b60a0c6d98d9d22a207bc0b58d5b0706521442a88111eae05f469d4ae799aa165419f834100d606c46d991fd036b0a0c8a8816b1a32362419e834105fa0bec6ad81b5030e0e0c5cd817d060e34ea0a4c0bd03de4c2491f87cf1002215405281492909255e0229274922b319c6388c6e921f0ae4afe41df83be02c20d3c4ed0bee069c93446ff89d60194a76865f08c117b632c866b05fd0ae615c85ed197209bc37f45ed8bda38c403f803d05721b244878cf5022a026470087fb0fea1f5c46088f51c3a0e2469284db09fe394c2f28cc91c7d0e261c49471007e0a749df8dbe921f0ae42f68e31007a05d46f9807f0d361c1c37d82fd05f6394c3c7877b163e2cd459f82e107362bb237fc5ed1c6201fc34d803d05720af460386ff0e2f05dc67a46ff807a34540a745ed8db60ae694b86d505720cf419f82b3252e139c8a587070e121a6404884c31d36169c1a085a124ce06e2165d2a701310ae66ee82b91a4a4a5c19f87090cae1b5432c92510596252c94092f91c8a33d46df8e010c3e4aea165ccb9067a1c1c94b921724a20b2c67a80990fe646ec95b92cb121e52ba165c33d0daa0d0419f83330dfe196432f86c924ee24545738dbf2d1a380215cd297091e349459085ed19720ae408885ed252e1b240228957059a0b2c7298ae707fa21d46f98e010e2e33d404c960d0fe6119c8dd8e1d014e4c2c2708e3e8e2f131caba42b98bda349494b833d24a20cfc15c92b71972255c36482cd07ea1b5419e8707242e0cfc19983410dfe394c0d987170c0636524abc045067a1c1c90b8861237652bc053890f830a1384ac28e3e8e2f309438b807117122e143d98b868e2f2ec45d487b3175517b62f692970daa557495645ed80da4944018928124c21ad496481fd067e0cf415c87070df60ccc17e82fb0cd2106c3c785ed0e2e2ea460c8c1f185230ac1aa871d1769))) (q (ReplayFast.packedGroup 6 0x12d42568f230e023daa0d5d1430c3e3cec13189510c36185467d84310356261c2b9866312e625fc0abc51102ad06ae67d8cff0e9606ac49485cb136d068639787350e56262c4b789870d3e06aca3041318bde0b2c0769143176212942178029002a00742568431287247e406388cd053a0b4409886c905aa0b6404f81a1043e19ac4b541a1972e04544288f3a82630b4400e84ad23f20a740769143016206842f782cb029604c41bd85f11c9e21446e445f1803a12b48fc82ad086a10c432b88db25de096c9da437b803a12b48fc82ad086a10c432b8029002a098ca1f82210cfe0dbc977413185a217bc076814b2286129421a842f08620dec32488e7026234047128be11c9d04c600e84ad0162098c8fc82ad0342236c9778417256a0864077c13101dd0dee00e84ad23f20ab405881a111b61bcc399872725de096c20b813106f50b460769143003a12b405881a10bde0b2c0a5801527b60b4430993731ee10b4636b801d095a47e415684350862195c25b84a50d820b44a1f867f0eaa4bba2f7cbb101da450c0bb8f65022a46440a585f10f0210c425a84a50bfe17bc67345f1976238e425a84a5086a21aca6585ff200517be973814081db03b40bb8f7085972ec42178431177617ba076cbb1085e10c431280ed059617be0a0916108d23b62165c62501da2ec44b582cb0bde25ec2f889830cea197c33c898712fe2544ae0892711fa5634aa045f1896e10d401184ad0d921b3c03f85f11cae4d622f8c6cf057a10bc2189171230a00d45ad8ffa8bdf10bc309937322e50b2e25b8435085e008c25684311db23b8c6608cbf259a2304a5386c90d9e3bcc49c935881db18945d881c1085e00a400a801d004e10c48b3917b1dd205049a9896b22262f044a485f101a60b2c4a888ed01da09244c389750ea215b44988973103e56fa165c23d059503b60698949086610c44a8824911da261c3a88931103e23bcadf81230bde25cc07685bd0ac923b64a882bd005200543aa866f0cea260c8d38c8b058a4de44b345f192d62f044a48431176245ec2179167038200a400a801d004e413c08e85ff259a25d43f485f123be23b411e892b0ea2261c3378221191610225e0c431176245ec0258c848c4b18945ddc015003a4c9a5d8c4a5095a180c4c44b99885e45ca58dc005000646dc8dd8b1a972f3dbc8b8919123623bca540c339150114e602f8538972b1b2c89f46f9899214f4a72456b8df215aa5c8caa7144a0e7c51b43b7804e0edc0ad4b8f8bfe16ea5bac0e90b752c6e0c395a289f3136427c4ae7801a00442ac8523095e116a56dc9532725294689682a11fb926de7848f5f1cd24d6c23a45898e82162216ec0eb04be4eb2117c2dd011508b6117822d0f9d24ce3b192ae87bf036c1ef488b86e20b8c91d43bd877a0da416d937890170fd436482c50d411ff650b87b9142914c638a874e870303c41ea8872824b144409283810a610b5e1f182d708411f7639091b48dc31f74437462b81ea0c9a313c3c71e151846109954a8abf0784445441986e20b7420c455b902e479a259c73f0662237c2aa44a780e20f721efc35724ad0f7639082030a3d0f0e528966a87630a0c8d7437787a608a41ad813a86d7164c2c5875328250b2608881d28527189c370862a824f08f412e8661024e0a4c8d74127ac3e55743648013024e0ddc1b5912d170a3f7c1648fa486d7587c1d8836b227d0ec65c28faf05923ff21bbc6c921e2004cb0f92132c3e0ddc164911e86ef42949be8f9e8593100c8d5412780263ce43648f6d1e8a049c14e82a12aa23c1a093c68f18064c4c7aa8f2508060b22009c4910c0614346de86d50c061244286813f01161ff40f482e3175e0ddc15c8bb125b652640428031052a143c2538be30cc2049c00984b30abe4af2093c491027e180c28687fd03d2022c1bb89b6802704fc04581e90572004c5d781c100da0ec41dd83c30966489c3b9866d0cee4af43088c0b01da156c386870f07ba2c6c1ef812717962f545ef8b7b04620d941ec43df87be0f6c5e9412795b60bcc1ab8127102e2084439893304621d3c5e843dd971a2e445ca8b99172e2dd45c783dd2b860bd4118835710151ff630184910a1a04fc04584b30216180c248850d027e022c33b85930a3a546c3fe4add95ce2b725d8c603094e14341a281e907ce12cc5d8851d176b19dc2c94bb18aca546c2ee4baf8e8e2f62253c4af094e141a033d52500cd04be145812e975b17ac5d5c4db2c292ea62f286d109fd11ee367847a87d702641f5949e974f3f0c5cdc1a12c2d0e26292838897131b542864b87814204a25c2c2a123ed2cfe3a3874508b12cd636a84e308f251622a4d2ed2a69117626485a30b4a4bb4221854908b92c862ff85a11ee9117625784b92586194c308801b08b92c7e63f8c810f7231820dec339066a06f2573cae717ea1e845f94ae78f5a1e9c6084add982a2fdc3dc8c1295af0c1c12291ea949312dc252828f139b1e243614965802a58924aec5811485252ea628a4a8f131e0c3c4886a928b11aca0b49418f1a24e435e489782d6019a43fc5252bc520d602f848101111f46234935c8e2f011426d846b2ba91c2e1df841c8e132a24a64470188ca226c44f949d1186178c19745a989ca16a425f46fb89064d7a30ec8db0371182e8f194a48b9f13b4a9b420d841a) (q (ReplayFast.packedGroup 6 0x4d5a191c3230f621f0c568437b86f61ec43de8ad486f72b2c3d38ac68647297c3d48a5685ab01c44d442d185a2296c3da8a5685a31f0c3de8acc854b1f0c551425f930e1ed44c541a18dae0a2203cc07912a9053626f8ad8828326540c380ed9dde200206cc38302a101e603c8f7101b205b407640d9829a05040d080d90ae62e6404c87f5118203b425b84a5212a135c440832308ca3a8436489410fa505360a081a101b22e6400a814d288e25ac292825f09263a8212fc141034215cc5cc80990fee251c0768015004e0964a8390090222097a0a6cd6b1ad2118c23394911d4105060a08541173202643fb889f0282149421d84630342324c2b9881101da12940148015003a12b401383bf0b66259c4ba850703924e5c827414183422e6404c87f5118203b425a84a5079616ec2f1832f0bfa05042b980990fe646dc07684a5086a009c71c8e37209e4f7c374918c828305fc07640d98862461c5cc8015003a0a94094846308ce03640a0963f1cfd05062b980990fe646ec07684a500a23dfc9c89401030a05346c2909a81b32e6407682a5050a04a42318c3904fa02643fb889f0ff621043f98425003a10c48c8911302823fc40f7861f280609bc90780510f96082406c904e854b450c9a28ffc851312b4afe414d896a0eda081c6cf25a503b607684ad094a040c364921a8207040c8a189830db603b2081c983057a03b403c86d5052d03b6218918723260534076810322862e6403c8c391ee106e6397822081db01e4076842f08623cbc86b90cd0be22d6c7d7414d8ae6464c0a680ed22ae0e1c21780c703d645cc04d87f7113e10c40a0843d00b606e20f5c01d095a0b548fc41b98c2603b401e81eb110233040dc41eb896e10d401184ad086238949ac9184837312dc21a8023095a4d64779414d80f23dc2081d15701da0af41bd40d7a63e0a4203cc079054a035c8c884310206129400a801d013e053447382832226455c0d8846323b205020a6c4a5002a027c03c82a501ae4644218917b01da437c0819143006a56547f8896707f64544144879d2225035e152807901da437c00a93db2c4a035c2f7914281f31b0416886c280f303b40a6807912ce035e2528015013e4f6caca4079829a03e408180ed084a10c40dc8287051a0a3c8a1915707f6435c7578663215a012c2338245060e07bc102883b10821f2c3f788a300f2035c21d41b9894a005404f414d829a06e407684a5002a027caca8966837306e40f5963722ad07ae08180ed2a56450c1fd80f91d5e03b421890d708ce123c4b541b981f2040c0768431029a06048ab914307f6435c8738eaf215a198c233861f15ad049e39a832081f303e48ab83b1235e0a2400a9625085e0074256849303d6049c04340f981f212b495440f9803a03e424991c481f303b48d781b92b2a450c1dc80f90cc739dc80d43b9820646bc0dc914301da56541dc83070732005400e84ad092607ac04280871bc219b450e8a2707f6187c87343b981da46bc0dc9595228603e485641b9802a0074b1f4103854a10bc00a801d22ce040c0dc963f228506e6152842f22ce040c8d780ed219a129400a801d095a0af4aca896707f612448ab80870a1258941448126820703b421790cd020605a48ab81b9070f0dec8a141b9885e0a948b3814d895a129490c4103854a10bc8b3814d1fbe3b6407690cd02fa40fc00e84ad11b602c425281191292040c72581b8829b10c421791611db203b4866817d207e04640b59085132a061c05e8801100a203c41286df0302125c0a681cb0736455a152c015054a450c9ed82a522861294473818122ae10bc218918722e6447c8cd846503610b2e4f4839b13c50a9627880ed085e0af41c390cd0be20ee4076842f070e433421890d709ae0a9436482bd094a00542568323117e46ecb129157083e24747d882cb1d5e214c93589670d7205644c5839d12c10b2e0768431070e435c26b842f219a0a9436483231186251c2f8804b23c201dc856823d05950e1e15282bd09e20e1c36e4625894a00541df809e870f03b415e8965070d15ce07690e88773439c01a8d091f5d0a964c1842f08621b3c15285f10ae60ee48b845f181da10bc21890d708ca43322b9c0ed057a00f472b85728bdf03e48ab42a5885e45cc72b86cf057a03b401e8431054a435c8c2857394920e1e8ab837b883e03e2152c6cf054a466c88f84b7094a18ec67142a59cae1b3c076803d096e129421a8433004612b48cd9359054a0de43c086c285a318dc95542a583fa395c15e80ed007a12dc21a8023095a29249ac9157083e184c21e889f118612942568023096a1d9c19785e30b7605f439883210493259c4c583a112bd066612082490e2e10ec21e805109b61b3ca3187d90ac6518445f88c30e7a085415291bb114e251c1c3890703324b7a165c029002a18ec7ca41aba486211412541a18862461a098d2cd1b3503b621791730bde0b2c0769143002a04c409481a127b63c240d582d1087506ae07691430296068436b85ef059604c4094801527b614940d542d9896e129414289cc8357340425b84b5094a10d401184ad26b218dc9558b8e834305dc07691430bde0b2c098812902963dbc9738431228604a47af8f0900a23404014801512d60b4421d9609087a06ac79d86130eae098c110886b03422542168c4311ebe) (ReplayFast.packedGroup 6 0x291a17ec13b059627143138a1d0d76293439082c30d3610d421784310e86468c1f88763149e517c3028623116e24a4a3a8a570e4a21ac168ce7911dd0b2e161813b0d3601e4165867305fa1c0433686790cc203dc07c82d114ae233c5268a5b063625b438c86050f6e26bc2de8623149623cc2e8920d148e113c07d855485a301e409d82cb05fa0b44339874b0a121d9e56887a715991d2e06282c30ece0b2a379c42f086244941fe914485970b0c09d869b00f210d421889c513ba086c3a587bd0f7e468c4ec89d113aa19d433494c512da271c4e989ad0b7a174438c8605139e188c22780fb11e648342aa42c38276031403c842f003a12b416589c5137e0b0c4ee874b0f7e2744a62892a858701e4062813b0596271449f8741137e10bc39288ed13b21ec416189df1b9a1bca476c2cb11d924fe4df89c5085e0074256821b13b61f143d689d113be470c49543878e820e1a467ca570646297c9508a528a131ee43d68ad50d722b2a165c13b00f20b2c2848a09119e0bf412448cf80f2233c50c87430f120cf490e48cf8f621eb4509867714291426165813b00f210bc467893f0a121d047008788927f0314217801d095a1d0c49f8789016e37341508d0e8a1310bc191894b0a12294a4a5c32312961eb456186b913fd252e56586b9140d24fe1f9921c919f04ec0628079085e007425682fd14a202dc18d88cf159a1f143d68aa7298a2b52467c07911b61ee43d394c515a10c6e03c8a5b14ae1e843db894b14bd0b2e09d80c500f210bc16582fd04921ff452842fd896e129433b86710d790b2e17e8079018a04ec16584a5002a027c0628079096e129421a842f004612b435c831b1436259a18dc42f2242259c03c842f080642ec4c180790f8e1b441618fb5141d0b2e217801d095a0a444db867313d227fc18d87c50f5a1f0c4fa8a07127e470c4f280b7059644847e78b851e8d0bf609d82fd12c1198e1fe912c85fb18ec03c84b7094a198c17e84b7094a10d401184ad119e0d1c9ab49618276031403c89650c7612dc25289bd0d823c2c4b04a1b87fa373450bcdcf26ad278e4e69121080642ea4e6c3fd07fe42ba4b0c42f12ce260c4ac896112be0b0c1cd9120937b1ae44aa49658c7612dc25286638d7a19dc33143b18f72261a09dc0c500f212dc25a84a5085e10cc218895106e20ec4339813b0836107c1a3833d07ce0f843b983790d7a1b5433c86770be225941348213221e262c4b0839f12bd259600e82911d060784a4c413b818a10bc896896512a20ec433983af051e0dc40628079096e12d4252842f08660074256813b08420b5c19e83e707ca1dcc05b83790d7a1b244de413b881e19cc14784b7094a10bc93287fd14a226f436486bd0ce204ea4decf53170a3f724b2c42f1c0919ce25b84a50d8619b48d943b192a20dc40628079085e259420d83c10762142615c8e050f110ec64db869b096e129421784ad0d8219cc1d887890a1223ba1d8c743076126de25b84a50cee19c43604965818a10bc00e84ad07c60f9405b894194a2256249cca5113c124ae05b8a5091df01fc6fc48ed8d7226f246dc7b90f7e2a8a3fec01d095a47e23b3c3f124c91d4619b92008e9727743d389de8de71d8c435459586a6165234fc0db203d198e4c589870f72259a2f8ca6d14de1e8453842498ffa282210dc13113b9073e2c38082834319c410d413b942628543da8a1681f303e455e4131938a1ee44ed40f995761ee452740f7948629b43dc8a6e818b12dc36b959d085e381421782bd03420edc36b84b7094a10d401184ad018a03dc7a7828701f103de06281a100f203dc143842f1ea503de21782bd076e12dc25286d70d861b0421784311ea6457ca478ed7049211a433789ea818b068403c8131085e12dc25282bd076e10d401184ad26ae10bc8a88431228a135c25b84a5264643cc36b82bd0d7a184c07b910f018a198c34f40f783de10bc21891451bce378c15e842500da031c7e78051013246b43fd87f3108246ec3e58209238e500407b8355054e0aa409d4131885e0af40d083b70dae12dc2529323039e0e1c36186bd085e0af487d8da91b4a10c487c80790be23edc09887511d6104c623481308be310bc21890f9018e1bcc758870108d24eb43378a1f14de0e845214387896e12941c341cf885e068425684a5057a0edc21a84b700464d5c0e74249896e129421986c107621d8c1bc41cf839e10bc15e81a1076e1b5c25b84a5264601e421986c30d7a18dc1bc874b064217c42a782488e6312d4252857f0e611d461378015003a3b4a3a5c0790be212d42528015004e150416e87318b0a16ea2a7c4b7096a0dd42a7841c8e030b445638ac30f72294a379c01d095a0b4c8fc45f184be260a2f7c6f315462a9c3da8a9e839f068436b84b7094a4c8c03c85ef0d7a18dc2f892e70c2610bc0e781ef028605cc74241cf8c261c04217817302c2073c83f903907060c1c1908a1a839f10bc2188469039e40da380c173064217fc34f866f17221bce3798ac70f822b32379c7bb0f6e2b0a34fca6514de1eec53546638bc627b22f8c5f1111a49022f8c0790dae24fc1bd837d085e0e8c1838173207917be21781a1095a129415e83b7086a12dc01193568ae70c8c56587ad15850ee651287b3145d0ede0a5863e8763281c4fd87a913fd0e1e21a8023095a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60443690a3203e419479888e31096100c05e809d0c5209343f9860929a1142e1448719099a01e43df87bd0a1628a454f856f0b662a3c53f85110a5623543ef946f0b0a269a285c2890e32133403c87bf004610bc8b787770cee270c4e882f30b6615bc4e589cf0e7e144429588cb11aa1f843ef86170b290a26266802300f2142c21a842f0b6a0a245bc857395321f145594289886a10cc3a0834b15321f1c3d98ab105122ada285c97b00460d2c4c3850980f213343dc898a899b027c4b344bb878a27a2216c6050c510f1e01480150cd219dc64543af889e15bc5454387803a12b4a6280b085bb26a42178015004e2a0c16e869e869710d4217834a824301e421a842f002a10cc00e8121043219c43938a2d13ba19a4337837b158e25f43e382c5147e2a9c1cd858505620224764827d1d7904860fe8029002a2ad40908a2d04421c841c38aa70af22a0c2c289a9061a21bc469856f099a2a521c3c07903931f1c33b8ac6824307f403c83c504261024ab089dd01a603a44d4835b15061c7c1c38aa70f8e072456386750cba0ac455e8121244a51f21c3c9a90b0215bc158812515290d2e3938648864b10d421786490ce25942144c2b904a224ca119c5690b75027e119809f130506e601480150e5a06e2119c02300f210bc0ef809f0511077e8b786cb22c9027e0ef83232b2a077c11991db06e20cec1298023013e0c8c20f82b900f210bc01480152b0e27fc1928a030f6e1e844fa8a0726721b742818ea50d050c9621a843304a108ce00e84ad23f2077c19195950465027e04f832385c2255204fc1df013e00741ba91db095a47e433b8669004610bc0148015083e294490589e0813f129400a8625013e0a5e170841e83bf077c4aa4233885e24e20efc02305c20efc09dc177052d0316078842c8047008c062813a8047008c1c38325046603140ef87fd07c64a648ed41df80f20c8c0ef834b075e2aac3d08aa6875f1eac3db8ad486972b3456887a51545077e00e84ad03bd0c8e00e94392cd904ee217834a80470c9415c8233027608f425a84a5085e008c25686b90d660c8cadc85b91b56390a1c3c325057208cc062842f0e820dd41c386b90f124de43fe8938870f0c943a082b9070e1d4c4354387864a08cc33484b7094a1b141ba80c5096a10bc00e8387075e1dcc91d966d28720d2e15a8940864b08cc062869b096e129421784ad064a1af41a583750cde0f1c19e88ef2bba10821e3c4b7094a0c9435e8637069608cc3a086c3018a21ac1df838786ea12dc25a898d0976106a1a5c325096e12943618233018a0efc03c8a7d0bdd0c964aa8233027608f40628079086a10bc21886bb07821d441928375131a4de43fe865714a21a045098a190b021ebc5074325818a08cc1e08751027608f435d84350862195c33f4323805200549924253886a10c48d042338466259a126c253064a093217eca5b00f21c04529865b0f76293c525844f0ade291a161ca43058619bc38042d585861c043378a6a858719ac33480f6846710bc062823322590ac616a8a6e846708cc03c82b105850b461658ad50f662a9a165c7bf0f4e2aaa161c98b0f4e263a158c07904660ac43df898a856300a400a801d004e25d409d82bf018a531400e84ad01620ad44ac427391b62b343e28aa6846704ec0628079085e08cc13982fb0e5e0ac4161886b0ec60fd44a542c39b9e0ff46f442b185f60fd411e842f078e1e241a3834b1b9e0acc9514273827608f40628079085e0b0c13982b105960b443c48dcd080635fa168cdcf0806360a165c23d05a10ac621782fd0f12373c65282451b5509ce09d823d0586031403c842f04e60ac41659121080642ec168c015003a4882158c0c500f212dc2528435085e008c25683fd142d08ce3a084b7094a10d401184ad04660bec9ab42338e4a1d0409d823d018a1a6c03c842f002a009c11982c3056216042c38495091e03ac477878910d60b2c3b183fd0772409c18390ea856304ec11e82c3046601e40628741064610bc00a801d004e0ac42c280eb01120b44165878905fb373465182451b4d0b4621784ad139a0ff4aee91271d7a409c8758469060e287a165d1211d92091487942c38052005431d822085631a6c21784ad056108ce34d842f095a0b4209dc0c50d3601e421784ad05860b2c17e813b04660b462bc857d0563516c477838684670ac43a083230466272c33b867b0cca29fc5308a7b0f8e113c53a856f14e50ac6392874100520bec3c4886b275a1d8c31d82b10a16277c35c87b113b10ac663489b684671d043aa842f05a226dc1199147085e198a139cdcd07fa3792119c2330d3610bc3c4828b067a23bc139964705610c8e21784311bea1e2437942d18e8210bc00a802713860c8c4e88585132203ac06d82d107fa409a191c7b328d6277a168c42f206234dc3c4413b85960b0ca3582d105fa0b2c161813b0d3601e425a84a5086a008c25684310646142415c91a10ae6276c55d867914da390c21784310e8e37dc2278a908ae70d7c3d68ab7157e1c4c30294e90c45142625b84a50d82142456142d185fa0b2c09d80790d6615cc16582c30d3610bc219874307e21d8ca2f82d106f10bf609d82fd13d119ce1b2963c85fb04ec4e282cb00f210bc21886b914a60bf41918a5f0cf619943d78a43149e292c2b7915f089e) (ReplayFast.packedGroup 6 0x1bd43b68a990cee28dc4e8839d06b608ac33a8a65034215fc4d0807107ba2894074c36f01d20c741e3831e83d7085c0e480230af2088c10c858104a609342b783f12672531491387570eda16f42c2867704a207ac1ea8289139629ec4cf8a7304e628d2144c43913a62ab44d18a8b147209ce1ad822b01ea113c17a84b284a3271c5308a67133a298c5198a6906b608ac38d80f50e7e144417a83d129dd086611180790f7a008c09d8218844701e43de83f5086a10cc33887270cb61614334837b14fe27644d38ab90ade25f41ad873d04562a3c51d851101ea0bd41e8833111be154c22782d4842f072403c8023042e088c2bc94c506f61604334824d94e22adc21c8a84844701e43df843105a2049450785d5150e19dc03c812513a20d6c11482bf0cba19a433a8a9b153229940d0844f0afe193c4d08907109e56f210bc1c900f21efc10b8125141e26cc33b89d1057e01e409282d1086a10cc32e86751536299439e81a10afe1ca44d0897d01e201c451b82f506ed085e10b81c900f21ef421a843306f6284c4dc85790ade0f4c53f8a8f0e7e088c55886710e4e27642c2897d06b608a415f89a71476070c17a839d0702224a111c0790f7a008c21c82198b0229aa10bc1c90b0225ac2bc802312de10e4334897a83d726d421c89b083930ec403c41b987e60e520d0c02300f2049453a866908722a6209dcab1087229fa098c2d114be296c3d28a4a824b049456387c7154d04963de87bf153d048618d89ae821b1d9c3dc87ad15a9027e3a18763057221aa011c09f004601e421a842f0052005421984cd021a0484092813b0b6a142c3a1876303422a8c12682b904a221ac4ad81b90446098c09841a180f2027c266810d0242049409d85b50a161d8c3a185b703fa10d4219835f0f8a1f0c54f8a7505721c54128895b0ae647243a7413b83fa00a400a870104e616cc09d821b0442196407c822b130e1ee45418a2d0e2a54141fe887082771c04336866101f204ec47d88b70fbe24a40d08a2b0b2a2b320d0c7b928ea28b209dc13b0f722a0c55a86050e2a18a209dcab3159a1c6421641318276278a092c02300f204840e484cc82430434266802300f2129421a842f0052005400e84310e8204c410b8125057245bc363866904421cac20495610342206c98f817302fa24cc4f18121247207ac3bd9151221e3f3c76490bb06263d1a0d0c1250342160426680790052043410b80150d8e04c42da81210f4e29c4011842f22de1dec2d982b90e82129421a801d08621cacab0931f2472443a0d0c029021a085c00a81250d8e04c40fe84cd00f20b2c09085b70cd2088420495610cea197406981a10f66263a0d0ca7513a20d6c4d08a65153614b4038822b22062342092c131099a008c03c81250b6a24cc1dc87c70f622aaa092c217021a07f4266809f00f200a400a812503420884090865b0f7a1cc455c8a29134e276416a822b06a60e8438e80710a3d049603c84cd042e04c408684b5094a1cac20495611036034c5ba856f0b020a2410c81210f7a2ac44d38a7f13b22a3c535871906ba01c4092428994061ef44fd42178262085c6348954842f01e433b84cd084a19c410b810c82630a24266807905ba043409881a102421ef41cc81fd013e00a400a8c8b0cb61cc41e382d5134e28a44ec8ab900e20d7438e874c851304341e38671099a01e416e810d0262085e0d081210f7e1ef40fe8a29153e2ac439085950b6615bc4378a7f151e234c72f41a1805200540d0822282630f144aa410d8262085c9d6817f0219085e09884cd004601e40e4c9870f72262c03c85b507921cbc92e850a8263133404f802300f210bc14481c9042e1c04139916f05be2b3451587670ef627fc1c3813121e6080c2dc821a826310bc218817902da06041528131040643e485190651e624e447db42df842e1422152c2df0529085e0e484cd00f216d410b824d054a2a7a126c7c70f8a2b0a10bc079099a07242da850b0e860a240118435085e10cc15c82510a561f145158217040609344ff85b985be0a6c0bb89e2842f142c21790f307fe0e6c8518a3d02c2085a295c2b900f2142c3a1876310d61c3ca358a251546283c29589d104060afc82a452b804614aca358a0f085e007490e879f2c721b6c528452b93ea0b7c36e450b8a162aac3d68aa28a171f143d98ad0849b27443e289da839313340118079039216d412682dd1266109433b89d10f66277a212c02305ba24cc2da84cd00f210bc25683b92bfa077a1dccacb0f662a7a16ec741086a10bc21984ad02f20944487863e849b072439285b50512184c266802300f210bc12687071b4e1e3c1e585b8849b1c943a08435085e10cc128886b12661da41dc820321e60e6c51b87b31481072614484cd004601e4217824d145a0d4c39084250392277410190ff05ba197455e822b0c0a18a447d87df109e0c241fe824a85bb10bc21889dd040643e43098435003a0dec56386810f8e1b2c8d18aa7140643ec8d485b305ba18042fa8fb70222428c87e80512741072639084cd06a601e421a8433039216cc541867706f615bc54a85110a5623543ef87530e6225f44d48a3f073627220e4c07903922a9a212c4b5094a15f42c085ba849b142c03c8023085e45bc3bd8289099a257c38c842f084a10c410190f921e616540bc817f02da)) (q (ReplayFast.packedGroup 6 0x3a41f3872728e60c92092c741057a06d416c82e904fa0d2c08641218af2008c087c671021b25ec4b5843912dd03e6074802706ea01e409880f904660f9c385810e81f303e433a896a81f303a41ba846301f2043433482b90e8203a40138131004612dc25a824d145e1ca410c9214821b03a401383e7083a0eec4af40f988c603a41ba80270cd204c401180f90a4a10e4086824c81f3118c0748375004e19a4098802301f215fc126923b05c227ba07cc0e906ea009c098812101f226ac91d82e113250486231866905721d0401184350dea1ca4126836b240d03e60748375004e476c33482b90e8204c433b886b0cba153c1cc895101f22adc086d23b05c227da07cc35700e20f7407bc22904562842074c131021a008c03c84350866297c0748a1d01ee03e452587bb14a619a432e81a3149a293c4cc8357024210e4522872912fa19dc51889c5073e08ac2534121821a03dc07c84b5094a290c2be85ba81f303dc08680e9143a257408680f90ade291c2bc8a45004610e4526867105fa27142c28355133201c41c640f98af229140f5802281ef04340988a5f086610c409080f7148e15941a2922681ef043418d81b9021a295c03c813114be03a450e871d0e020d643db8a4b02422a84518839f024a03dc01189af0af6291421c8a4d0cb203e4227830b11ae1d3a0dcc079021a04c452f80e9143a1c7452b83590f6e292c0908aa114620e7c092858f0b6629120d0c19720c104962b68a470b0615dc4cc8a4501b61b844e44121821a01e452b87b7149603a450e871d0262297c2de85d10ba6291c4d780fb024a28c41cf81211332068407b81c911ca06e20e4c10d14ae0d6446c922d139206e62bb8a448343043452b8359024a28c40d088df126251d20d0c10d14ae03ec39c813114be07241ec4125821a04c41f68a5e824304340988a5f00f2295c3db8a4b0ba2291c2e989af01f616f40748a1d06b215ec4f88a4481d304340748a570e2201e43db8a4b021a295c03c813114be16cc522812101ee15b452381250dea06e44d780fb0b0626641b289f10b7a1e62092ca5701ee15b452387390e020bec3a18435086621ac4be875714620bd416186790cbe293410d80f90c0a0d8c2e591cc824304342d98a45021a04c452f8023086a10cc21c8a4d0e6625f45188121133212ec15d412180f21c04336821b0342043452b83630e720f6409040e9821a008c03c80e914a61eec52585790ade16142c08a45148e266452184390a2203d452686710cb60bf44e28a4f0aa608ac46e89030ca103a601186690cea03a452681251489068e3348a4d004615fc52284390b0e290a013c10d12ce07941138131096a10cc2568431004e0d1419e83e707ca0f8410b840f155629044dd85dd0e5615945178a97073e1372013c027044e0dd40bc841a821f27d43dd89fa804f05dc03c8131004e08cc01182bd036a1054208822706ea1d0490b92270dea068c12d86fd021e09441ba84b5094a00a400a801d05a60a6411d865b03b20882128c4b7094a00a400e86c30d7a0b4c32d823a834712d425681a32b8d08ce56587bb155507665ba831c821f089c09884b5095a281c0ec810f0ad21764b36410f896a12942dd402780460af40da8411044e0dd43a084b5094a00a400e802705b60b8c0f081d90cba08ec1a78233021d089e0868967130e01e43db81e50052005400e802712e904c6098898b00f21e844c3421986d20f841d6841c842f12dc25a834707c2485209dc4670ca104c63c880790262085c10c8579044e088c09d8a2d004615bc2c08585152a29bc4d4843906ae2ad4338865b13ba092455e422385f6088a09dc0790f46085c10c8579044e008c514856f0b0216145478a6b134e04ec1ab86710cb6276455c824980e2113c1c6422795061e8c53f421984321e8c3d28a9e84332b1c3d78aa6842f19d43348217156a1e4401184b5002a0074256843114de10e454182270cba19dc2bf8569154e2af44ee808905622a542eb85c3089e3b7210bc669057204c43c880790f4a085c54c82230b0a19a4513858114ce15e453c8015003a009c21889a301d6036c32e8677155a02244e98071075e3a1a10bc67500f21e943c8873b096a005400e84ad0862085c10c822714ea15fc2b489a10cee2a1c2eb865d13a2022407a8a9b00e20d84227822b2a82329c76e89070f2621f2113c2b902621e4411185850af2288c11382030491089e2bc856f14e619a411382498cee272a113c99f0052005400e8431047a01c411080891d66113c32e8a7a843329942bc8a60842f01e43d282b902620dd43c880230872299432e867714d2271c1118a1f042e15bc531421784060d5411580790f4a008c21c8a650e321d6428882190fbe213c10b8309049626741cc82bd217d088e3a084b7096a1cac435877307c251ca10cc6050e76241c37895c305e60bd45068a1f14660b6c1d69378842f008c21c87df10420f7c31589eb0732070414b41318f220434011807914b604c43d1857914a629140f5c6690b022934092c43914850436011807907ea04943c887a7026204341bd85810af219a45378a8308722ad20e4c079086a10c4113865701f208c422782490aaa16f44b64125824a262a0d0c22b045203e4129824881d31ca4074412580f210d421887bf0392085c0f582d1024a468c99c86691536) (q (ReplayFast.packedGroup 6 0xa0436b8263287e435426b8469007a3cb44f6825b1ac5090626881e711ce09040f390d52152428c12882bd09ae11a447a85632c62555c461822b128e541c1b093b084e71b2c866425f8d9643a2128c6cb215909060f382410d9242acb1b8037050e05f45838263015218ec10f840904a1090626981e70d360af486a824111ce428a12dc6d72646098c31d8c010d2e1a549b08ada8483135c234963129020aac2b195570c0a1c7c461822b128e33741b0950683cf435426b84690562079c85b8241052e3c82120c2b103ce4354120825f09e200d412d42418562079c86a824104bf4f3c8574241a16e13c413941e783ce1b3c1588c6483cf4354af790d52b1a0ac40f38241125a3c7a120d0d505624f3c0f3c25f03ce090212fc46909e2547c7958f25006a555c0cc8ef68483097c26b8469085209048648d811afa518c2b188c1117e22548f288a70d1e26948e892f72852520c3ad87190c0a145a120c4d708d213c401a85632aae090415281991f61097e12f90c92146518cb1b88c121762254a22425f8096135c23484f1006a58c4a4082ab2aae158c10a88c11186090412f88ff110e251c1529637245a01d40cc816b061a3e8c7c483fd07450ac615890b88577162c33a858c85630ac486a824504a6555a158d0b921aa0ac415d82c30da24bac85642c388d2547c9758f1e85771a6c12984d708d2158caab82412a3e0a9479242b1a1aa4d04129846909ae158caab82410d36432c152d631069a520214bcbfd25a50a260f7868f23fe4efa0f3c4d708d213c40f382450fd21f9c4a39557113a230c36784fb219200d421e843b16a63eb2139c0351f422ff46ba8d7308d2093447a425f88d213c485190a9006a06647cf425b89ae11a485c8faf23c2091438b87e7128e182c21d8b532d75094e36890e884a3072433f40f1808a136caac8d0d09fa518411f8247118222fc44a91e52376029407883db0fc607bc34794850d4a1a8c3ae87190c2e22ec21587cd0a364bda126c04509b622fc46191bb128e029c05294a5271a0aa415380f11381092648591d08477031c7564217842e0a4211bc2f705f21f2a113d129006a3f220fac227225e11ac75f41e788d2368a0ecc0c72249073e1eb887282771d1c2c4412589ae0cbca158454821f135c47b84fa821b136c7ea402786760d1c20d4015802a16d401340798e821aba00ac01500f1027e1c19070802b005404f8967021a25da04fc0270e4a25dc00a8967004e1f1c3d98983013e263a086c7c5130d008e01a8f4e802b009c00a85b712dd00560138981004601e4087823d0a4a10c44c7823712ee04944c187a9130e161400a85810ade2524086896b12e601c432d8e9112fd0496292823712ee008c0878027086a10bc092898706c6073c39686b30c9219ac32c81fd12d625fc0ec822b124e24bc47e884b0276093a0e7c525046e25dc011897b021a073c4ac81e72b86197c4bf41e78a4a04944c3802711fa249c0fa895512920b841e090be839f14940928987021e1c5411e802705b60f8c1de81e712be073c4a4830d248a35da092c125004508de01180790f561ebc4c389830cd219d4086410f8a4a009c4a88981131e08dc4c1807900461ea44c3867b021d08de33680230cf20432113c467044d08ce01a8fcc83cf079c8eb422788ca3b020e7c95112be080c4bd41af806a4124895401d806a458a00ac015003a073c04341318b4604c2080c1af0201088e3688b94844310cc2d4421b89a657ca10cc0c71d9d03de1fa80f681d31ec407442178c624d8a0fac3650a6107ae32086e283b31c548ea41c9846e183a0dcc5f303e9068e0da83b681ab20fc06a41318e0a155a090c5ad1675040601f864681f31a1495940f798ce31c2074c6c918d500a625c9632804f262c013807901f200a44ff87b713e9009e074807901f200a42f7802705c25652014c0f701d2009c191959501d203dc191802901ee140c33591b30db903de08080f700f1040607c807904be2b0a014c02901f2261a014c079005203de3da8982805303e407480270262008c15c802906e20b8c445866105ae10845688abf14320f941f082170e721c4411889bb148219b41268735145e0d641ec81c8805303e407480270242068c4a8896b0cb20f9c3a182b9004600a400e81b906e615c48ed923b04760af41a78101130e1c442bd80f703b248348ee41d9a4aa119c4b9894d061625ba0dcc659130e1c440dc822903b2107c1df895483b30af4a3d894883731c440dc82bd05b6265c508822b28f506e620f81b9077e27820dcd23b066e0f9c15941a38262263a090c2b901f203a40138131004601e40908ad1049a2adc2f889df0e22068c8ed8a19045206e451787350af6085c4d58421057a51ea0dcc203037207262bd89aa837319cc038919e83472adc56889df06e60da44d58a2f0ce601c4101892f0d06212c129914f143104860d180e9004e03e420f839902420da44c3895112f610044af41a3864603a2090c323247503e601180f90af20484092c6690b020432090c0f90af203a41ba8741004e04c401181210a9e107419e83e710d61c9c2c0824c824303e42c080f90af203a409880230242088c5ae824d150a28bc338865b0ade16144ef8abf152e26ac1aa82488243009c07480f906ea48ec3a08023057a06d416c81210af20494169810d01f2) (ReplayFast.packedGroup 6 0x3bd4746832f11721b5c46086130302221c35f8ecf0eea1d22120c1dd00160bec1ca803d04810e7e8e7924a84830e041c693cf04823b5a1cac1dd00161a4400581dd05f6060420f832f11822094232839f072a3bd48ab849507f62d021cfd13d224605ac8a09074872b1b442018465065e230444e843d0c32188421d88c91072231c839888702fa0e7c293839519763b3c65b80c0873f3a341cac49516810bee234804b070e0e3434882fb279e45ca1c6d34122590bee17d8bfe870f1a441b9c04b08d2135c67e8125065e046446088bf11860c2444e88a7128e22e4a9c930329050776005803d03ba0dcca4784d106f60da42768e7c86e713441bd85f3030200f420f837306d213b415a93cf14a23f7c4f185eb184d0e0673e8e631fb90dee3c38dec86e7119401e837311820cbc2f58ef51ffa395cb4e4373830205f42688887113a10ec29291b90eea1e1c1b484ed1f9a3e147ea83070756100c7fe43698be61684268808f1f220b6c1b2c13126e1077600583650be606040be828703ba17ac58b41dda2ae416c183811903b90d960258469030205f4005836506d2134498a853d23721aec8fe4369a25a0da41b7c5eb22e50da65ff8947118653cc1af4365809611a40c0817d0b7a0c2419785eb06bf450c8ab824517fe416c3f481ef060e3faa087c00b279e043c1af948f2202445c2f3830b1d710d7e005810f279e05ac880835f065e232441c818121e20d7c88b906b071e43da1afc5eb0bce4462185c04b08d2135c197812519fa230445f8119113a229ca9c843d11f2114a087d3cf09a200f41af8287291e1b5c880911f0bd63ae423484d7065e043c18587410cde300409886c086bf17cc0c085a109a205ac20f808f06be418c7d9914321ee13b42f583ff07060b6c3b78c4486bf447c20185eb16890d763678f4486b3340c8e3435786d20c621a9c6cb1fbd0d3688087d31f810d2e3688ffa868f3f6c063912a867b3fe43e9916e86773efc3e990fe866f135c23294a8866300141d94325846e0a22191c73d0e7e114218fcd4705110c763498876863711940258cfd291a01dc4eb843c862729540e2922e861b0044a0d430b9186251c0259365118222fc44e88a7087a362c22a43098096119426b88c1117e230c44e88a7128e54e421e94832c4e4e2c3108d9685fb0fec58142fba86253ca17cc6d122e509069a38e05005a134c24a80592d6e492c4299625010a40f412e8611228e4f1c1fd8307234a2cb2084c5eb228503061fd83072a7e4a4c8a483a303aa0eac121822907b61d749f5400ba1aa090473182410016030404c87fb0bbe042434795350c261a7435142f78bbe20a42dd4109abc23aaa00ac0150211041e00a810680fb005403e42f5802a18b2171c0152cc50b8600a8d5085bf005490442dd802a1d92107c015041d0b6e00a84be80570054015400b8182002c72d8e6304810b663fd85df0d9e5112169c4090cfd094e26b8d3d288e27b49b986c90a4a178c4344251851654b2066c0cd2a910906865824104a2094a161c29d21a10ac61348aae84a71194a8f82532171097eaa588b084a31194056825e8483002c79640df88ca02b2005c0df01820ac400582411cc63a9a120c03902d641849ed84d111ce05f473184d7085239b47408ea31d5601440a4400b8562060426888e702fa037c060800b1d4e430c7d390bd20264294016816b291e109c26d906121a606c40a4846300864762005c18109a2239c0be842909ae3ab40b5948f20c2002c12080510586119416c81b11ada35c412882d285b3403c0a490f6858740440a490a284833e947cf84650481002e21490c91f5a455480b90a908ca01440f78307017a002c8f687cd1026200445488c101c2336419742b185860ac486a42d795124d3216ac2a102a90ac615890b885a71194347805109ae10a41559461118222fc153889525ee229c35186a5292e534c30a861b13361de428b423b8bca2ecc92784fe82ab0e0c2cc819726f6200441291e504760552168c321275a378429f859285630b4448e91bb117e0ac486542d181be3eba11dc00504e9037e060823b01bd0b2e3b8839681bf0b0c27880df0d3600d486540df81be0b0e731825f81823ab206fd0d5030205ac830817d2172037c865901921820c1c12f82b184a60aaa12fc38303de230445f883d110e4b04aa9820481bf42ac90190e48183037c06090d509ae11a4796825f25a50a5e365877b2b4223d2120cfa303623e9206fc0c104824354025842902fa060480c90c103de05ac830838301bd030606090e484b7229c4a381e7a90601d42448d528183079c36b825b0482435402584d708d210a4796809912c61fcc11e88a7291a520c32582970182432a14bc0990fee251c03a80f5113e27b43f98963288e10f487486210402179467593ae84b7096c8724273918222fc461889d128e10f421d8077040233aa12dc1e70dae079c143817d048207f480c8181218205ac1839061161a0e0caa5888f161d0906120892d215506ae2b1823108d2555c68683610355090614b825b219209cc14b82411e4a563486a42978482096c0f390d521ca2f846668ccb052e085626b8469085223d42b196312902555c46088bf1186181430d821525ee229c4a388ff120a144ca4195071176237c07a8a00852f1b2c797425ba156090431d81e7099e)))) (q (q (ReplayFast.packedGroup 6 0x55ec3f487e71fb61f3445394bd0a5207cc106442d83fa05f421644318762107c5df440b810a102c901909c8817102c04292031cc6104621b8bc6810b11340bb8084881705dc2089637006e113400582bd09e2102c901803522aa3b541fd83830772016413491690106551c9fa855f07222cda089c44d0225102e0bb840b0862104405e9203089e3f6a218c40b02ee104415e817d1f0a05f427892030861102e0bb844d0016025425280c12c6e26544008825017a4794207840b228d129622681770016265440091e5104a05f404a80c12c6e103c81a444f88163fe221ac6d1223d10ce36882a4885b10b481d4431806a40ea132c04b0d1e135c21494630d9e099446088bf1186158caf885990b3a166c44a88a7046e251c39e8605134a520c03a87191bdd10be3ea849f2a990996367826487b70b04a5242318d3605f427880351ffe34247b9419b91fa4834a2840fba802471ca4b94d307b608c407d819b120220b2216c4011f0510ae05e81ef07061f3c413926c85af02f416b4425900222a466c42d780a20b5a20cd4b30409102e0288429123a2004401889d0f9a22ac21d843d03de07cc205949688231134042440f830e0362200c717123a54e421e88030e3e251c4558b0129490f9e3688ef487c71b447ef423384663ef21efce6f006a3af21eec5ab05b506c675c81b11d9d0f067ea81b11f8106ae025846909ae13f4a309631290206ac45f8b5310110a962b19557048a0a921dec41f07622d021ddc3650d220c2a089d3cf02250c7e025811907822bea089c2252c6e002c278831f02fa480c0b583bd227e044c82483ba82273b1c089902e877b02841ee86cf0a2a29441de967b07ad0f768b7905702263bc218fc00b24060c7c0be8fcd1ff21b3c7c28bc91cf90d667388bc91ef10c7e1ac831e87b33b5481d90811a8245a218fc4f1006a0c7a1acc4f1006a0d64367817d207a2f2476b43d7a0622f24764435989e20d621e8c4691dad0d36276834c87930a2cb2043c79a660752153c0511b8a135ca3084fd290258c415388bf16a618548dd88a7024a1934ab28dc729a506660cc9558878b1b448b843c1a4fa4e5a1dece97179240021ddd02717923af21c6c91d1e890dce7a9830b1ccd0c6e278831b00690a9623484d72aae08ac1524359806a45ba19bc3591e6d0c6e15e831a8183021400580c1066e3d4c2648e632756399c789832d17910cde79c832d066d0306060837286130d947b640c181820214184800a870f3c740b38f1286133ce418485eb1ee103060608373810a3db40428365abc23d4a060c0851e0e021479c836501820dcc0638f4486e702141b9800a81831194005808506ca3ce41b980591ed2574c45c88c1118e23243108619104a221c44e9073107210ec06083871e2503062f38cf719e64f7c2938f1d1ee21b44060816d1e950e1e24a920f1ee208f4368966686e7399c7b485e706e50da6276834d0fa50d9601e8f0706bf02442768f6d069b17cc2d08f91099e0d321acd5e11e610d3616d8347899e0dec1b2433f868e3b520a8c82523ca0542119c1b122a5043e1508bb2815717cc69881852d4a45c2042c10f0156021402884d7085208cc9e7817d067e05ac0a49082810b002c01e817d067e0d341c093cf1c0a3b5c01680c702d6016424a912d010a420c0c085cf0222451c8b583fb0ec10d36119817d067e135c214846900964e2c08c87e90fce33f445385e30bce114c2a693cf1fba45aca8a923f21050cfe9e7903c863f4f3c8964297a7f244b2119d3cf220102ae087800b015611940288dc509ae10a41d282330c3e5824451889b113e21043eb91bb114e07bc3478359285a2654ab2949729a61f2c1049485121a21e415482a70e7a14641aa875d0b3d08ce11986cb223d08ce15588bf237605ac4ca906a82270144232938b02321fa43f394bd2a1222745a9843a81571a6c27881130c3e02acb04833711461b2c420823302fa0a5c77a80c71f0a06045778fd4852f582445287f11136229c45187d701561194025948d2716589c03b873d023e045c11f831e822710dc34d84f1069a3ae40c090f70d1e0a5c88f410f82260eec087800b22360c242f5919a86271194028831327161c5c3f38b532a71048620f8b408227043c090811300164f3c76b948f071a4f3c0508a51238e201c839969122e5044e0058113067e523c18485eb1de90cfe00581130612028415a85eb08ca450c77a818105fa0a8424a941c861311940288dc510120cbc092818b118222fc44e91bb114e10ec21e91c729a6186411ac23111ca48d43264113a79e4404089948f1d71044e23280511b8a119475c90f1222e447c24a85f30302044a090c10f001600f42348121046a05f49a0903d27ae25c211ac46900a23714184832f055617ac1898613070e1b2423484d102fa0dec0c08369067e0d7a090d3cf22020c2c2f5911e821f043c00583bb09e2446c0908ff90fa63bc2090cff9009610a40be818122aa0dcc82b81ef0bc6179c08c8235232a02f4090909c87774f3c8b743b98bce35621dbc2452a7d0ec617e914307fe448a1d7c4d1011e0eb62d084ed05b507763d38b70821f077408742fba88616ea120d1a5083107760ee800b04820a1ca4782fb075a47f476b43ad850e05f48fe903d22d60e560b58d4121050bee1c38465050e05f4a4786911dda) (q (ReplayFast.packedGroup 6 0x46ec8e3829d0efd102e231846905ee0d4e26482bd029617fca9a853d0c7a18bc09d92c30b76025c3fd85df0eea184c9738ef125c21aa217bc46905474b9c76b42538546578402982a304a60bdc1a982bd0296135c2ed817313da0f66205816107b1102e2f2916a87b340fc8b6830f21090d4e0638ed685ef57847ee42a384a60bdc02984d70546096ca8f84f103be45ca151c0c708160a8a17bc25300a64b9ca8f82f704b60d4c7ed425b809617fc26b80970fe6096c3fb425380a611a412983d9018e578476b43d9a5ce5784739425388d2014c12983d900a6031c234840b9dea1b2c77843d9a5ce0bde6888e7a84a711a402984d704a60a8e15e814b0bb6031c77a8eed052f1794b0a4253857a052c97385ff1ce639ec64b84c92a6a14f404c86130c7a18bc3fd92c305ed08c62ff896880a7014c14b805321e208c469f823100a60a8c232825307b2450c6ee80211f9a0d3489e43d988ca135c74c9142854708c423288f100a610dc2788d3f0419014e02982a3006e3ce21c0c5ff16a90a8e15180530da20a9601b8f70854708c42328caf00a60a941518359806e399a193c5ff16c50a8e118844d00a6030423284d72902149415142fd806e3c1a151c5ff027e12547e18bb516b1090e04c87f7128e1fcc4538465288e4dcc38f84d702062c048ef405380a6090c118405380a6135c11884650fa20f9c96940538462014c121c4351a79014e26b823108ca040c22680990ff61fcc9698d3f26e6210445386c90da2090c129878d00a6002c17e8121892a0482029c23109ae11944f685e3288e04fc0e086130a4a12542c5854d08a61144001805500a6192c4cd8681120a08f440f8205064e2b8a121c4f1006a3fea118c23104860a5e01b8f44848708c4121844d1cc63b1c234804b052e5784817913f258a0d6400542578b7e2052121d12d0463102c17c840b04620f643e880990fea230426b844d09fe1044121836f0015090e8b58ed701321fdc40887f323761fec839842926ee0e0402880a728020a8c0b9903d04860b3c2259172848737fc701824302c2420c05e825688970ff4216c179228d10462f29172881708c41ec80990ff6177c3e88e630816103eaf08ef0881732f465c84c909ae1b3c1f585e30a7a54d4309863d0c5e07c435443d9a20208c41ec95e122350f6618983379cc63ae2118c231006e3d4a118c231006e0c246768e631ccd08c601b8f31089a0304731833702c208c21ebd143073f1b2c43d43599bba1224264853d2a6a18bc31e86130bfe04ec96185bb0eea025c3fd85df17fa1aa218fc7bd03a90c4e26b8469020509963688bac84af07fc921855a846300dc72e8f1508d209920d2c6cb0bca2eaa05cc37d01720692042c29b163900de2688085006e095c23282312259095e01b846508c60254226823104ae05dc0608313006e113404a8177018258dc005823108ca05ac48e8801104a4794841840f228d0c4eb548fdc84af08c401b846507a108c65ab803782d600da0f9c5e52251044e5dc8806821346ec45380fa806f1344042803681571794139832e806f02ac83a84d1006e021611881f2806f021405581f3006e042434d84f102263f3401a8e632259044e0e081128283398c813410983e6070401b80ab09a2025422680c111ce07042268095018258dc0a09122806f07cc0e08095089a03040849311021207cc0e0844d012a030401b80ab09a205f4901902d1a361904208844b0a4a0c7a084c1f30382113404a80c109a2239c08442318382113404a88e70181042605584f1021208340f981c1089a025490180c0821302ac0f981c1089a02540609637224605f44ca8801104a061ca6a902702122022106c2571f9507ce2268177001502ae9e784d701561b3c27e88bf2376231c83988c1110e479444a8177010a07cc036820d01561b3c2268177001607cc5e482bd02fa08c20f9c0852c6e135c05586cf09fa22fc8dd88c720e6230444391e5112a1a6c0bb84f1062607cc1ac90770fa634247c74359810a13c41ac8d1721050d6605586cf09ae13f446088951a1226943bd8f9c83e70d640bb80ab09ae1b3c27e88c1112a479444388c720e622fc8dd8085062658dc44e8825007a113400584f127be26540f99153073e345c2768de92d310e7eb1b86cf09a23f3c21d85250d1907ce26b80ab0d9e13f445f91bb089a05dc00588c1112a479444388c720e60214189889d07f6313c949823d073e0af4528803703e610f21acc0ab057a05f41ac8231846240021acc1770156135c36784fd118222548f28887118e41cc45f91bb010a0c4cb1b844d001605f4278899506b23de468b903086b305dc05584d70d9e13f4460889523ca221c4639073117e46ec0428313089a002c1fd8359073f12541cf435981561b3c26b84fd089a05dc00588bf237626540be8f84862758dc367869b089a002c15e84f1041a3a5c74a803525260a84735420dac6e1b3c226800b057a05f44ca820d0d3613c41eb803506b1083601b86cf07f6313c11e91d103e70e0c30994851b6a0e8a055d3cf010a58dc0fe840b089a05dc005817d2406455405581f3200a42047cc8313061502ae20580852406012c0368177089a002c15e817d09ae13c401a903b07b2046457d87e70fda229c36f94830a9a02aa0f9c1fd009611340058429085a02f408c831f15f6) (ReplayFast.packedGroup 6 0x398c05540899cc602248b7808900fe44b402a912d00a600dc26b844d0186118c7ee809102c60d3400591730d220496368961481870be49694089806e34fc2788089006a08341a58d3d006d022603f80371a7e119401b84d7089a030c8a18fcd13da02242f2800b26ee44f2061c465006e014c26b844d13da34f43688ffd011203f4005408981220d343484055a68a00de029892d006e3d4c02a80371ea60224061805303fa3dc42f58372811300dc0448f6d00ab0cb4061805508ca0a9a044c089024358b4029408988ca00dc7a281211eda02241528e66824300dc7a2851500a9022606181c1007a014c226812f0241015609882fd042a00dc02a8f530d36030c02981fd006e13c423280351ed203042f381ab2ba5015601b8f53006e030c7b6821500a607f402a83bb0181015601b80c31eda014c0fe88830616399c06181c1007a014c31d846503fa11340188269092a0164044812f0762107c2188c4d0b0a15ec3418c511896192c1b187150e9e04944978055220504be24a863b04d24144267878d051612ac0c781f72cb64d8418a86970d2a04bc4a986570a4616ec2b78682842b00dc7838231006e3d4c34d803709e200d4060832d006e33cc67b82148463030c0e0803d00a607f401b835f1e1233147828efd0bd6133c31d834708ca0c2c0c793231cb204861d881208357230445f88c3113a229c4a3831a833355240c7c28b076906362cb831c815b17042df80ac8187014c0c782bd018600dc7b68cf719e6113400581fd125a4b9c7a98e67031a3c1c19681aa831b00dc9738e67031a22fc19688f4831f030c226800b006e3db41ae8f4500a6135c278892d1ea6119401a82ab1e0e22fc02888a708a615340c782310332399a0c7c5252901063667a85db02c23da478e868f031904c649680528187014c0fe80370d3601fc0618cf319f233dc783863b099e063c15e82810dae58b49918c011cce3dc423483051ea6093419785e502623da2182c53b2679063e029869b03fa00dc7a283091ea61194182803700a60c247a984650c76014426b8269071a200c8dd88ab117e1154155864b0d92063a184c69b086e0c22182c4011ccd030e226800b00a600dc0618e511e8a0a9634d803706ca10cc7b8425b80225362084c69707b9037e34a8cd681871134005805301fa0d62060ce67018e3c1a056c9f9280102ae778913f01be45ba029c037015a3ce40558053015a113406080c3060a096c152817302f216f40258469038200dc2148f4b1e260c1c139832f05561eec3e3810902c23c7405e8327111210f2193c42927c61092084c4692a72226c4508109102656aa182c0ad060a00dc1b24305860a030c0568469006e33cc67b8f6d065a03c2182c0ab00a6113405680c104b700dc15e814b0bb63c1a129c7991c1e169416d40ab84a6030c0258469089a02b4060803708523da40b98f1301563dc2129c2530d3602b401b830884a702b401b82531ea202b401b844d01823d9c0618469006e3dbc2f285ff09122d52129c0c3089a02b4060803704a63dc43658f690bca0c9a129c469006e135c36488f51ee23d4c7b488bf0bca229c67e9483022217fc29e854d0575030e05680c306b103ee15e814b0bb5030e22680ad060a0302056c053057a03ec5f080c3015a080604c846509ae1fcc3fb88a7128e227ca9891df2c4e10ec21e822b06c2181438f8cdc815b030c02980fb08ca02b475c40c381f6030c44080c30132014c07d846502522f8405687f511820cbcae985eb057a06d47798091069a3bb2061c0fb089a002c12980990186119426b804b08a610a43f987f7128e227c8ef9627087610f4123820101ea14443108ceb15a5094e04c80fb08ca014c09480ad057a06d43fa88c1065e176c0cdcd2f1dd903ee07d82532202096c135819b27f25784811433f809611a426b87f30fee1fd44538947118254c4a41807500ee13f4ae984fb01ea08ac2f594528337094c12d8053009611a407d82bd09ae02643f987f7067e229c4a385bd2a62520c03a807701ea047c115824b0336211219fc46909ae1fd4460839f2ba6446212dc0fb04a6096c88043379f7a031c75a425b84b657847318eb684b7135c73180970fea23041cf8eba84a703ec129844d00160cdc234825a860b4b9c029425381f64402117c2852911079e206915481f702643f991bb01f600f4226800b00a6079caf0825319de4e44182822f1dad0c461868310845f1b5c24a826f0d0a578426780990ff21b7c8b585f306f60d1cace91730bd6420c8a3816707fe0c8481e81d5060e044461d822f17b5094e0f395e101f61134005805309ae094c1e889ed0bd657848b94253abc2031c7ee41e781f6094c731809909ae0d4c4f685e3067e1fdc4a387f3114e012c0f343539cc611a419fc0990fea2304226800b09ae3bc417bc39f1de9094e07d844d0016094c8b984f103be2eb2151c39f22d9094e07d844d0016014c26b825306de27b2129c0990fea230415e84d708d20cfc1cf8ed9018e3f7a07dc3532bc20bdc0298253038203ec15142f786a6578417b805286a7094c029840b086a014c0e080fb06a5112e18380e286a712241a9443580a6094c20581c1086a3b5c07dc05109ae10a404c89ed0fe646ec45382372802525ca69873d0b8a3f943cb80fa886b014c137803709ae026496987f30d92))) (q (ReplayFast.packedGroup 6 0x496c01381e50d62085c05985ff018902ce3c387810e1a4b0c31d80b312a6156412d41e596160a847fe40dfa2860ad4160823d1ee23ff48b98ef508d656c2062c47d0cfa1d14a5840b38f0e1e043a0867b0cca037c961870d12a61564291801908bd027e0ee878d0152027c05980270d621e1c3c68781099e008406284ef0b620b6a062c5ff042e11f438689530ab2084a059c09f0c7607743c680a9056a1e7c0fe869b064e1024059825122a20ff42ff8b4b076a2d12059c1dd0f3e02a43c6912302c23224a6083b50861027e31d81dd0f1a1e0426780a90f3e4cd436086950696496c0138c01081602cc10e826708360f940b0802703fa070433d86650bfe254c0f281e1018a31d404f83f9085d027e21a837303ea00dc04f8b3886970c9c20485ff06be058463a8c8905f9094636882c116d22ca4313866516661f745b540c595ea2b945af80c51661084e0f0858a83cb156422c40a983ba02a4a1e817324b507763be81dd228609448ab863b099e1af434a8697097254b415a81e50582084c19181610edd077631d84cf0d7a383c34a869709721df412881dd03cb009c4a981e483bb07741a58430885f10bc8bc42c18d4210cc40582c0886b0ad45288c8d15d510ce5a582bf165107960f285ba886317fc1af442f9ec64d147f744258946336a205c5ff06bb102c1ae8b6d0f562dc2205cb6716ca1ea45b1440188d622e21f1c72126550f5e23e83d686f71a446b1436f80220dba1a5c7bb06950cfe3de833e861f13ac187421589ae08521b5c4cf06f5037e31a80de80f301e41b543df8e7e38b21eec2b91c850dde15f837687b311f459043d7aa4a225a1e8c47308b90f3e10a917509c23f8212dc25b0a45078e0f1808a877745ec7af8fe91dc6450c10a8cd085830b0459243b58f8e1ebc5a843a18bfe316a1c6c00b219d0e2670f93c086e744bc2f2913086df1484083c1070ac90d9602f847f243d0d4e63b835318f10d8e5b68b710f422dba1afcb4516c61ec45b3435d8f821ebc5b9434fa7324ffc1a7435980420b720eecb4b03ba2dba1a9c7a118f50c9e19383530f861ec45b9435396da1eb45b8434b8f8e1ebc637433f8f461eec630432f84b6056a195cb1f181231f43d38c5c83e707cc8a1432796962d343d48b5086472ba4929839d07422caa074cc67122a317c07487b518d90c767be8d411f250c6eae994b522810c5689890292c1e41ba189c0451b890c3e03282ff0ada1182185c84110221402184c1ef054246fa182c61315390bf65868b0f07362c42169c09912c64b4c3f982c112ad0b160c881a28557359c06d820a854f455c76d908e854b18740584293906220bc41291bb29350a2e02f89e684d714cca5642578bd61b44ac842438bd6179c8c0423794ba0824292929a84630a840c8959284570a4435f421589b2136c7f1420187060cac6d041ab83de0e0c21580bd085d068e2f4966480d701ac0d141238b32048a0d0c1910341063e26786bd071216ea0b1ca05228104c62f481d482470e0c6d040d5848a24648e080d51005044e29385291175035606a807281eb044c48c40ab8ff61fe483986df0113100c16693bb03a101de2318e0680ab45441d892872165014e2698852806f014c49680ab006e01540448313009611a402981fd09ae10a43f987f70fea229c4a388c1290654c403b807509f60d8411580f50496211447e920d0c9a1bac34582570aa1022601b805501120264025846900a607f426b84290fe61fdc3fa91bb114e08dc4a388c1238e0c8c03b84fd0582366a044c089006e0154025846900a607f426b844d01561fcc3fb87f5114e251c46094832a6201dc03a84fd09f61534115836101ea04c47ed8163057a0cfc125800b109a3e340b0881f22d24204187812282c713c41e2820c8263014c01b8055011202ac23484d70fea230427d87f3114e520c2a684fd2a62012c3fb894700ee01d4364813101ea0d84115823d0c9607f40b1818f057a092c426881f0246034c31d82d30151063e22681630016014c01b8055011202ac23484d70fea230427d87f3114e520c2a684fd2a62012c3fb894700ee01d4364813101ea0d84115823d0c960c8c214823703fa06ac0c780d30246205c40e88190c7621cc471884b14b21a0433f83cf0526092c296857d0eaa106c1628c5483570f8c7e2418f80aa11a426b87f3114e520c2a68f8d006e1fd446084fb01120f620b1c05508d2135c05587f5118213ec03f80892ba617ac7ef8091069a45aa098c44d02623f6c0bf903b04d6002c7c6955e82631e3412840ab813200da044c03701122f8402a831309ae11a405588c117fa13f2055d2cd006d022602a803700a607f4100803700a607f4121405580aa3b5c01b8d3f006e119402a84d70262022402d8ef0811313c405580888263119402a803700a6135c26781310502026469e89ed0fee1b2444f843d0c261b0434d807f197a3bd42f283471dd904c602a8ec7006e01541f38d3c8157040c1ef4089806a39ea02ac053091a015422680ab00aa00dc0448be109ae0482061c39f1fbd015602a848d00a5015601b80c31a7e44b402a80c2825f1fd446083d68187030c232846300a604bc0b18fdc825f022426b803701861194226800b0243026c3fa88c1073e45ca061c089006e135c0818e1a81574b9c00540898112048401b82bd00da) (q (ReplayFast.packedGroup 6 0x30423594e303da23247a5883907fe0c6c78e816729e23c4a070c12501c206040be948f09b217941078e7d1f0a3f54a71811907fe4922107d48f0bca06446a58ecf07fe0744417893d040305ac74f40e18bca049401e8cf91e0e00dc0c88f5d1a96399c137962d1e7206741c58f4b1e260ffc18381d1106220bc36f880f107a46ec46293952ba6000c00080e108720eca092c427099e3cb4a478ead02fa40644738181215643040b5812520c107d60b581a083d33d4c865912d291e3b5c0be83952079079620f83b118b502360468091012a13642f28027007a07940f48ddf217200dc89a806509d607d489183b1012e1fe43fa86df1182068c0ea94e3031204447639075019e4c7c17a8291180107d685c816d20ea16640c48a2102fe40ba0f4c4d90bca00f406381e9006e07b404c8c730ff23b3c77086df00ca13acafa81a283db00dc06380910f1a0a146f888eb0c26100445c8ee1197a118c0328adf05e907a66398eac83cb02342f28027219644b40638ed7000e420c0b6914702ce0ffc81e8097023249c2046c027011a3f3485c8e2b20ea05b40b79122811b02342f28027007a0adc094846308ca07940f481ed2c5a09bc0fa8fd51f823f9c1ff809907161fec3f987f91f0a22348db86df060e0e8c9ef81a303aa0df47cd81850222169c186815a83eb13642f281911c5607d40b7809308c61a14232914d21ee059c0679035038e025c9c78b090c261fec0018a5d10822f720fac16f20f507b673e816f1d9d07a6094846508c6109c013803d0f1a0a14ace8df111d612f434481e904de1a140b680970fe622440ce908c83d304a423282b71cfa3b8465e82f51c56033c74f41e58252118c15b803d1b32002c7d78ead2c5a09bc85581bf071640640ce90c10132037c3fd90611082033c0e3861315dd071e34086870ca61d4c170870d0f0210920cec78d050a56746f888eb0d2e0de42ac8538811b009c8658fdd011a451c0b7cd61058902360bf903d26fe05b48414027811a462c013816f011a067401b892522fd05be046816f02ee3da20b7c08d004e05e48a9909921a20a7401b947122fd057e2ff8fc3027e09c45cd81c703d1052e4598285256904f645f84f8819b11fcb38408d804e0234066916502f245441fe813d2222052c7b1815f02de424c8268599060e0e0c93681e3910a0e8a0a5d15107fa133c0f1814b1dcd078e8a89291013a0c1c3fd87f7111a20441d581610eea424c97d80bd030a03849398525095e2e3a0a5c24526a602648bc87fb00ca13ac83980f3058d04f604680cd02f24594013813d01fa3b9a09ed15107fa17fc9018f63013a1fec44691510c7604f4a238525151a05843ba8837212504f62678e351c620244231846722f213ac5f494ed0ca615649ac82e1180212e4358853f0b75033604680270bca13643688179019a585409e817709b21b442f296151e960ff492f8e6702e63d2c0fe8f13060e17fc7e1954b188504f68a38f5307fa057c8418383167a48dc5a540cd8da213642f280cd2c2a04f40bb8f38827b1b4426c85e5057a480c7a583fd0296399c02c813d0742071e8d2841a8297480ca718037118e3d74839806509d60b34079c29d23f103363689101240658547a9408d804e052c0469165227203348a880f322224a440638ee7084e0494947410f824a424a079ce51004d033601380c71dce459471a8285082a08bc17782ad055e08f4066911103de4ad4459933122f24cd4233928c819b08bc15782ad050a105417780910826071c9988061266a23ac10787830199023601385e509b205e404680f3021e078c0bb8f4483c731cc76381e302e6448c0fe902f060e17fc7e184952a9631020f1cddf0296119489a81dd974e2492087c02702ee043c7a581dd02e63c4a0eec177014203042138b8b024b0c1c2cc842b070649b4415830b104d043e01380c709b217946398ecf021e05cc746410f83de031c04e87fb0fae080404f40f389b205dc7a980990fe600dc4f688b522be118c6ae956f0b32420a046c02709b2179404680f321e20494639810e81e713642f2802702ee03cc01380c718e6394475c4125a4063d12087c0fd1d8d03ce7288f38811b44b47289100804f02348c58177004d031604c91f51765009e046802722723fbc7b180990fe646ec062915105422e92062c2a126f605b4849408d82ee009c04680c481bf0c1c04c87f710221fcc8db91bb0ff6210405e80dd01c203cc21c820b028607b491440c5a27a3da47fa86d101321fec8398179021e454a046c027011902a663d966d18b5023626c85e5011a13642f280a90da22eac0bc8f4b054208ea054cf4501321fcc0b991b7205e4dac0b09074811b3f340928f06804f05dc0468f63011a009c7a98f690bca36bc78380a925ce399a054c42708d6352ca718045032e09cc1c34027811a36bc15e814b004e3cc479a85e525ce333c6698ef9057a3974235824d29c5023604692e7231602a47f740b3879a0262054cee702e64134711928e811b023415b80a925ce3bb2054c2b725ce39f40b98e8d26fe027e0b08e9e811b45acaa18179057a052c01385e5013e4404137914713da118c04695692ada40f418381e31661027e04c87f3237605848b58fdd1dae5324841402782ee34ac0b992eb0c7607743c3878d0f0202a415a809f2286464c01b83bb01be) (ReplayFast.packedGroup 6 0x7419393e7004d083610682972272083600e9347003a0c9c013820d26ee00dc7f380370da205dc0bc8f5d229a0ff41509598841b0c9c00e802702ee4ddc217401d9cc60072042c499093e247a011c4db09b23c0a00ec177003a008c042820d006e44cc7a1832727ce44ec2f28223175502160118085003a04fc01882b7052f00dc89a4085804644b40118f450fa6007419380231f9a1b2c5d580370d96179489e93e721da187c958877b02f2448a011c023010a00c409f801d056e057601b9182810b00740428326821b136414b40858da205e4042402382f2008c7a9801d006e008c19386d1021a45146f293e703ba31d45d58fce821b04fc00e803700460c9c368806d07fa1dec08681fd00620adc433809b25a61fec23695f70bbe2234457868b0d520eac45b87210c510436193801d0da20212011c01d0046043419387d30da200dc77f8251010904362ff813f064e1b4401b810d1e92017c9f3931f18ea0a6c602410d864e0ff426d813f0da2021498f804301e9008e3e983270da200dc04c87f5118249640118fd127ce31d408684fe80470b6404c401da27205dc0ae8023003a3fb2011c15d004605e41b1402380463c020aec33f27ce0dbc7b0918902ba412c0b0937f212105767b093e723120574163433f867e0dbe0bc8f6306c70c9c36691f122a10cfe7b0934522ed0c9e8c9833f27ce0c9a1afc4db271d0cfe0bb833e86bb00dc7ae435389b63fd219fc33f08fe3dc409f85ff175e0c4c0b9869b232601fc0bc815f1ffa466482d937f02c242820eecdd303b90d2e7ee916b207a4dfc841433fa3260c9e01b9186861744dc2f3820d061644aa189c1e522850c3e1898efa861706446a542fb806e3cfa138c74508bd07960f2827122e507968cd803503ca3ff2177c4a120c107968c981e5233205dc84490e883cb464c01a81e523320bbc79790891e110bbe26c837b07d507960f280351ff907968c981e524b2342c73441e59a56464c36781e4858f38ac84842af89c2166415742b784d220d2157c29322910ab610b8fdc84e726141f793fa84e309c41568273006e4612138ccd51cc60ab47b782ad2bd654d43098ef304e24472156d3cf1cc609cc15682af1cd23cec12280371ebe1b3c37c861310850abe1398037230e09cc36780990ff6177ca0686f8855b09cc15680372bd63d7a156c273233213645898102850b46942af4273a79e24b473195350c263ba47b2911304e3091454e42678232359a012c02506dd096e2408d2c84a300c41348364845f187c8e84217805a367a109c4732ce1079614a8b1c833b0f44aec84eb15250416b0a8f5c81c344248a68307208d02a6af0808d811a462c0ce80a9004e02240c083b1083e023489e86d116950226046918b011a02a40ce80370bd644f47b4917f0da2026cb0a87fb0ff2135426d90730dbe3fd40328088815302348c58105011a009c0ce81e502d617ac0c08287291e02a401b93db22fe003407041e5811a45aa082c08d23160234082819d0bd605b48a983ff22a6169c7b48037012e45fc3fc86df03a207540c2811102ce414c08c8eed08fe017c9cd9117060e569c1378310833b023401390e2820b023401390e30bd604148a983ff1ed2426404d80370ff245fc36f81d1030a061c7fa82c32409041604682bd00d604148b5410f88d658c2082cdf10c263da4720803726e645fc235819d1dd9035e267878d050a5674aad82fa815342647768d4f1fe9023604680a9021e035c0c0816b22a217a489c8d592125035e08780a9011a009c2f491391ec6100c1079093020a079404c816d0ff2454436f816f03aa3fbc0888167209a0464773805901ad0796267838502da107c5fb4105a272083c84984030bd21e4404c87fb0ff2223436f816d22a2107c0b781d103aa3fbc2e4811102ce413408c8ee700b204140f28c590b6a15bc63341e58f464c7c95c83aa820b107c0f2833f020a315c1d5856901b7036c629420f9ac236c2087c4cf01520234107821322a2085ca47817d084e3b9c82688e7222205ac087421781520234109915107fe17a47b1816f1fde031c77380970ff21b7c0e881d5031204646c99092842706047b1817f209a05b49db9092841f02348b241ed832258049ce81a281d311f4a7640a9811a009c86e408d811a03a420180a90da20af4013818103d907a66e98e20824b05ac7cd40e9804e02a404686d1057a060420f90c107fa2d2a054c08d004e03a4368954511821fd415e8403024a00dc2f280991eba07a405441ed883e2d2a0f4d66f061d02a605481e518b61e443c6816d06a63c741ba818908420f945cf41258bca2d8c5a58a81083e59b4643878d06c62dc457c856f0b922d82074c6d109b2179427f88c10fea026479640e189d6249415294f702164674177866729d90236267808d09b2179401381e901c23d1485c80e903020ec4092828d007a377c0c0841f011e42e401b913509d607b4187847d2d32195432994ed0ab215bc2b382e105ea1a1c3c38ecd0e6d07b61d88b44824b05f4429902f1d8e046464140e9a17213642f28fcd0322352c763802d2c4a448c0c8816b20ea068c2cc829281c3133c2f2803d024a03840f68287070a06049ed800d02d6083c2da86bf11d602c4a7b82ef0ce203a2107d3db001a0a1c1c2835d06be0dd4ad793c3083907b605084d90bca))))) (q (q (q (ReplayFast.packedGroup 6 0x4b340ef85e52aa909c6a9481792ca605848a2829d21a241f20cec09110c901a60038f5300d200dc7ee915f2196136c022938f030a06440dc916a81871fd446080c281ef17cc7c8834681df17ccab5406989e201ac0038f531c0a00dc8af83d902e605841a5403f80d20f62003c4f100d600fc003835d01de578400580372a6a184c8c191870d9617ac560849b2c2903beaf080370bb605848c1917f211a16644968161006e423429e84c9221205cc04c90470ff628843eb818525fe122450580ae804f00dc7ad4007807e13c40358027000d00e69e984710df214f457386431b75001e2648dd309d6024423995eb25ea0f440ce80ef05fe51dc32995e900721a6416e876b0df214f4309865b0cb216ec04b85e30ff21b7c00380f721ca53c482b4007812e1fec420919721ce447482c800715de427c0b69154807302446e9819d1ed9009e34d84c91ba613ac04884f100d611ccaf592f507a253b4a3b854d0d1203bcaf480270df214f42ac86130a920b742dd85e3012e1fec3f985df108222d435186cb2332416c874911f09b259f457790a102da250a013c4f100d603bc27580911ba60f44a3b86890df2184c01c80271ee21b2ca9d40ef88e60bfc32a8dd325ea57ac03288b32792105c13681790bfe0b44077403f807e09c401b82852bc2460a142c4c90d1e0d7404c87fb0bbe14f42434271999200fa128c24705110906264875f2bb2003c99482da807f00fc1ae80371fce00dc8bf804504823dfc0054241806e058484692f3299107ae01b917e807f13c4035803f09e201ac14d81bd025607ac0f9cff51f5e179c655961483d71be43098471258e4bd40b08179012e1fec3fb87f5108220444608ff51f0a3f047cd8fd5017a0c1c7fe820b01ba1b2c03884f882570a6c09581eb21c602643fa88c1073e46620f5c471258e1be497a81eb02da4bcc0ee41eb8c2602643fd87f3108246ecb00901921562bbc860412b88e24f4c006812b0df2184c29e84c90d3617fc04c87fb0fe61fd42ef88c107a216ec0f591990eea5ad20f5c17902c20b1c0f584fe837b3c1c7b4815b82b6011497a8f2d1e26179c57e415ba5ea05847898e231e39029629e93d308e21be42ff8ae704a100fe14d815b0d9200fc0528f6d1ff201140bc816d012e4e3c3f981a123764384489909682571d1c13840a5ab3a37c42588643037a4f4c2388ae7167e4dc201fc15b053657847b68ff927a600fc97a80990fe646ec00886c9008a0204052829d030a07ac14c82eb05d204ac1b883e1083907ae9e9803f08e217fc14c94c283c34cd459f8c00837b07cc994415b8536056c14f84c90a7a4f4c23886f915ce3db4b0a85e3027609020adc29b2bc245542648f6d08e607ac97a829901321fd446084ff0bc614f49e986f90276004457392ed0c7a0f4419085bb0ed2056c0c18b1d05fa19a40f0859282b705840ad81bd2b5e0bf2128c6330c8614f4265813b28ae4f62120d2ed07a21e142dd41f388822cfa0eec1a10f2906a627886c90d960c4a0afc4f10d92088c189414f89b63f320a5c0371dc101a63a2930a802f11cc27495270aba17ec59f8069002e06a47a6834e804f3cb42398026807311c4af48f69004f0bfc032809100724c44a9093cd004e249209fc6d7029503f621481aa802f13a42fd95270aba4bc40068017154a376200cc4e9003103a607480e589d601942b0855d0549006699b855d0b5a00642f083ed02b5037e0469172819b457c865914700ca13ac6ae91f90586420a05fc6d714ed020e02c8241050a020a015ce630039009e072802a803b057c01380bf019a44947d480bf004e0334892801d224e3f143648f3d27ce07cc5d540cd817e009c01b9126817f05dc0bc8027003a037c07e80bf029e3bec3648161019a3c5a05fc0fd01be009c00e86c9017d037e0138f4501fa009c232813f01be00c415b913481bf00748a186c902e6037c9f38fcd1756179489e40df88ca448c0e0806d21da3f1c81480df02c241ba07ec0272271033601b84fd1e7e22fc9f3893d1e8102feb088fcc804f009c07e80bf004e033412882d8817f077402c80bf004d07760138031019a07741348365064f00dc7f3429b89b20d4a0eec0cd004e0074364826900620a84b08809908c61fcc8dd94b90086487a09ad4451fd10336013825b064d009e01380cd02ee3d4a066c29b003a0ae40ee8027003a29443649173018a10b2013c29b019a009c0bb80cd1e0e007406681771ec61b2415081771ee24f9c0bb814f1ed208ec0bc8f4a809b14742dd4027867e0074364806d026a015c0138fc101321fcc8dd87fb20e6136c150957912320b34ac78dc1223e013c02683f70b8d009e00e833f05361b2401393e70219009e19f80990ff61f5c0f79073003a0a6c24082b50d922e145d582a1047a0b3413a802727ce178c0bb817905a20a4463a839b17950cfe14d80cd232600743648fef0542031471e429b85360b6414d81771ec50a6e14d815f82f2007415c815e853705e400e832705361b72193c177085d057e09f85ff02be12545d742d982ee0d72086cff5021a3ff2163c5e5127a428214dc0371fce05cc267801d0d922eac04c87f710221fec4468037229a461c070904707fa17941d5917f0eea05848dc95ad2119083601b915e826b1b7400e4027805e04d441a401d804e4d1c00e4027841a) (q (ReplayFast.packedGroup 6 0x55dcae9406f89a2239c174404981d2060426888e708d605dc1d7800b0d1205ac3b780370be601248c1803710b2228c44f87d71186375c1534049806e442c8338e2f21e9011e078800709e201ac023804900de00dc03d88cd0486538c46087f5012e00dc27884371ebe1b5c044407b89d601946e98091027d01be024806f006e01ea06cc5e5070101ee27884370dae02248c3406f809201bc27884370dae022405b90e90dae11ac45992b5288e02644f685250fee178c44f936700f502de26c919880f713ac6e98091151a1ac49ac865317d101be1b1804981220d32023c0f1000e11ac278806b008e01bc01b8049023e45f46c38f5a809313c4035800701e2011c03780491eda11ac6c394f518e617ac8cb4049816e2fec7b4846b2ba6230444e843b1186251c20086150c36187c26c84f117f613ac0328dd3084e01ac7898cf719e604646a0938b0a4e1a3c03d8f1d00922fa423e88770caa53b42cb85610de206b44278351049502de5fd846b084e3da4ae988bf0d1e22440b38f1c80df01bc0ae811f00df01bc872806508d6058445993c928e2105c913829d1eda17fc23e875502f22d74606915521a2427a037cbfb08d601bc6ae8f2c80df109c3478f1d1ed2224409e8f70808f03c40038113006e01bc08b811f1eb600dc70b8e1303fa11ac05b9045258a025c08c80030002012402387fb0fee511c9b987d7128e204438f807b092e0d5466e824b0c0e211413b81cf04f502de01b84ed02ce422c04d87fb0fe61fdc3fa87d7236e251c460817f22aa434406c8383053a061482180b729c6010c0e294ba823f2fec1ae406f822600dc078800708d6047c08b806f208a3d6c88392c5012e046400087f726e6251c4088497040601ea08fc113006e03c40038167022e01bc7ad908b01361fec3f987f50fae46dc46091850bd6538c821838302fe4552037c037014211ac2138bfb1e663394670806e822f4f84078406f83de216412896af1146226c08b811f00de08fc3eb8324822703c4278806b0bb6002c03282c281e3001c23580f106ca0dcc089817d028a0634b1b816b05a204647fa95d30bce35044648f8f10722bfc7ce418d828a05f4235818d2ba62304461880f128e06040f381191a824e2c000816b1f1610347c741e789e210dc1368f86831b13c421b86d7011a3fda0a2c17709e210dc36b808d1f61044e1b980f1000e11ac089828304fe0baa089c00701e20d941b982ef006e0704235842702fa079cb1b816b05a204640a284d90802574c2f38d411182230c4648f991a0e341444e818d128e20e430a843b271601ec0ea81cd02260124023835b07aa1f8a0a2c46b1fc6454c7cb838308fa2e045f28423068a0cd40a242d188d63e047bc831b1ee5079e0be82ef08d60b4408c83750802574c6a088c11186203c4a3938b000206040f343759a3a347c7f982511f79079e1ba861f03cd0dd60b58f8a85a33e0c7c082d11eed0bbe21381771f5a3eac26c83752c6e05ac1778fa286eb05dc7d6846b1f3e216444f88c31c110dce1b280f1000e11ac022837302fa0dd46e29053008a11ac6e2811927ae54242f5816b21350dd60b58177050e06dc005846b08fa438c0d08b9286e70d94078800706e601142358dc502fa05ac1ba811927ae48f484b86cb21350dd6022846b1b8a414a1b9c0f106ca05f40bb901902d6418405e870921c50d961b280f102ee00dc1b8c3d71fcd0dbe2748fe686cb001c078817d006e05dc23583d70016411c9eb816b21190bae1e08ff881e3001c235812901e23c1a09ec6cb027903c6175800701e201142358f691b8a3cb2078c2eb000e03c41b1c4f1086e0d3e36b812a81e300dc175800708d60d3c0138ce519c23d647af86cb01e213e21a7c00708d617fc23e8f691ee217945aa42eb800e11ac094834f09e201ac1b18f0505d600dc1a98efe86c700dc00384f100d60cfa1a9c4cf09d2168423e80f7158a019a1a7c00717f60d3c783425188d6187c42c8851297a228c4a28229008e1f5c128434f89e201ac0038bfb069700dc19fccf91eba03bc2f981b9266e157423e83f3030a4e643ff87550b210bae01b8eff198a0f620e4c5a10bee13a47c883d8802b019449280e5054a116c23081c900290ba601b800b22fe4424168c61f08010b0e99b800a849b4e2c29740f181e20932095c0891ee1001e003812b1d8d056e1ec83d68257001c896812b000e00dc109913482574f3c0038fcd0586001c09595e1227d04ae01b913502b613c4035812a82b700dc79f815b1e810b0e0038037199244d201cc0432cb1001e01c80071dad00e6003814b19aa13c4035800705860b4473e809109d6374c01c42d19cce1be43098aa91de10b0e003840f000e0b0c73384db1d5a025c3fa88c105ed0b1e2f38baa85874bd47338e8d013e4dfc138ccc91dd903b60c380ed1225001e003828504e2001c074c16b02ee03a2138c00704e20a169e7820c84e3001c66a817d1fba40f40228177219604641eb916b0bce4e82136c6d70119077e29e84c90a861bb42a440cd8fea23041cf916080d3061c306400789e201ac00380cd00d1067626784eb0339033601b915f1ea6033427890cb03be45bc36b93e1011245ca0efd3e122d659743659172827f1b5c23e94ed0ab2158417a81c704da4bba066c03709e207041389543019a457c8b5813f22e6) (ReplayFast.packedGroup 6 0x33c776803d007234bc7bd40cf801a00dc77080cf01b20f5c73340d9807a00e492c8048819f003401b8ee1197a32e41ec4049801a0124778409f8d9609241cf403d801a01242788039057a00d473e4039807206040674039801a00e40a5400d809211ac006809f09b6011406c80f101e6011426d846b296e00dc367803d2306391c0ad40f181e2011407b807b1e5a36e47b440f781e200f41a540d9801a027c02284db009211ac06c80f380f652da06cc00d013e01242358d0902ee03c401b80d91eb503c602284db08d60b4a06cc4f11b3a072204fc04909e2003415e8035006e11ac06c809f0d9e03c4079800b1fc60f3c0818eff02fa05ac18e40f388d611f4ab98b5881e3003427882bd0092036401a80371fce00dc1b785f30b423e4401e846b266e11f40ad80431f5e019c7838167258a3e1206cc46b001a012427882bd006a027c06c829b020605dc78340d989e20af401a803706de17fc2d08f911fce34941ec409f809213c400682bd006a3fe203dc2bd09e21b2436881e480cb1b74189404980ca052c024818100ca012410080cf00ca3b3c03d8e7d00920b546fe8eec80f701240c0804902d6019476780cf00923a7c0bb8ead07720674776404980ca01247568e67007202643fa88c100f63bb41f3954480f7012434d807f06a501260328cbd1cce1a6c03f80990fe6012473e83d91dda24f404f404980720af40328e6701321fd446080491dda13645d48ef480cb03640c080d900f6003403282d9001600dc235914d240605f488480e1048a218ca9f80370101036603d806506b901ee06c818101b203a4006846b01e20a6c07b9203021e13f446388bf118641cc8dd894701e6344c03d410f857a11ac36890e908fa0ef207bc17701b103ce48d8fc081e303640bb83d681b303a4032846b1e0e01140788f6908fa37147b880d91e5903c601b869b00fe0cfa074c00d016f0af449b407b9faa3ebc1db8fc080cb003401b806500f63f9c26d80b680f7019400680e900f6002a074c0990fea2304235803725ae461a03dc00d00ca00dc278807b119a02de8d880818da2461a03dc00d057a018a032c00d00ca11ac04c87f30fee1fd48dd8947118201ec0408faf25ae3ff2040c46b01321fcc8dd87f7128e01ec05b829b010246c205bcd290d3601fc1ec4065801a11ac04c87f51182067403296350da24664ae990e880cb067423580990fe64dcc309806509d605e40b080e9236213648a980b707fa03ccacc40e98d3601fc6e9819d09d6024421386c90da2466405b90a117d2217c329868926b102063688ffc80f758441ed8080807303a403d800d000e00e473380f101ee3ab2072c5eb2d2d033e067816b01c9033e006814b001a3b3c278806b001a01ec07480e500723ab40678e6701ef025c3fa88c11de23bb426c82f6819f3ab40678e671cfa3bb40b78ef4819f133c27581670b4e024c16d86970d2a374c067895305c21e1c3be86d708fa0bd43a981c72a961cda01cc07b001a001c9f08e7d03720614733812900720d7a000c18702a22004489800300020ea413d40e5800e003403d80e9021e00dc072811f1dc103967678e9f01ee3ab473e8eed01ca3bd40c3882f0345047e07483d7021d03de01b813d1dc205f426888e7043213ac0328925054a0e4419c810b063253b423180f7050e53dc17e410f801a052c09f800d021e001c006807b01d204fc08f410f821e399a08fce67023e04a209fc00d01d204fc7568ecf1cce3a7c0898eec827f003409ed3e10295047e23180668227058c04b40e982ee03a207bc1b11de103a6074807b001a001c07b8e66821f02743f980e51d3d03c627880f081ef13c408a8ef101e310dc36b80891de903a600684f100d607240a540e59cfa24f47764063a872069cb298063253d01ee0068ec6809301ec0d3400d801a001c235843709e2039401a80f10092044c07481a9021e520427e871f0c3e22fc46191bb128e04f407b811f008a1f6494e923d25be5184114836104962114423924314b21b9c1268d74823f10dc024846b09e203a40d484fd11822254087861f228600d408f413d800e10dc00680e501e20124278811301d206a48d8411f9f6658dca22912281e3003408980f1000e0034072914309e200d40a7822323623d12089c00d228613c400380e5006a11ac0a7822309fa23040bb87f5012e3d12078c3d7052d03a685b830b22750396078816b01e20394006800701d205dc0be846b030200dc08f847d0225047e0db83bd15e63e840d090b4822f118432f845a81cb003401b913501d213c4078800d000e10dc8a1808d0dfe05dc0b580e482270c5400540f79e820c3c79040f1801a03a489e8f45008e001c8a185e518e503a600680e909e200dc0358ddf02b644d2074c037001a001c0748f45217244d48a185eb033a053c63940e98b42133c01b800d000e11ac2fb8f45226a511c29285bb0f0203bca2481b880f713b4a3883f1056608e4747404989e2136c26c8226808f136489e400d800e11ac278806b01e2011c26888e7030205f40748049050e05dc9ed800b001a05ac01b806f119a090ca7188c11192227441c843d0c260d9c05882a5030a0e44a7b8339039a0c6408c82fd206501be2d083af09da03da024c00701e2011c074817d030211ac0248177001600dc121806f22aa46148be904507fe))) (q (ReplayFast.packedGroup 6 0xe400393e7007e008c0008fc5021e03dc7d280c3013100e60118037007e001c0ec8fd68047000426d8ad9000e008c12d80010072051408181a9058e44f201cc0070046000426d80a100da027c06080cd0132187c69187f30ff21fd48dd86df118255941cf93e701d2466472a819100723dfa074c001022a0dea066c0c10002136c04c87f511820e7c88f40c1800e008c000809f022a017c67881a521d1027e00084db007e027c09080c1034a00fc07b90cc818300fc00392e7218d027e00393e700470004011800709e200ac01b90b109b6027a011c001004600dc04c81150016136c3fa88c1073e461a04fc12f0131008e000803701ee002c26d803f019a0262000c0e90182000404f81a909e2001c0158023005a58dc0a5811f056e085c0888ff51f5e3f542f3954507f6492208fc14b00460304b1b80e9000e000404f81a909e200ac08f800b0fa600dc7f18fd12a8a230444a813481d3052c0608001013e008c0a79089029e58dc074414fac6e13c4003802b2182438c16a816b20c103a607491528297052c0608001013e06a40119637224644f4aa288c1112a000404f81a9288a450a0a5c09f028b13c4003813f805642e2060c0c10002027c0d48007004613c409f81450fa63fd4aa288c1112a08bc7e04145806e00fc00382ad22bd04fe27880070056002c10b8fae8183030426d80a10002027c0d4813f0322551446088bf112a46eca568145124208bc8784145807e294209fc0070002027c0d484f1005600fc86590b9164642aa060c001013e06a409f80c109b6019427f88c1112a08bc7bd90ee80cb13c42f58064827f00fc8b540e5839620cc06e40c189e2001c01590e2813f008c112802303020004011809f0182001c0168301018e03dc005816b006e3f447dc8ee51f25030600380c7005a0c0410a803f00da3f6419b8fe32c12119444f88c30182002c0728ff68183001c063803f1fb200b41808fe308ca05d4119409f8002001c011802d060209bc04f80f70016179c24a88bd010e044402193a0813f001c016830103d5008e00384f1027e1f4c78384f1000e008c0158037000206a47b4809f04b60bec00595451b720644464804310724c7c1648f5e813f000409f802309e2001c0158f6903523cb4aa28f39118222541174023800e01b40a2814b0046030419681910bce001c6dc95450086232498f883902220732011c13f000e13c43e981451e72187c0008023013e3dc20a5c0011ed1051607b8f2c827f00fc7a9413d85aa418208fc03f006e456c36784f1000e0af4015800b2a8a232441c85e7006e00fcb1b9145071e05ac83e410f807e136426d8fd881ef4b9c00340e98d9e03a2079c0b7000e4f9c0054001816e001c00080f327ce13c407b8035020600dc367810f2c6e002c8a68fe701d30a8494980e910c1043e27880f7006a001c08193e70d9e03dc01b910916463f9a081c007006e4f9c89a40f7800e00fc01b93e722bd0006000818101e7003400340f1808634ca006d3e706b90006006800081d346ec8f9941f2971000605b800b000e031c1ae816b006e1a3c7f3908d09b600041c1914c81b300fc10640cfa2be01447ee40b7800e00fc27892e7003901269f39114807352b40e88003007100fe731800680730ddc8d6400da7ce001e00680391dae00e40a58007007232e401f8ead002e066a01fc0070072179c1384007807202dc00384d926d257a47764007801a001c01f83eb009102de01f800d000e012401c86cf259e03c201fc039279e399a01ec7752d3d00e601e80cf06ba00f401c80cf007e06f4067803d006e03a47ae40a781b22f3a01ec0f3279e00f405b8045007a00fc14d93cf001a001c02486cf057a29440538801100e22548399637059a451c5de839d134903ce01e93cf01ee011407940f7807a4f3c05bc00d1fb900f69e7800d006e00f48af403f81ee02dc07b800d020611f41eb8e01007d040e66480f681e7003400380490d9e3f74079910081ef033c01b8f5d001a0a12079c4db1b19033e04a809900721fec2ef8049001a11ec00340b7999200e600680370072457a024c037016e012477040b7801a00dc02480b722ba4f3c06780b7001a00dc024892d22b9033e05b800d000e00dc0248f5b220e09148ae83052a6902de0068037009257848af40a58b5a0b6a024c00d0092029476a8cd5014a0124732800d000e02dc05280491cf63b5404c87f30fea46dc46080cf1dd601ecaa28eab25ea0584745936b1d39033e0528049001a332476a40a58092029466a80ce814b01fc02480cf01e600340038e671dda02643fa88c107ce55140528eac81e7033c2d084e9197a0902078c4ff09b639f205bc049016e033a06ccba317e1033e0068ed68093012466a80d9019e012400680072bd60af414a8f0d1ff10366af08048819f012405bc00d000e0af41094049801a45bc01c9203009100e6006800700720af45288fdd181e3d4a01cc0b7001a3d4c04c87f5118200e4aa1916b082213fa01cc0a1001a00e205bc00d05f2001a024c00d000e00f402480b721fe3f6c1508245008a0f1493140b7801a44040068007048a0af452884d31fba136c02294b903de2444ac088010d9220f48f28207040a4c4c13a86130d120e6c360828f228d01268808fdd1ea60c2404c403d801a02dc0034039a7c23f72006c049001a) (q (ReplayFast.packedGroup 6 0x9c15e802b0002133c34d807f007e024400e803703d212541a68047042e13ac17f94ed1b5e3da4329854d0ab2179c17087870ea63dc412986d1015213fc45f88b52cfa3c742d3816d05b6107c3568adc808f00fc04880010d3601fc1a68027003a00dc0038f5d22fe00b4b12816b229a0ee4846403f89e2001c01382bd005600340008f071f5e00b4b1280371faa0dc414d8ff50d223ff436884ff119220e41c78124804f000434d807f09e2001c0138049007e0244063834d008e1a448a180a90d92585201fc037001a13c4000803f000e3f347f386d727ce02347fe4049801a001c0a280c725ce3eba013c007092a0124000869b00fe13c4013805f0122031c1a68f45227a00b4b1296b702d6345c9259123205e41d4878823d22820c1c0f7841880bf003400080071e0e523c7e64049801a00fc0038fdd018e44b2013c00d0002001c00e8145291e3c1a00ec4f1000e031c015800b042e3cb2006c4f1000e00340138037003a00ac12d9135001609948c34027800e003401880a100021a6c03f84f100920af4015863b04d2125415a905100be023c14681f72512087c9b0821d263e07e4099946901ce54b4b2d964b04361a5c01386830cae4f9c08b837b0ae2029a02fc007001a096c1ae4049800e003401884f1000218ec134801d00563d148a190b9011e134c14685eb2512087401b931f226a04cca3496b101ce54b4b258253022e51fc2b8832a803b007400340278ea615fc2ba83888047100c07a401d80020984140863b0dae0d9c6ed81f9000218ec944800703ee00c424a95b6801b00740e08027004600dc000869b00fe0034368918701320d4c3f987f923320dec8dd86df032209aa013c01d0046009c00684f1007e0004364808d000e012401696250d22455c8cc8191055e05ac85040498002008c01384f1007e1b24095400d89e200fc00080230d92009c046800d2285009e0068023006e001c9f3808122690036278803f0002008c3648027011a003415e83a5003a00dc34d80070d221b4c48b826f1caa461c8cc838b0322416c04b8f7f1612046c3f987f90fca46ec36f94ad07a60742013c00d004e008c364801d006e0284000869b00fe001c9f38e210be6168406b914d01321fec3fc888d0dbe04a427b8347230e063c1ff877503a20eac0c380e102ce4232013c0230d9200dc00084f1007e001c8af93e701bd00360038001291e008c36484f1007e04ac0038001291e0032011c01d004e008c3488baa8047009c00e84db0046012434884ff118e22fc83991bb1a9a001c000802d2c4a53748a94049803a136c7b481912a8a47ec45f4023804e008c00e84db0002001c89e8f450bce0644016962509fe448c46488390346450a013c01d006e136c0038027012a4f9c08285eb230d009e011801d006e0704000800702064f9c2f9836b1eba06040be914d01c20c841fd9187083e17ac61d40238046001c00e81c109b6009c9f3837b2c29009e011801d006e2eb48c34023800e0004a4784f1007e0d749f3834e803b007405b80230d92001c005805f012a13c4000803f266e02248744023803a02dc003800b00be2eac99b837a803b13c4000803f003a1b2405b80f3011a43a200ec0f3016e00740118007005a136c000962521c642e486082a1047643a2011c0b71e59007607980b7000e0004a4784f1007e1b5c0448f2e8003007400384f1000200fc19e401d804e008c26d8001000e007415e93e700f6019427f88bf237635348ca40278046136c000801d006e0a848c282570039008e00e84f1000e0af4015800121c90076000913f000e13c4000803f067a008c0248027000e01a400e93e7013d01a600385e703223dfc0788b08803b000400e800709e21f4c0248c392305012601382250181009e011800709e200743e98001004e00dc0248fcb2266136c9f3913b0bce057cb0a4049800e007427887d300023fe40138023000e030c9f380490002027c715816d2139012600e800709e21f4c0008ff9000245540038087009209bc1c590568093001c9f384db012e1fcc8dd95650ff21b7c3fd8841000201b40248307013e179c0b781911efe39247268068813f00048ca4049800e0004024816f223901a6a56806903a1021e26d801d0002025c3f991bb000e13c43e9812908c600dc1378087208a483c021891302ce422a043c00122aa00dc043917d02de4612043c001006e441c8aa830701a602542f99185053217ac1ff8bf106ae2f6a034c3772999009e000913f0046009c0c080c0804f01a40038037004e0a2c04f40698002455400384f1003a1f4c213803f00d20cec782802d02d63e640d58043074d01a60009155018201a4003802d006e05ac1808463003a109c0008007220e422c13781ab0086021a034c007038213c400e87d3000205ac06193e708fe06dc0348af2818700dc0009182818300047b6409f8002001c788802d0601009e0009247004d008e000802321c900e618380e301ba10e400281428047001c9738001000e13c401590b6803b00fc8b78001800200e400e800709e21f4c011832727ce0a6c0f9401d807e001c2788115003900e604f800700721b3c01f80d927ce550c06087f51182551415140c18132000204fc03f0072001c27882bd0056432a01cc001007e001c278803927ce027c06381af005644a4b2e90ae813f) (ReplayFast.packedGroup 6 0x54495280b6816b0a7c0a840119cc6030424495350c5e24b400e84c90a7a1114008801701321fec3f987f7108246ec40880b5026a052c09296010dd2030a05ac4c901a6054411581190339012624484c90bfe54d429e86130c5e18f409d81f10d4d005e05a8049008a0e940af8135013a1fcc3fb91bb236e229c4a38161012a388c05e95a30326030c0ca8017019a109c0e4807f09be471ca83846723be0ccc116811d26764dca00bc0b5002e57840ae41498dae023405b4017813202d400b81df019a012426f8429008a07e424492c7029200720efc0b5022a05340824017816a04d403f8017019a077c0e480c283bf02d408a905f0209005e05a8017003a57ac03f4017816a1fec420804903be033400b8e2303f3058404a41df822a187c4fe8105048a0aaa00bc07f018604d400b40c5898a516c36a863b266502d6301848f01425afc06281f9040613942d08f91001e02643f991bb14a20812007d6210572130c272853d016a46e400782dd03bd080eb5f823b091e0124101853d10ea531c309913d222e091404b87fb1082082c183817922a5080e062823b22d507e6062823b0986180c3778207193a45aa062c60303f2080c1218b350189090e301820309861bbc10381f92d7e08ec59a913a840f0ae40e4420383f25afc11d80490406081c8998e792261081e121913c840707e411d80c5268a39e48bf41f9891e012410381f92c421b2412181790405090e233825483f35afc11d913d040e08ec0fc42078986081a11dc16104760124711848f1af641d211dc04909c233420fcc14d22fd00f626184e52c4216848dc82db0d9200f2062c17922aa02743f9816103f24272024c243002608ec12184c504920124767824b049a180c65c8ec71dc20a8437780171dea1b24062424da68a3b1a125c6d915d903160628ec31c560584749404980923b5a124c0491dae08ec12186030c72577c36a842507964cd211dc23b0487012406082419cc6033211dd6bf047601240098ed709063b1c04c87fb0fae4b1c9268eb88477004c77842398db257220d7d2e7044d012611c81af25ce004c02441af847202840608ec70c0606ba11cc2bd046a004c15093451dc22fe43648ef5018a05e4767423580560302119c28f00a502e60c281ef25fa1f2c05c9484845f120c260927e8457054429e84c901ba4b1c221803726da184c0d28307041601c4597410381ba388c0814227802600aa03cc6f70a8e01e2111cedf2c0245f20dec1bd1dc5087e20f8001162108763668b22842b119c26f92df14aa52fc4018613047a22ac10a86808013166434782a10012216c4008934843717a42018b9c84333f4c19442178d1e4ba435387bb063d062e23384df02320ca498e87e90fce062c44e91bb114e10f421d91c708ea0ccc30a8234842b192c19941d382320644b00939d03a503d626f80f4842706442f485cc84230644b44420d898e081e3019466840b471c8af41ab83560252101d14d0d1e57dc8c342018ede0b2c16d41f985420842024c02b009107de0f7942d2c0e4fc20f9d5bb029507ae3ce807e83d31b3499041e782ba030c00e81511dca02520f2d39f2801078607c8eec83b342649c8917e838b414c0e2911683a302540e7d39100fd071e9a280f6814b139405241c5834a454a0dec16f1d9501562d68acf2c9900c6b1782610062124c36d963f00aa4afa0d8c493171106b63648979035906be09484631af10056275801481070efc04141ad857a0792012c01f004906a635b83dc834f43440a841a182ce06820d2c09d0ff61fdc4208811033b112c43f83310819066e094809d270600e20c6cb8316fe0e745be4175873207040c38aeb07862c92072c187017a039207cc6db2c41017627184790db6524a02ac50d00ba161407c4001800201520b1c0012515057e0008e3282bb00048c74151800245420a7c0011ec5052e00090dc828b000471b4135800238c2097c0011e5104ae0008f64824b000471a41218002464208fc00121b5045e000904a821f0004237410d8002449a082c0012271040e00090d881ef00048ac40f38002459a078c001218903a6000903881cf000482640e180023c3a06fc001209d0376000901481b3000481540cd80024592061c001231503060008ee6816f00048c940ab800242ca053c00121bd027e0009090812b00048494089800241a2043c00121290206000908680ff00048bc407b800245d2034c00120810196000917a80bf0004754404980023b02023c001221900fe0009112806f000485340278002408200ec001222100360008db2801700046db40079fde0006000869b00fe001c01382bd003a025401b800d012207a424a803f09d60bfca7686530ab20bd417087870ea614fc39b800b05620e2c18b86610455002e000869b00fe003401f84eb006e07a4003849505fe194c04894ed0ab20b8429f878705ea1d4c39b800b0d92071cb5081e08017011c26c80010d3601fc006801d0122002c1a686912c29011e006803f09d6002c00080910d3601fc1a68027003a1a4400380592332026436880aa807f002c000800d01221a6c03f834d004e007401b8691012a461c44c86d102090036013801d006e001c0068fe727ce3ff4368810c8017009c00e84f1000e0af4015800d1f5e002c02c90e90da24cdc678837b09b2585200ec4f1000e)))) (q (q (ReplayFast.packedGroup 6 0x46ec8bf91350072435200fd3a5000701b400180130469000e0458003003e42e485581391742029200fc08b003e0214014917f2722059c84c40298116000c00f80990fe646ec01491352212054c0218055211a061c78d40558116007c00180292212054c0219135014602643f991bb20ba0152014c08b0006028c04c87f323764e44a0081850052015484e40298116000c05180990fe646eca0081852722137c045802900ab17e4272816500a9028e158801c810b02643f991bb05e250841509134803f0a2c045400381160214001861f227e05749a29183071655743308bf88007022c09c802f010a028c059809914ba46b43fd87f30fee14940018b1b0bbe210444f8f7f041610f4181846301d6007c0648095213a00f484c40b3814642e40fb90e4814708f405140a5a68a4352051c08b027200bc04280990ff61fdc420889f087a118c18681ef046d022e007808a812741e424885fd1f7613ca042c24101264d1c042916b225a4f9c9a2915e81270214049916b225a45bc9f3814d22bd024e00795cd01174a548178ad920ad0216042802b02960214007808b1cc603a2045c093010a022c14581c6811704e401785bd261e253c24585450892132c021808b006219b41894093810a1384007813f01b204340c8894f00864e3a042c0130146024cae6800f014a064427080850b320a4c0bf9123058a450a051c5bd0026028c05980b90026573486540b9801e40449a39016816716f400880b3001e398c81e40b383221384ae68167210616641498db122e5028e270801115b2028a052d00d2b9a42ba051c0932b9a44b2049c00f028102168368167204d01de022800f0fd22004593404f891e1b54b0d40118022013c022807702e6030c7bf814a80ef0044027816700ee4264042913d02e6438c69a81d8810b0a8404c91bf21a21fcc58d915302e2438a03bc011009e02cc0b981a0809f0114007905301663dfc0cb901902c2401a014cad920e9005e04a95cd200d004677680111c563a7a008c00f02ce3a32007c0112a66005c00790d5002e003c03b90cb09be10a4af0800f002e013c00880850db600a48718e2320c221d4855804521ca02643fd87f30fae46ec05c92de810b005c007801110ea42ac027804501aa42e203bc4df009e003c00b80a10682248c15090b8809f005c0078ead009e003c00b8077268a42e203bd61d0021013e007801721a900a626084831c0d006626084831b09003e00780111c320064007802922fe3b84270819113e500a600884c101a601449c8848310ea3dfc84c8eed023205b40e240199cc6003e0078019002200a402884c3009e3b5c78c8076809f4e4484185a700a2004402780779efe45aa027c5fd09ca086423180f8805300648af400f80520064008800f09ca4d14117915e801f003c8cc82f1230d003e014801900224d148af8e210906003c731917f03a63b82018c211273a4e52014c019228600a48969135227a398c02885e915fa3b1a014c01109ca0064117912c803300a400c9135005200640288f7f227a0064014801109ca16842fa825508c603fc261850f05b500a6014807700a209647bf80110986028409484630bfa013c00880311dd901de01480970fe646ec0088077010a00c47704085ac0245fa03bc0a10252118c07c8010809f1b6c28240298022587400885fd012e1fcc8dd80a100521b640278b8708c616bca2c84b12b3a01dc08c9601220a066c8a94077837a3b72027c01100521b64261804f00ee0952027c0511efe09647764029814204a423180970fe646ec00886db2c4200a411180970fee20444a387f32376109c770804502325804039910503fe187c09d4029814204a4231801100a209647bf81e080330a8404b87f323761fec83991c70032460c0d991868033025c3f991bb238e50848bf8e210ff61f5c00884c5010a3a248468093014a1a2413c827706fa000c051818506d600a2008c0170296025c3f991bb00320304008934500fe4f9c061803985425082008c019002e052c06080970fe646ec02781510022500403f93e7018605bc05b4011820a028400880cd02520064060849504de013c0a880170296025c3fd888d0bbe06140c380950b4e02fc00e83070072066a05fc5a7092a09bc0a880d3017e057434780e314ba184c05b8e7503b60c0c1be832e81c705440ae84390d4e1dec05b404f802e052c00880cd012e1fcc8dd811d01865084050810500321fe41548f7f009e0644a0084e12aca1b7c0af83a50252043c05b88ad0bd2038c439411d802e052c00c80c127ce05b40e840e38236073201cc11103860c441d14019807204140228011002e052c06682590232026403f8f7f0fe61fdc3fc80c3237646dc4a386df0f9201cc04a8019030a52bc15f81ca807300e400880cc8073005c0a5811d014204a40698119012e1fdc40880e302a200e40c940e3823a034c071819382ba075c00e40e38732046402280970fee251c03987f3102202840948427057a08fc0ff813b08720f8c071413b800a1fdc44f87fb10824f4421f411d884e011400b811d013227f430f87fb0fe61fdc42089471022052c08c80731ba207fa08ec017029602840948467008a046404b8f7f0fe61fdc3fc91bb236e251c36f87c900e608f403f801d0186025400c818525be52bc0e5829d07ea0b94176827d0d92) (q (ReplayFast.packedGroup 6 0xa600f82bd0012008401480c31dda089ca36928302d6438c8bf818109aa426402880ed22a500a601080090186331c8b5802922fe05dc871818b02fa414a014c0092a66030a00fc003003e3d1400180091ed200a40a7401f8012007c082913d198e17f40be85a109ca56ec0bb912d205e3b1c1eb90b9015644d200fc03100124f3c02e801f018604940ad40319a8a01fc0be80e700a210a41128181003a05440b581aa8013017c033803102ce008403c842709c2000c78e8197001101e603c803080cf00c402f806700f3000c0a795cd1ea5019e03c805f00ce00c4001814f02e6068436d8d35091e08547ae407980be0292033c05f00aa000c73380930061017e0be8031817e351401880ad00be060403c403180ce00c40568021217243a410e90aa80cf02b403c8067217207d4056802121d201e4b1b90c107fa07a2033c0ad00f258dc02fc41f07620644056806700f100c605f8d45015a02fc03c80a100be51b406290cb225a033c0189172818b02fc663807880bf02b405f807900be331c865912d1dae074c8b940bf815a052c03c8181004201e427085bd0d36054405f8105035a0fec11840bf80421a6c112816b03cd02e69e780cc815b05dc03cc003029e54cc03c805f0172089c0018e610142008415a85fd09c23d147ae8e67054210a4347891b01aa200479c8875091e3d4c2338877015a30b205cc0790042000c7a28f2d05425084403907303663dc2051c0031ea501e602f80032c3a3dc473380032d7e34d47968f5d032217a408c81e480bf000c78980b900be05dc80c405f80be100c82d405f817e039c051805f2a5605dcb43405f998e40946a2903d014640bc03c81c100be3a34aca91ae8167124412f40a380063c4c05980c50146134406480d7203a5afc80540d7aa5605dc80640c981b2239c01340c5857a028415a8af6816702cc05c80e700f302fc01090190026083466380791d1902fe0018f12817340bc6a280e68167000c78980a383220704033c5bd014205ac0db8af080bf008407382452c025024403904720e655f45fc403989721a5434b86ab2005008601c85fd0146017c01c80b928da3bc405c805f0072083423b816b00ce4654059805f02d600842cc909c816700e405c805f041a4392010c045004200e405c80b3048a017c106816b03ba200c4a380730222201447484e108ee046482b8d6f2336153410940b98172460c02f80391de256ec0b5817d232a427416b90568173460c05c80b3816644fa05cc03901721394010824509be017c01c8cc722de465423394bf032e5af205cc039091e17f402f84c70a0d02ce6a2803880bf000c7b68039091e00e402f86d90bfa5164258959d047221242d780031cce3da47968f4b03da3dc202fc03900be004c0b980b31cf2000c7338f131e3a388c7b440b382c2017a052c0031e89017e00180391e8a3cb402f8f4b07f600840fe8e791ed2064405082b505220a845c687eb1799017e01c802100063cb40bf816d1e263c749d28d431eb900e6001814f00420574045818102a205ac02f80390129022e0bb814a80bf05dc045816b20c206040a8948f00be01140be80dd020637f407e838c811705f4a4780e70182046405b818102d6054404a830707fe0392010c021014a057490180558006053a01cc0a1056a04141fd82a102e900860528021007217f402a4039816600e4010952b01723b1489981772c6e0f5c85b9155011644ea05cc0bf0172455205fd637004102e605c909d02d6008205cc2a100720084a95817701420ad405c90d307ae055487040b9828e02841fd8174816700e4010952b02d605f4a36908b2266411405e95bb054252848be4039804254ac26380392aea45540bb816b2b7612442fe850d0d9244fc05983fb027a4382059c05101e900e6778887522de119c24780212a5605dcb1b83bd21c900860018f6d0166000c733893b0bfa00e40018f710166399c009849119f217f4262878d0042107c05c84e50b4206a470340b980063cb47a2840301423da42f48191043609cc1508c26816717f437d800301423d4c0598f45091e39e436a8b3500721e7c7ae8f71056a0a842338c2f185a1ebc61840b38bfa02cc25891ee8167000c7b884c519f21b645fc8f5d0bfa33d406b8f4b05021bec7a986c10d8618d4322878100421c341108f690f3e07b4796817302c23c4c1cb8f1d26d60e0c41388ab08ea2f9c2e18bea8157119c10c40a5803a013c88d40a3891e2e2202ac28d00a9022e0f69142810b10a426f80d480f3411ca04903c80ef1bd403c4055891e031201cc48f0daa18ec212945a802300dc1c680ab23c203c2007c48f0b5d000e0018011001e13942fc89890986003a014c4e509e9007e0da8e00802f386481e400f800603040af83a5002e0334007807f0052137c23392cd00ed003e00180110be6003c0738541024a04d42ae80ef03720fcc23e9381025a162a00bc00f01ce005c0b9814a802f003c073801f002e4bd40e7401f801e059c0734003803e003c0738003196a007c001803925ce052a01cc01f005301fc00780e72722059c04a401fac3a000e001801f268a003c817401f8006089c0079019208e4f9c829905b1c5605bc803816d2069000e001828b00fe000c9a281048007089c001801f1cf200a49a280970fe646eca00913d032242e2014c0990fe6) (ReplayFast.packedGroup 6 0x17c2fe800f012e1fec3fc888d0dbe0084afe800900aa01143ba878d0bd2100c03c841f03aa0eac2db80da80431b540034019801a017c00386d917f22124042825900e9000e03a800300be01bc02e808700a20084014963700f20034015868f02d60064033402180fa00340158007198e00c430f808700a209140118021060e06ec8f5883b08ce46dc042815b041a05ac02a803d27be019a043cd45000d01be001806382fa017a00cc3831e4e0112001c06300a201d400380230032000c01584c50db201bc01881012b9a120c576802900ba00f408c81a5053e01e2037c00700c601440438074800701440038003010e00c2001c05500a2001c0508d232b9a0174037808500965afc43a803d0052046404b87fb0fee1f5c4a380bb00e608fc123800280df001cae6805d09c649bc01e80970fe646dc9ef806f00cd00660318051000e01d40448019006102260038087868234d4042406380c6003c02a4063808a021c04c87f90dbe018c03c803d1b6205b40334063801e015403180870111003e007800680c70af40038087007a0fec04580550bf2018c58b408b80ea021c01e809b0ff21b7cab8805d071e059c0334089807a17a4022408782e6021c02e804700aa05840918066810f05e403c40758126215c060406f82da32ca031d5951689016604884e705b5011e0078047000d01362b5804c808f03ec031401f81321fec3fb9073128e0b3493d8074801705f4901808b0112011c0b5800b020a0a1c046800d00b204d4073806f003e021c1ff8b7e8113011c0b5800b020a0a1c046813507320034ab6806f01ce007c0448087060e0ffc5eb401f803a02f400f8f57101a46dc9a880c2811b011c0e0801f00da0e643cd804707320d5c02c80e7008e00741838b7a80b3007c013c11901cd002e023801f07f60af41cc81c100b2002c30883572ada2c1457082450232009a005c04702d607041cc9341057a0fec02c800d0146002c64486b10d722cdc1d7808d02c5002e02383fb003e05ac1cc84d30382028c59682f3057a0164036800d011e0c8c5a7815904020e5c21183e90e3a249427687050dea1c0c3ab834506863a0c16085650cae2c1435a809516862d241228b4702ae002a051c2bd03820e6420f40598732087a023c04703020542023c857001b00349018028801b06040238093001a05dc01e811903fa0164069807906ae55b409b954b06320c8419a86f5072606341438051048a0fec5bb405980b201f60c0807880b3480c014800d060e01645db805080b3480c0148047012609140068307000e569442087ef2bb64e9401891e10109011e0068007235e523c146828f00a200a403c830700b2011c00391af051e523c53e81b080b3034c0594047965a0ff4022400d82fa0172005c0010016009c006937110460ebc0234001803e054406080070002016404880a304661f4c0bd8169019a122c29b93172c523244925825d03f604cc068807c8147028c00f816d02a1028e051814f018200042a080e701864edc04a40a38182001c73180cd0fa6133c000809109da17cc04185a102121a547c8813512a5007e00f80c0805b14f4a1a401f805a001c00080a3003a007c0a7801d0002001c05283fb0a7e14d404b87f90dbe133c1718059024a4dc404180c3263e044409880b6814b001c063810481471f4c29e80cc810702441d6402d805a150400080c080a74fe4066402d818204d400381c11cc603343e9839903fa000409380c7014600b4029808301ce0c1c59683fb0209028e0038e63019a1f4c000853f0a6a028c0929370814700042db8399000e031c73180cd0fa6133c0fe852505221b143098a5d029d000e00182888143000c6934093800639f2042c0031fcd01e60018fd480cf000c7cd405f80063c1a02ec0031f0901560018ff480a3000c7e6404580063ff201ec0031f5d00c60018fdc8057000c7fc402980063f02011c0031a5100860018d248003001c06381050042001c73180cd0fa6024400082e3069900860118007018e00ac0a580990ff21b7c05b84030002016406185e9078d000600380c70056052c73180070122000409a8369019900060118001018602dc107816d0129000601180211cc6001c063802b02a2000420f829117de033404c87f3236e030c8a0801d012a07bc0b380e7092a050c21c8bec8047053c010c01f003a001c0638105000e09043e9823302a2031c015814b07f65adc0b5802101ce025406183070706078c8a0402180b2024401682df00dd007eb5580078006001a00bc0031ff5002625884af031d000e0108003002e00c40148009003e008c0228e671eba119c47089090fce226c24794a508763dc411e8525037e00f2022d5330047005c02a401f802e000c0a78017003e0af4113800927ce12442728ed10d92007c0018f2d1eba3dc426f80228013002400180171ed100c600b800900063da400b80031c32053a014c0170145008e0288022802f00a400f802100be005c018805d02a20304b1b93e703d6007200bc05f005205f400f80b9198e56ec0bb8017228e3b5c1eb9637008a457c042910080bf00a40be801f00be02e466395bb02ee005c8658ed72af625c202fc021006200a402e80c127ce01fc02884df003e0af411a81f302d603b404a405d805205f401080e7024a04d4004815b00fe062c0454031801e))) (q (ReplayFast.packedGroup 6 0x50d4a9a86130256014c133803e8017000c00680348013000c02f400780c200d2002c047233242147aa800f207d000601e800300be002402e8099000600240008035019a00cc264804d005e1fec02d8447258e184c6ea80368007000c2fe85ff00c6000c2fe85ff0086052c00185fd00160144af080cd0bc6015c0178119012e09643fc80650dbe38a2001c00300461b54092400380461b540058051004a00ec00185a70b46169401182b900720044af080cd012e1fcc3fb91b7128e005c0bc81990082001c002801d04b201ec9ef8080802f002c02880030076169c0a88183002e039c09180948007008c15c8039099e000c0128023057200e4267800300560084018853d019a008c0058051057200e426780030056007c01080310a4a025c3fb889f260e01fa018c01f0016014401180252bc20aec0668111012e1fdc4a3950700fd00862678023057200e401584d5003e000c00580510a9a00842dd86b30d725784066809d0fe6229c0128b15163210e4a41807e804b00f40314021899e008c15c80390056007c00885350aca00c41a2834902160092008c0230572133c00885a10be6008401c400b809e002a028c0230daa053a00ec02f00aa00740284023809e02dc09a802280c700040a54061891e005202fc00d006a02e202ec001025d0106036804080b7122c03a403d835e01d2019c03300e900e62548038804b009401e405992f200ba010c0211f21015e01d80e680ab00ec07040538076037a028c03b00d10136000811e80970034017402980520064017403b8076010c03f4045806a0332021c04b008500ee0229407007501160668035001600ee0a78173029600ec0178053003b00049a9801c80770264017817327f2033401a805702960004233844d01a61fec3f987f7111a229c4a3889f23be541c983843d047a044429286130e3e0f2401d94db02a2011418183fb119a0eacad394832a621d7430283de8007016400140159b22000a008c083000500160028010800f000c003801480970014b378002808b032c00140358006001401a404397d2000a01ec0af000500c60308002805f0014082402b800e0b6a014c0052259009e00286dc804b0014159402189da000a00fc4eb0005006e27380028033000c24293ca8027001414a400f80064bec0c292730162452c03a8043053a007a002c0052d7e000c0099471053a006c0078095034e05e400240138006001400980191ca2007200cc01902b9004e00c8021001e004caf0809e8027000c00c807f085200840638075009657849fc8013022d008600c8005008e05240ae4019800a0af4012801b022a006424e842901ee488c02440198032001400d8115019a1224014401980fe0064001800f018e01d402580130129006600d8005022a03349fc80e6802f011c06140138f2e006a002c0051a8a052a002cd450042351415e8025000a005c061801325d6007405a8003018e01d400d809b0fee20447ab854b01cd005e6a28019002e054200ccd45003205fc073401980060624063807527be46dc41780b70bd2472a00bc11300350016001801b1a8a0af4012800f02ba025c3fd87f30fae46dc00c8013019a030c02d801703121f6c9ef86e508c6001407394ed0ac2009c00e826306fe4fbc0a8829d04fa581490285ed06da0b9a013c0030036016c0638075012e1fe436f87fb10820af430f89fd041246b439180711612072c2f484068033351401384c92756000c0638075003601fc0258429012e1fdc40889470fe6039c00c942f017a01cc23181ff00534b1c00e40278006006c6a280970fe646dcaf4847101864f7c56480e6804b1014035401380064f8400980cd0036005c003834d0005004e70686db0006006c06686d702ba004c02d84632a4a01fa00dc00310ba006c013814f005200740c08151004a0572014c177029d009e112814e804b000c010814b018e01d40f78383290a21544088f5702fa039a010c00f0129006e005814e801f05846a280210296003c36486d702ba01fc01280cd02d654d40a7861325d1003e010801b1a8a052c15e806b0046057403f8025019a05ac9fc9535029e0064309800f012d00960018d45018e01d40098467029e08940c0817d003a05440cf80e68047001c001834d015100860b680031a8a05449f08925030a05ac061814f003602743fc86df0346052a00dcd45016d006600180c700ea009c0a5401782ba01fc009c003018e474c03a400d90ae000a004c0030f1601d2003c0910007001c006801300061a6c003848f001215042fe84c3005e04e42798d6f0ea6005c00c82690cee2fe4012817f26ea03aa00cc139005e483c9088835003605fc08385a30099005e34d80090a82001c26184e502fe46e43c783590089004e003848f001215042fe84c3080a004c2728e79000605fc8dc801702720d6403b878e80270154004800702ce004c001845700a200f4022820f00cd004e0318008801f1fec3fc85df0dbe085a004c0091cc6000a004c009007a001c006c0130005002602e80070bfa48ac0018009000e00c4007800d00be05ac0c0928309aa109c015805500ce128403c400d80aa00ac028800d0d9a0112006cd230142014404b802b0ff21b7c3fd907300da01142f484032d1206cc0ea82cf0452046c92188452d06093a004c0310032014400381c1001a) (q (ReplayFast.packedGroup 2 0x2001c0030089000600680030002009c02c805f005a004c58e40018006000400280190012029c0958121028a02643fd85df0d1e0122002c0050006001c00090e8800b0014000816121990016000804b0006433407981730bfe006cb3a80150d92118c02f80048003000400580290012003406684c90a7a) (ReplayFast.packedGroup 0 0x680030992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41011 : (runProg 6 (evenMask 217) (s41011,get4 s41011 0) p41011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h55 h72 h78 h85 h108 h110 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41011 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7178,(R u1 Z9 1)⟩,⟨Z887,(R Z4362 u22 22),Z887,Z887⟩,⟨Z1625,(R Z5471 u22 22),Z1625,Z1625⟩,⟨(R u110 Z2476 110),(R (R Z6562 u55 55) u119 119),(R u110 Z2476 110),(R u110 Z2476 110)⟩⟩,⟨⟨Z181,Z3589,Z7359,Z181⟩,⟨Z1134,Z4614,Z1134,Z1134⟩,⟨(R u116 Z1854 116),Z5852,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2696 116),Z6749,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3787,(R (R Z7529 u55 55) u119 119),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4786 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6100 u128 128),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2938 121),Z6893,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u110 (R u78 Z717 78) 110),(R (R Z4034 u8 8) u72 72),(R Z7790 u128 128),(R u110 (R u78 Z717 78) 110)⟩,⟨Z1450,(R Z4956 u22 22),Z1450,Z1450⟩,⟨(R u108 Z2266 108),Z6311,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u110 Z3192 110),Z7048,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,Z7207,(R u65 Z29 65)⟩,⟨Z933,Z4434,Z933,Z933⟩,⟨(R Z1657 u128 128),Z5529,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2561,(R (R Z6596 u55 55) u119 119),Z2561,Z2561⟩⟩,⟨⟨Z300,Z3637,(R (R (R Z7397 u55 55) u119 119) u128 128),Z300⟩,⟨(R u21 Z1151 21),Z4662,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5986,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2774 u38 38),(R Z6778 u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z587 u44 44),Z3840,Z7633,(R Z587 u44 44)⟩,⟨Z1358,(R (R Z4813 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u121 Z2106 121),Z6158,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z6934,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z755,Z4096,Z755,Z755⟩,⟨Z1513,(R Z5317 u22 22),Z1513,Z1513⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6354,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3265,Z7070,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z7257,Z87⟩,⟨Z995,Z4512,Z995,Z995⟩,⟨Z1752,Z5610,Z1752,Z1752⟩,⟨(R u116 Z2583 116),(R (R Z6684 u55 55) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3690,(R (R Z7442 u55 55) u119 119),(R u1 Z417 1)⟩,⟨Z1208,Z4710,Z1208,Z1208⟩,⟨(R u101 Z1932 101),(R Z6028 u128 128),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2802,Z6821,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z610 108),Z3883,(R Z7686 u128 128),(R u108 Z610 108)⟩,⟨(R u91 Z1385 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6222,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6977,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4262,Z777,Z777⟩,⟨Z1541,Z5370,Z1541,Z1541⟩,⟨Z2386,(R (R Z6395 u55 55) u119 119),Z2386,Z2386⟩,⟨Z3281,(R (R Z7093 u55 55) u119 119),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R (R Z7305 u55 55) u119 119),(R u65 Z125 65)⟩,⟨Z1027,Z4556,Z1027,Z1027⟩,⟨Z1817,Z5737,Z1817,Z1817⟩,⟨(R u116 Z2680 116),Z6722,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z3724,Z7480,(R (R Z484 u2 2) u14 14)⟩,⟨Z1242,(R (R Z4740 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u37 Z1973 37),Z6065,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2916 57),(R (R Z6854 u55 55) u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u110 (R u78 Z701 78) 110),(R (R Z4004 u8 8) u72 72),(R Z7740 u128 128),(R u110 (R u78 Z701 78) 110)⟩,⟨(R u27 Z1402 27),(R (R Z4879 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2205 108),Z6282,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3124 57),Z7013,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4316 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u91 Z1580 91),(R Z5441 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2434,(R Z6490 u128 128),Z2434,Z2434⟩,⟨Z3341,Z7137,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R Z7187 u128 128),(R u1 Z17 1)⟩,⟨(R (R Z908 u2 2) u22 22),Z4380,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1629,(R Z5493 u22 22),Z1629,Z1629⟩,⟨(R u57 Z2497 57),Z6569,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z191,Z3601,Z7365,Z191⟩,⟨Z1138,Z4626,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5870,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2700,Z6756,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3810,(R (R Z7537 u55 55) u119 119),(R u91 Z555 91)⟩,⟨Z1329,(R (R Z4795 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2060 u72 72),Z6110,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2943 121),(R Z6900 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,(R (R Z4042 u8 8) u72 72),Z7809,Z728⟩,⟨(R u21 Z1461 21),Z4978,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2270 108),Z6318,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3202,Z7053,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,Z7229,(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4456,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5537,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2565 u52 52),Z6612,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3644,Z7408,(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z4670,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1892 101),Z5994,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6785,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z591 u44 44),Z3859,Z7647,(R Z591 u44 44)⟩,⟨(R u27 Z1367 27),(R (R Z4822 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2137,(R (R Z6164 u55 55) u119 119),Z2137,Z2137⟩,⟨(R u121 Z2975 121),Z6938,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,⟨(R (R Z1525 u14 14) u22 22),Z5329,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u101 Z2313 101),Z6363,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3269,Z7074,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R Z7264 u128 128),(R u1 Z91 1)⟩,⟨Z1006,Z4526,Z1006,Z1006⟩,⟨Z1762,Z5662,Z1762,Z1762⟩,⟨Z2592,(R Z6705 u128 128),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z437 65),Z3696,Z7450,(R u65 Z437 65)⟩,⟨(R Z1223 u22 22),Z4718,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6038,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2859,Z6829,Z2859,Z2859⟩⟩,⟨⟨Z634,(R (R Z3976 u8 8) u72 72),Z7700,Z634⟩,⟨(R u91 Z1390 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2160 110),(R (R Z6226 u55 55) u119 119),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3052,Z6983,Z3052,Z3052⟩⟩,⟨⟨Z796,Z4278,Z796,Z796⟩,⟨(R u78 Z1545 78),Z5416,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2401,(R Z6400 u128 128),Z2401,Z2401⟩,⟨Z3288,Z7113,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,Z7312,(R u65 Z130 65)⟩,⟨(R u116 Z1031 116),Z4572,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1825,Z5749,Z1825,Z1825⟩,⟨(R u116 Z2684 116),(R Z6730 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u78 Z504 78),Z3754,(R (R (R Z7488 u55 55) u119 119) u128 128),(R u78 Z504 78)⟩,⟨(R Z1250 u72 72),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1995 101),Z6070,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2925 57),(R Z6862 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4010 u8 8) u72 72),Z7760,(R u78 Z705 78)⟩,⟨(R u91 Z1421 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2252 108),(R Z6290 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3138 121),(R (R Z7029 u55 55) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4328 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R Z5452 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2445,Z6496,Z2445,Z2445⟩,⟨Z3352,(R Z7144 u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7192,(R u65 Z21 65)⟩,⟨Z914,Z4404,Z914,Z914⟩,⟨Z1640,(R Z5506 u22 22),Z1640,Z1640⟩,⟨Z2537,Z6582,Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3613,Z7374,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1142 u85 85),Z4640,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1862 108),Z5943,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6764,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z565,Z3816,(R (R Z7544 u55 55) u119 119),Z565⟩,⟨Z1347,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1347,Z1347⟩,⟨(R u57 Z2067 57),Z6133,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),Z6914,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z733,Z4060,(R Z7816 u128 128),Z733⟩,⟨(R Z1494 u85 85),(R Z5210 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2274 108),Z6340,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3211,Z7058,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,Z7238,(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4472,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5550,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2571 116),(R (R Z6622 u55 55) u119 119),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3658,Z7425,(R Z348 u72 72)⟩,⟨(R Z1195 u85 85),Z4680,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1896 101),Z6010,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,Z6796,Z2788,Z2788⟩⟩,⟨⟨(R u108 Z598 108),Z3863,Z7655,(R u108 Z598 108)⟩,⟨(R u27 Z1377 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2141 u44 44),Z6189,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2980 121),Z6949,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4220,Z768,Z768⟩,⟨(R u78 Z1529 78),Z5339,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u110 (R u78 Z2365 78) 110),Z6369,(R u110 (R u78 Z2365 78) 110),(R u110 (R u78 Z2365 78) 110)⟩,⟨Z3273,(R Z7081 u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,Z7284,(R u1 Z101 1)⟩,⟨(R Z1014 u52 52),Z4538,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1786,Z5714,Z1786,Z1786⟩,⟨(R (R Z2619 u52 52) u55 55),(R (R (R Z6709 u55 55) u119 119) u128 128),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨Z455,Z3712,Z7456,Z455⟩,⟨Z1228,Z4728,Z1228,Z1228⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6046,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2879,Z6839,Z2879,Z2879⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R (R Z3988 u8 8) u72 72),(R (R Z7710 u55 55) u119 119),(R (R Z642 u5 5) u14 14)⟩,⟨Z1394,(R (R Z4858 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2193 u44 44),Z6245,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6998,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4288,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u27 Z1554 27),(R Z5428 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2414,Z6458,Z2414,Z2414⟩,⟨Z3322,Z7119,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3570,Z7335,Z161⟩,⟨(R u116 Z1035 116),Z4588,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1846 108),Z5768,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2688 116),Z6737,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R (R Z7510 u55 55) u119 119),(R u27 Z518 27)⟩,⟨Z1254,(R (R Z4773 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2011,Z6092,Z2011,Z2011⟩,⟨(R u57 Z2929 57),(R (R Z6881 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4018 u8 8) u72 72),(R Z7767 u128 128),(R u78 Z709 78)⟩,⟨(R u91 Z1425 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2256 108),Z6295,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3150 121),(R (R (R Z7036 u55 55) u119 119) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4338 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1597 91),(R Z5457 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z6525 u55 55) u119 119),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3359,(R Z7151 u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R Z7200 u55 55) u119 119),(R u65 Z25 65)⟩,⟨Z927,Z4420,Z927,Z927⟩,⟨Z1653,Z5510,Z1653,Z1653⟩,⟨Z2551,Z6592,Z2551,Z2551⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3620,(R (R Z7390 u55 55) u119 119),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1146 u85 85),Z4652,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1879 37),Z5962,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6770,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z576,Z3830,(R Z7560 u128 128),Z576⟩,⟨Z1354,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1354,Z1354⟩,⟨(R u57 Z2080 57),Z6138,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2951 57),Z6921,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z742,Z4080,(R (R (R Z7848 u55 55) u119 119) u128 128),Z742⟩,⟨Z1500,(R Z5221 u22 22),Z1500,Z1500⟩,⟨(R u37 Z2291 37),(R (R Z6344 u55 55) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7065,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,Z7249,(R u65 Z68 65)⟩,⟨(R u91 Z980 91),Z4492,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,Z5585,Z1726,Z1726⟩,⟨(R u116 Z2579 116),(R Z6628 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z406,Z3666,(R (R Z7432 u55 55) u119 119),Z406⟩,⟨(R Z1199 u119 119),Z4696,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1901 101),(R (R Z6022 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,(R (R Z6804 u55 55) u119 119),Z2794,Z2794⟩⟩,⟨⟨(R u108 Z606 108),Z3873,(R (R Z7665 u55 55) u119 119),(R u108 Z606 108)⟩,⟨(R u91 Z1381 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z6198,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6957 u55 55) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z773,Z4240,Z773,Z773⟩,⟨Z1537,Z5350,Z1537,Z1537⟩,⟨(R u110 (R u78 Z2375 78) 110),Z6382,(R u110 (R u78 Z2375 78) 110),(R u110 (R u78 Z2375 78) 110)⟩,⟨Z3277,Z7086,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R Z7291 u128 128),(R u65 Z115 65)⟩,⟨Z1021,Z4546,Z1021,Z1021⟩,⟨Z1812,Z5728,Z1812,Z1812⟩,⟨(R u116 Z2674 116),Z6713,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z469,Z3718,Z7463,Z469⟩,⟨Z1234,(R (R Z4735 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1960 37),Z6057,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2901,(R Z6847 u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z647 78),(R (R Z3996 u8 8) u72 72),Z7733,(R u78 Z647 78)⟩,⟨(R u27 Z1398 27),(R (R Z4864 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2198 108),Z6261,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3106 57),Z7004,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u78 Z806 78),Z4300,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u27 Z1565 27),(R Z5433 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,Z6474,Z2430,Z2430⟩,⟨Z3327,Z7132,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3577,Z7344,(R Z165 u2 2)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4600,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u116 Z1850 116),Z5848,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2692 116),Z6743,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3782,Z7522,(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4780 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2032 u38 38),(R (R Z6096 u55 55) u119 119),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2933 121),Z6887,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R (R Z4026 u8 8) u72 72),(R (R Z7774 u55 55) u119 119),(R u110 (R u78 Z713 78) 110)⟩,⟨(R u91 Z1429 91),Z4946,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2261 108),Z6306,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3167,Z7042,Z3167,Z3167⟩⟩,⟨⟨(R u65 Z866 65),(R Z4354 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1618,(R Z5466 u22 22),Z1618,Z1618⟩,⟨(R u108 Z2466 108),Z6538,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3376,(R (R Z7170 u55 55) u119 119),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3385,Z7180,(R u1 Z10 1)⟩,⟨Z898,(R Z4364 u22 22),Z898,Z898⟩,⟨Z1626,(R Z5472 u22 22),Z1626,Z1626⟩,⟨(R u108 Z2479 108),(R (R Z6563 u55 55) u119 119),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3593,(R (R Z7360 u55 55) u119 119),(R Z188 u72 72)⟩,⟨Z1135,Z4616,Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z5861,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2697 116),Z6753,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3789,Z7531,(R u91 Z546 91)⟩,⟨Z1307,(R (R Z4787 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2054,Z6102,Z2054,Z2054⟩,⟨(R u121 Z2939 121),Z6896,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z718 78),(R (R Z4036 u8 8) u72 72),(R (R Z7794 u55 55) u119 119),(R u78 Z718 78)⟩,⟨(R u21 Z1455 21),(R Z4964 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2267 108),Z6312,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3193,Z7050,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,Z7212,(R u65 Z30 65)⟩,⟨Z934,Z4436,Z934,Z934⟩,⟨(R Z1658 u128 128),Z5530,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2562 u52 52),(R Z6598 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3639,Z7401,(R (R Z321 u5 5) u8 8)⟩,⟨Z1154,Z4664,Z1154,Z1154⟩,⟨(R u101 Z1889 101),Z5990,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6779,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z588 u44 44),Z3841,(R (R Z7641 u55 55) u119 119),(R Z588 u44 44)⟩,⟨(R u27 Z1362 27),(R (R Z4814 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2112,(R (R Z6161 u55 55) u119 119),Z2112,Z2112⟩,⟨(R u57 Z2956 57),Z6935,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z757,Z4100,Z757,Z757⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5320 u22 22),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6358,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3266,Z7071,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7260,Z88⟩,⟨Z1000,Z4516,Z1000,Z1000⟩,⟨Z1759,Z5634,Z1759,Z1759⟩,⟨Z2584,(R (R Z6701 u55 55) u119 119),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z424 1),Z3691,Z7444,(R u1 Z424 1)⟩,⟨Z1210,Z4712,Z1210,Z1210⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6030,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2803,Z6824,Z2803,Z2803⟩⟩,⟨⟨(R u108 Z611 108),Z3888,(R (R (R Z7687 u55 55) u119 119) u128 128),(R u108 Z611 108)⟩,⟨(R u91 Z1387 91),(R (R Z4851 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2157 108),Z6223,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6979,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4264,Z783,Z783⟩,⟨(R u78 Z1542 78),Z5371,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2388,(R Z6397 u128 128),Z2388,Z2388⟩,⟨Z3282,(R Z7094 u128 128),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,Z7308,(R u65 Z126 65)⟩,⟨(R u116 Z1028 116),Z4560,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R u116 Z2681 116),Z6723,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z485 u2 2) u14 14),Z3739,(R (R Z7481 u55 55) u119 119),(R (R Z485 u2 2) u14 14)⟩,⟨Z1245,(R (R Z4741 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u101 Z1985 101),Z6066,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2917 57),(R Z6855 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4006 u8 8) u72 72),Z7745,(R u78 Z702 78)⟩,⟨(R u27 Z1403 27),(R (R Z4885 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2207,(R (R Z6285 u55 55) u119 119),Z2207,Z2207⟩,⟨(R u121 Z3132 121),(R (R Z7014 u55 55) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4320 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u91 Z1584 91),(R Z5443 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2435,Z6493,Z2435,Z2435⟩,⟨Z3343,Z7140,Z3343,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3401,Z7188,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R Z909 u2 2) u22 22),Z4382,(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨Z1631,(R Z5500 u22 22),Z1631,Z1631⟩,⟨(R u121 Z2516 121),Z6570,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3602,Z7367,(R Z192 u72 72)⟩,⟨Z1139,Z4628,Z1139,Z1139⟩,⟨(R u108 Z1859 108),Z5871,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2706 37),Z6761,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3811,(R Z7538 u128 128),(R u91 Z557 91)⟩,⟨Z1330,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1330,Z1330⟩,⟨(R Z2061 u72 72),Z6114,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2944 121),Z6906,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z729,(R (R Z4044 u8 8) u72 72),(R (R Z7810 u55 55) u119 119),Z729⟩,⟨(R u21 Z1462 21),Z5008,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u108 Z2271 108),Z6337,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u110 Z3203 110),Z7054,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3447,Z7230,(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5540,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2567 u52 52),Z6618,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3645,(R (R Z7409 u55 55) u119 119),(R Z326 u5 5)⟩,⟨(R Z1173 u55 55),Z4672,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1893 101),Z5996,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2781,Z6790,Z2781,Z2781⟩⟩,⟨⟨Z593,Z3860,Z7649,Z593⟩,⟨(R u27 Z1368 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6166 u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),Z6943,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,⟨(R (R Z1526 u14 14) u22 22),Z5333,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u101 Z2316 101),Z6364,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3270,Z7077,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7269,(R u1 Z92 1)⟩,⟨(R Z1011 u52 52),Z4528,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1763,Z5708,Z1763,Z1763⟩,⟨Z2594,(R Z6706 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z441 65),Z3707,(R (R Z7451 u55 55) u119 119),(R u65 Z441 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4720,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1937 101),Z6041,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2873,Z6830,Z2873,Z2873⟩⟩,⟨⟨Z637,(R (R Z3982 u8 8) u72 72),Z7702,Z637⟩,⟨(R u91 Z1391 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2161 110),(R Z6230 u128 128),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z6990 u55 55) u119 119),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4280,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u78 Z1546 78),(R Z5418 u22 22),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R (R Z7318 u55 55) u119 119),Z139⟩,⟨Z1032,Z4576,Z1032,Z1032⟩,⟨Z1831,Z5750,Z1831,Z1831⟩,⟨(R u116 Z2685 116),Z6732,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z509,Z3756,Z7502,Z509⟩,⟨(R Z1251 u72 72),(R (R Z4770 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1997 101),Z6072,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2926 57),Z6875,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u110 (R u78 Z706 78) 110),(R (R Z4012 u8 8) u72 72),(R (R Z7761 u55 55) u119 119),(R u110 (R u78 Z706 78) 110)⟩,⟨(R u91 Z1422 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),(R Z6292 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3142 121),(R Z7030 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z830,(R Z4332 u22 22),Z830,Z830⟩,⟨(R u91 Z1591 91),(R Z5453 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2455,Z6498,Z2455,Z2455⟩,⟨Z3353,Z7147,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7193,(R u65 Z22 65)⟩,⟨Z920,Z4408,Z920,Z920⟩,⟨Z1643,(R Z5507 u22 22),Z1643,Z1643⟩,⟨Z2541,Z6589,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3614,(R (R Z7375 u55 55) u119 119),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1143 u85 85),Z4642,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1863 116),Z5954,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6767,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z566,Z3817,(R Z7545 u128 128),Z566⟩,⟨Z1350,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1350,Z1350⟩,⟨(R u57 Z2070 57),Z6134,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2948 57),(R (R Z6915 u55 55) u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z735,(R Z4064 u22 22),(R (R (R Z7817 u55 55) u119 119) u128 128),Z735⟩,⟨(R Z1495 u85 85),(R Z5212 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2275 108),(R (R Z6341 u55 55) u119 119),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3221,Z7059,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,Z7239,(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z4476,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5578,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2573,(R (R Z6623 u55 55) u119 119),Z2573,Z2573⟩⟩,⟨⟨(R Z349 u72 72),Z3661,Z7426,(R Z349 u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4684,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1897 101),Z6018,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2790,Z6797,Z2790,Z2790⟩⟩,⟨⟨(R u108 Z600 108),Z3864,Z7657,(R u108 Z600 108)⟩,⟨(R u91 Z1378 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6190,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2981 121),Z6950,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4228,Z770,Z770⟩,⟨Z1530,Z5340,Z1530,Z1530⟩,⟨(R u110 (R u78 Z2368 78) 110),Z6370,(R u110 (R u78 Z2368 78) 110),(R u110 (R u78 Z2368 78) 110)⟩,⟨Z3274,Z7083,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3519,(R (R Z7285 u55 55) u119 119),(R u1 Z103 1)⟩,⟨(R Z1015 u52 52),Z4540,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1787,Z5718,Z1787,Z1787⟩,⟨(R u116 Z2623 116),(R (R (R Z6710 u55 55) u119 119) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z459,Z3713,Z7458,Z459⟩,⟨Z1229,Z4730,Z1229,Z1229⟩,⟨(R u101 Z1941 101),Z6047,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2881 u52 52) u55 55),Z6843,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z7725 u55 55) u119 119),(R (R Z643 u5 5) u14 14)⟩,⟨(R u27 Z1395 27),(R (R Z4860 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),Z6246,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6999 u55 55) u119 119),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z802 u8 8),Z4292,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1558 27),(R Z5430 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2418,Z6460,Z2418,Z2418⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3572,Z7338,(R (R Z162 u2 2) u8 8)⟩,⟨Z1036,Z4592,Z1036,Z1036⟩,⟨(R u116 Z1847 116),Z5815,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2689 116),Z6738,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u27 Z520 27),Z3775,Z7512,(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4774 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2016,(R (R Z6093 u55 55) u119 119),Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R Z6882 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R Z4020 u8 8) u72 72),(R (R (R Z7768 u55 55) u119 119) u128 128),(R u110 (R u78 Z710 78) 110)⟩,⟨(R u91 Z1426 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2257 108),Z6301,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3155,Z7037,Z3155,Z3155⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4342 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1598 91),(R Z5461 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R Z6526 u55 55) u119 119),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3372,Z7164,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R Z7201 u128 128),(R u65 Z26 65)⟩,⟨Z930,Z4424,Z930,Z930⟩,⟨(R Z1654 u128 128),Z5518,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2558,(R (R Z6593 u55 55) u119 119),Z2558,Z2558⟩⟩,⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),Z3632,(R Z7391 u128 128),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1147,Z4656,Z1147,Z1147⟩,⟨(R u37 Z1880 37),Z5966,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6771,Z2753,Z2753⟩⟩,⟨⟨Z577,Z3833,(R (R Z7564 u55 55) u119 119),Z577⟩,⟨Z1355,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1355,Z1355⟩,⟨(R u57 Z2083 57),Z6140,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2952 57),Z6923,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,Z4082,(R (R (R Z7852 u55 55) u119 119) u128 128),Z747⟩,⟨Z1501,Z5235,Z1501,Z1501⟩,⟨(R u37 Z2294 37),(R Z6346 u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7066 u55 55) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7254,(R u65 Z69 65)⟩,⟨Z985,Z4500,Z985,Z985⟩,⟨(R (R Z1734 u2 2) u38 38),Z5601,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u116 Z2580 116),Z6678,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3668,Z7434,(R u1 Z408 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4700,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1902 101),(R (R Z6023 u55 55) u119 119),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,(R Z6805 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z3874,Z7679,(R u108 Z607 108)⟩,⟨(R u91 Z1382 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2148 110),Z6202,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6958 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z774,Z4252,Z774,Z774⟩,⟨(R u78 Z1538 78),Z5352,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u110 Z2376 110),Z6390,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3278,Z7087,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R (R (R Z7292 u55 55) u119 119) u128 128),(R u65 Z116 65)⟩,⟨(R u116 Z1022 116),Z4548,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z5734,Z1813,Z1813⟩,⟨(R u116 Z2675 116),Z6716,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z475,Z3719,Z7465,Z475⟩,⟨Z1236,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1236,Z1236⟩,⟨(R u37 Z1962 37),Z6058,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u116 Z2904 116),Z6848,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z670,(R (R Z3998 u8 8) u72 72),Z7736,Z670⟩,⟨(R u27 Z1399 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2200 108),Z6262,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3111 57),Z7006,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z809,Z4304,Z809,Z809⟩,⟨(R u27 Z1570 27),(R Z5436 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2431,(R (R Z6485 u55 55) u119 119),Z2431,Z2431⟩,⟨Z3331,Z7134,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3578,(R (R Z7351 u55 55) u119 119),(R (R Z167 u2 2) u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4604,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1851,Z5849,Z1851,Z1851⟩,⟨(R u116 Z2693 116),Z6745,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3783,Z7523,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4782 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6097 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z6889,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4028 u8 8) u72 72),(R Z7775 u128 128),(R u78 Z714 78)⟩,⟨Z1446,(R Z4953 u22 22),Z1446,Z1446⟩,⟨(R u108 Z2262 108),Z6307,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3173,Z7043,Z3173,Z3173⟩⟩,⟨⟨(R Z878 u85 85),(R Z4356 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1620,(R Z5467 u22 22),Z1620,Z1620⟩,⟨(R u108 Z2468 108),Z6550,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3378,(R Z7171 u128 128),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3386,Z7185,(R u1 Z15 1)⟩,⟨(R (R Z904 u2 2) u22 22),(R Z4366 u22 22),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨Z1627,(R Z5490 u22 22),Z1627,Z1627⟩,⟨(R u57 Z2490 57),(R (R Z6564 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z189 u72 72),Z3598,(R Z7361 u128 128),(R Z189 u72 72)⟩,⟨Z1136,Z4620,Z1136,Z1136⟩,⟨(R u116 Z1856 116),Z5867,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2698 116),Z6754,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3791,Z7534,(R u91 Z550 91)⟩,⟨Z1319,(R (R Z4788 u8 8) u72 72),Z1319,Z1319⟩,⟨Z2058,Z6105,Z2058,Z2058⟩,⟨(R u121 Z2940 121),Z6898,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,(R (R Z4038 u8 8) u72 72),(R Z7795 u128 128),Z724⟩,⟨(R u21 Z1456 21),Z4968,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2268 108),Z6314,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u110 Z3194 110),(R (R Z7051 u55 55) u119 119),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,(R (R Z7213 u55 55) u119 119),(R u65 Z31 65)⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨Z1659,Z5532,Z1659,Z1659⟩,⟨(R Z2563 u52 52),(R Z6600 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3641,Z7402,(R (R Z322 u5 5) u8 8)⟩,⟨Z1156,Z4666,Z1156,Z1156⟩,⟨(R u101 Z1890 101),Z5992,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6782,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z589 u44 44),Z3854,Z7643,(R Z589 u44 44)⟩,⟨(R u27 Z1364 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2117,(R (R Z6162 u55 55) u119 119),Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z6936,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,Z4106,Z758,Z758⟩,⟨(R Z1522 u22 22),(R Z5326 u22 22),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6361,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3267,Z7072,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3508,Z7262,(R u1 Z89 1)⟩,⟨Z1001,Z4520,Z1001,Z1001⟩,⟨Z1760,Z5656,Z1760,Z1760⟩,⟨Z2585,(R (R Z6702 u55 55) u119 119),Z2585,Z2585⟩⟩,⟨⟨Z429,Z3692,Z7445,Z429⟩,⟨Z1219,Z4714,Z1219,Z1219⟩,⟨(R u101 Z1934 101),Z6032,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2804,Z6826,Z2804,Z2804⟩⟩,⟨⟨Z612,Z3891,Z7688,Z612⟩,⟨(R u91 Z1388 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2158 108),Z6224,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6980 u55 55) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4272,Z784,Z784⟩,⟨(R u78 Z1543 78),Z5372,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2389,(R Z6398 u128 128),Z2389,Z2389⟩,⟨Z3283,Z7108,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z7310,(R u65 Z127 65)⟩,⟨Z1029,Z4564,Z1029,Z1029⟩,⟨Z1819,Z5747,Z1819,Z1819⟩,⟨(R u116 Z2682 116),Z6728,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u78 Z492 78),Z3741,(R (R Z7486 u55 55) u119 119),(R u78 Z492 78)⟩,⟨(R Z1248 u72 72),(R (R Z4744 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1986 101),Z6067,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2918 57),Z6860,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4007 u8 8) u72 72),(R (R Z7746 u55 55) u119 119),(R u78 Z703 78)⟩,⟨(R u27 Z1404 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2222,(R (R Z6286 u55 55) u119 119),Z2222,Z2222⟩,⟨(R u121 Z3136 121),(R Z7015 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4324 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u91 Z1585 91),(R Z5444 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,Z6494,Z2443,Z2443⟩,⟨Z3347,Z7142,Z3347,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z7190,(R u65 Z19 65)⟩,⟨Z910,Z4384,Z910,Z910⟩,⟨Z1634,(R Z5502 u22 22),Z1634,Z1634⟩,⟨(R u121 Z2523 121),Z6571,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3603,(R (R Z7368 u55 55) u119 119),(R Z193 u72 72)⟩,⟨Z1140,Z4634,Z1140,Z1140⟩,⟨(R u116 Z1860 116),Z5872,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2708 37),(R (R Z6762 u55 55) u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3813,Z7541,(R u91 Z558 91)⟩,⟨Z1331,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1331,Z1331⟩,⟨(R Z2062 u72 72),Z6126,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2945 121),Z6908,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z731,(R (R Z4046 u8 8) u72 72),(R Z7811 u128 128),Z731⟩,⟨(R u21 Z1467 21),(R Z5208 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2272 108),Z6338,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u110 Z3204 110),Z7056,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7235,(R u65 Z62 65)⟩,⟨(R u27 Z947 27),Z4464,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5544,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2568 116),Z6620,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z346,Z3652,(R Z7410 u128 128),Z346⟩,⟨Z1180,Z4676,Z1180,Z1180⟩,⟨(R u101 Z1894 101),Z5998,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2783,(R (R Z6791 u55 55) u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u108 Z595 108),Z3861,(R (R Z7650 u55 55) u119 119),(R u108 Z595 108)⟩,⟨(R u27 Z1369 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6170,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z6944 u55 55) u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z764,Z4192,Z764,Z764⟩,⟨Z1527,Z5337,Z1527,Z1527⟩,⟨(R u101 Z2317 101),Z6366,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3271,Z7079,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3514,(R (R Z7270 u55 55) u119 119),(R u1 Z99 1)⟩,⟨(R Z1012 u52 52),Z4532,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z6707 u128 128),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R Z7452 u128 128),(R u65 Z447 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4724,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1938 101),Z6043,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2874,Z6834,Z2874,Z2874⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R (R Z3984 u8 8) u72 72),(R (R Z7703 u55 55) u119 119),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1392 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2170,Z6235,Z2170,Z2170⟩,⟨(R Z3074 u52 52),(R Z6991 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4282,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1548,(R Z5420 u22 22),Z1548,Z1548⟩,⟨Z2404,Z6454,Z2404,Z2404⟩,⟨Z3319,(R (R Z7116 u55 55) u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3568,Z7333,Z141⟩,⟨(R u116 Z1033 116),Z4580,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5751,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2686 116),Z6733,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z512,Z3760,Z7503,Z512⟩,⟨(R Z1252 u72 72),(R (R Z4771 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1999 101),Z6082,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2927 57),(R (R Z6876 u55 55) u119 119),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u110 (R u78 Z707 78) 110),(R (R Z4014 u8 8) u72 72),(R Z7762 u128 128),(R u110 (R u78 Z707 78) 110)⟩,⟨(R u91 Z1423 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2254 108),Z6293,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3144 121),(R (R Z7034 u55 55) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4334 u22 22),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1592 91),(R Z5454 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6514,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3355,Z7149,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,Z7194,(R u65 Z23 65)⟩,⟨Z921,Z4412,Z921,Z921⟩,⟨Z1646,(R Z5508 u22 22),Z1646,Z1646⟩,⟨Z2547,Z6590,Z2547,Z2547⟩⟩,⟨⟨Z247,Z3615,(R Z7376 u128 128),Z247⟩,⟨(R Z1144 u85 85),Z4644,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5958,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u101 Z2732 101),Z6768,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z567,Z3823,Z7558,Z567⟩,⟨Z1351,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1351,Z1351⟩,⟨(R u57 Z2074 57),Z6135,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2949 57),Z6918,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z738,Z4066,(R (R Z7846 u55 55) u119 119),Z738⟩,⟨Z1496,(R Z5216 u22 22),Z1496,Z1496⟩,⟨Z2276,(R (R Z6342 u55 55) u119 119),Z2276,Z2276⟩,⟨(R Z3233 u55 55),Z7060,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R (R Z7246 u55 55) u119 119),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),Z4480,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5579,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2574,(R (R Z6624 u55 55) u119 119),Z2574,Z2574⟩⟩,⟨⟨(R Z350 u72 72),Z3663,Z7429,(R Z350 u72 72)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4688,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1898 101),Z6020,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z6801,Z2792,Z2792⟩⟩,⟨⟨Z602,Z3866,(R (R Z7658 u55 55) u119 119),Z602⟩,⟨(R u91 Z1379 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6191,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2982 121),Z6954,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z771,Z4232,Z771,Z771⟩,⟨(R u78 Z1532 78),Z5341,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u110 (R u78 Z2371 78) 110),Z6371,(R u110 (R u78 Z2371 78) 110),(R u110 (R u78 Z2371 78) 110)⟩,⟨Z3275,Z7084,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,(R Z7286 u128 128),(R u1 Z104 1)⟩,⟨Z1016,Z4542,Z1016,Z1016⟩,⟨Z1788,Z5719,Z1788,Z1788⟩,⟨(R u116 Z2630 116),(R (R (R Z6711 u55 55) u119 119) u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z462,Z3715,(R (R Z7459 u55 55) u119 119),Z462⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨Z1958,Z6048,Z1958,Z1958⟩,⟨(R u116 Z2897 116),Z6845,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z644 u5 5),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7730 u55 55) u119 119),(R Z644 u5 5)⟩,⟨(R u27 Z1396 27),(R (R Z4861 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2195 u44 44),Z6254,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7000 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4296,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1559 27),(R Z5431 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z6462,Z2427,Z2427⟩,⟨Z3325,(R (R Z7126 u55 55) u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3574,(R (R Z7341 u55 55) u119 119),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4596,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1848,Z5836,Z1848,Z1848⟩,⟨(R u116 Z2690 116),Z6739,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3776,Z7513,(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4777 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2019,(R (R Z6094 u55 55) u119 119),Z2019,Z2019⟩,⟨(R u121 Z2931 121),(R (R (R Z6883 u55 55) u119 119) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z4022 u8 8) u72 72),Z7771,(R u78 Z711 78)⟩,⟨(R u91 Z1427 91),(R Z4922 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2259 108),Z6303,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,Z7038,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4344 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1606,(R Z5462 u22 22),Z1606,Z1606⟩,⟨(R u110 Z2463 110),Z6534,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3373,(R (R Z7165 u55 55) u119 119),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,Z7203,(R u65 Z27 65)⟩,⟨Z931,Z4428,Z931,Z931⟩,⟨(R Z1655 u128 128),Z5519,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2559,(R (R Z6594 u55 55) u119 119),Z2559,Z2559⟩⟩,⟨⟨(R (R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22) u38 38),Z3633,(R (R Z7395 u55 55) u119 119),(R (R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22) u38 38)⟩,⟨Z1148,Z4658,Z1148,Z1148⟩,⟨(R u37 Z1883 37),Z5970,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2754,Z6776,Z2754,Z2754⟩⟩,⟨⟨Z579,Z3835,(R Z7565 u128 128),Z579⟩,⟨Z1356,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1356,Z1356⟩,⟨(R u121 Z2093 121),Z6149,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R (R Z6930 u55 55) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z752,Z4084,Z752,Z752⟩,⟨Z1504,Z5261,Z1504,Z1504⟩,⟨(R u37 Z2296 37),(R Z6347 u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3260 u128 128),(R Z7067 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R (R Z7255 u55 55) u119 119),(R u65 Z70 65)⟩,⟨Z989,Z4504,Z989,Z989⟩,⟨(R (R Z1735 u2 2) u38 38),Z5605,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u116 Z2581 116),(R (R Z6681 u55 55) u119 119),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3670,Z7435,(R u1 Z411 1)⟩,⟨Z1201,Z4704,Z1201,Z1201⟩,⟨(R u101 Z1903 101),(R (R Z6024 u55 55) u119 119),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2800,Z6819,Z2800,Z2800⟩⟩,⟨⟨Z608,Z3875,(R (R Z7680 u55 55) u119 119),Z608⟩,⟨(R u91 Z1383 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6214,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6972,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z775,(R Z4256 u22 22),Z775,Z775⟩,⟨Z1539,Z5361,Z1539,Z1539⟩,⟨Z2382,(R (R Z6393 u55 55) u119 119),Z2382,Z2382⟩,⟨Z3279,Z7090,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7298,(R u65 Z117 65)⟩,⟨(R u116 Z1025 116),Z4550,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1814,Z5735,Z1814,Z1814⟩,⟨(R u116 Z2678 116),Z6717,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z480 u2 2) u14 14),Z3721,(R (R Z7466 u55 55) u119 119),(R (R Z480 u2 2) u14 14)⟩,⟨Z1238,(R (R Z4738 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u37 Z1969 37),Z6059,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2909 u119 119) u128 128),Z6851,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z3999 u8 8) u72 72),Z7738,(R u78 Z698 78)⟩,⟨(R u27 Z1400 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2201 108),Z6263,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3112 57),(R (R Z7007 u55 55) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4308,Z810,Z810⟩,⟨(R u27 Z1571 27),(R Z5437 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2432,(R (R Z6486 u55 55) u119 119),Z2432,Z2432⟩,⟨Z3337,(R (R Z7135 u55 55) u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z175,Z3579,Z7353,Z175⟩,⟨Z1132,Z4606,Z1132,Z1132⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5850,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2694 116),(R (R Z6746 u55 55) u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z534,Z3784,Z7526,Z534⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6098 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),Z6891,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R (R Z4030 u8 8) u72 72),Z7788,(R u110 (R u78 Z715 78) 110)⟩,⟨Z1447,(R Z4954 u22 22),Z1447,Z1447⟩,⟨(R u108 Z2263 108),Z6309,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3179 u46 46),Z7044,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z883,(R Z4358 u22 22),Z883,Z883⟩,⟨Z1621,(R Z5469 u22 22),Z1621,Z1621⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6558,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3380,(R (R (R Z7172 u55 55) u119 119) u128 128),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R (R Z7186 u55 55) u119 119),(R u1 Z16 1)⟩,⟨(R (R Z906 u2 2) u22 22),(R Z4368 u22 22),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨Z1628,(R Z5491 u22 22),Z1628,Z1628⟩,⟨(R u57 Z2493 57),(R Z6566 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z190 u72 72),Z3599,Z7362,(R Z190 u72 72)⟩,⟨Z1137,Z4624,Z1137,Z1137⟩,⟨Z1857,Z5869,Z1857,Z1857⟩,⟨(R u116 Z2699 116),Z6755,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3792,Z7536,(R u91 Z554 91)⟩,⟨Z1324,(R (R Z4789 u8 8) u72 72),Z1324,Z1324⟩,⟨(R Z2059 u72 72),Z6107,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2941 121),(R (R Z6899 u55 55) u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,(R (R Z4040 u8 8) u72 72),(R (R (R Z7796 u55 55) u119 119) u128 128),Z726⟩,⟨Z1457,Z4972,Z1457,Z1457⟩,⟨(R u108 Z2269 108),Z6317,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u110 Z3201 110),(R Z7052 u128 128),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,Z7228,(R u65 Z32 65)⟩,⟨Z936,Z4448,Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5535,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2564 u52 52),Z6610,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3642,Z7403,(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z4668,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1891 101),Z5993,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6784,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z590 u44 44),Z3858,Z7644,(R Z590 u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z4816 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2126,(R (R Z6163 u55 55) u119 119),Z2126,Z2126⟩,⟨(R u121 Z2974 121),Z6937,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z759,Z4108,Z759,Z759⟩,⟨(R (R Z1524 u14 14) u22 22),Z5327,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6362,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3268,Z7073,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3509,(R (R Z7263 u55 55) u119 119),(R u1 Z90 1)⟩,⟨Z1003,Z4524,Z1003,Z1003⟩,⟨Z1761,Z5660,Z1761,Z1761⟩,⟨Z2586,(R (R Z6704 u55 55) u119 119),Z2586,Z2586⟩⟩,⟨⟨(R u65 Z434 65),Z3694,Z7448,(R u65 Z434 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4716,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1935 101),Z6034,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2805,(R (R Z6827 u55 55) u119 119),Z2805,Z2805⟩⟩,⟨⟨Z618,(R (R Z3974 u8 8) u72 72),(R (R Z7695 u55 55) u119 119),Z618⟩,⟨(R u91 Z1389 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2159 108),(R (R Z6225 u55 55) u119 119),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6982,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,Z4276,Z787,Z787⟩,⟨Z1544,Z5375,Z1544,Z1544⟩,⟨Z2395,(R Z6399 u128 128),Z2395,Z2395⟩,⟨Z3284,Z7109,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,Z7311,(R u65 Z129 65)⟩,⟨(R u116 Z1030 116),Z4568,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1822,Z5748,Z1822,Z1822⟩,⟨(R u116 Z2683 116),(R (R Z6729 u55 55) u119 119),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u78 Z497 78),Z3750,(R Z7487 u128 128),(R u78 Z497 78)⟩,⟨Z1249,(R (R Z4768 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z1988 101),Z6068,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2921 57),(R (R Z6861 u55 55) u119 119),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u110 (R u78 Z704 78) 110),(R (R Z4008 u8 8) u72 72),(R Z7747 u128 128),(R u110 (R u78 Z704 78) 110)⟩,⟨Z1420,(R (R Z4888 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u108 Z2250 108),(R (R Z6288 u55 55) u119 119),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3137 121),Z7028,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z822,(R Z4326 u22 22),Z822,Z822⟩,⟨(R u91 Z1586 91),(R Z5447 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2444,Z6495,Z2444,Z2444⟩,⟨Z3351,(R (R Z7143 u55 55) u119 119),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7191,(R u65 Z20 65)⟩,⟨Z913,Z4396,Z913,Z913⟩,⟨Z1635,(R Z5505 u22 22),Z1635,Z1635⟩,⟨(R u121 Z2529 121),Z6572,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3604,(R Z7369 u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1141,Z4636,Z1141,Z1141⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5919,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6763 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z560,Z3814,Z7543,Z560⟩,⟨Z1344,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1344,Z1344⟩,⟨(R Z2063 u72 72),Z6130,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩,⟨⟨Z732,(R (R Z4048 u8 8) u72 72),(R (R Z7815 u55 55) u119 119),Z732⟩,⟨Z1470,(R Z5209 u22 22),Z1470,Z1470⟩,⟨(R u108 Z2273 108),Z6339,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3206 u128 128),Z7057,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R (R Z7236 u55 55) u119 119),(R u65 Z63 65)⟩,⟨(R u27 Z953 27),Z4468,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5547,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2570 116),(R (R Z6621 u55 55) u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3653,Z7424,(R Z347 u72 72)⟩,⟨Z1182,Z4678,Z1182,Z1182⟩,⟨(R u101 Z1895 101),Z6000,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,(R Z6792 u128 128),Z2784,Z2784⟩⟩,⟨⟨Z596,Z3862,Z7652,Z596⟩,⟨(R u27 Z1376 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6186,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),(R Z6945 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4212,Z765,Z765⟩,⟨Z1528,Z5338,Z1528,Z1528⟩,⟨(R u101 Z2320 101),Z6368,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3272,(R (R Z7080 u55 55) u119 119),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,(R Z7271 u128 128),(R u1 Z100 1)⟩,⟨(R Z1013 u52 52),Z4536,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1773,Z5713,Z1773,Z1773⟩,⟨(R Z2618 u52 52),(R Z6708 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3710,Z7453,(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4726,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6045,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2875,(R (R Z6837 u55 55) u119 119),Z2875,Z2875⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R (R Z3986 u8 8) u72 72),(R Z7704 u128 128),(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1393 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2188,Z6238,Z2188,Z2188⟩,⟨(R (R Z3076 u44 44) u52 52),Z6993,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z800 u14 14),Z4284,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1553,(R Z5424 u22 22),Z1553,Z1553⟩,⟨Z2406,Z6456,Z2406,Z2406⟩,⟨Z3321,Z7118,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z149,Z3569,Z7334,Z149⟩,⟨(R u116 Z1034 116),Z4584,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5752,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2687 116),Z6736,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3762,Z7507,(R u27 Z515 27)⟩,⟨(R Z1253 u72 72),(R (R Z4772 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2009 u119 119),Z6090,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u57 Z2928 57),(R Z6877 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4016 u8 8) u72 72),(R (R Z7766 u55 55) u119 119),(R u78 Z708 78)⟩,⟨(R u91 Z1424 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2255 108),Z6294,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3149 121),(R Z7035 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4336 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),(R Z5455 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2460 u44 44),Z6522,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3357,(R (R Z7150 u55 55) u119 119),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7199,(R u65 Z24 65)⟩,⟨Z925,Z4416,Z925,Z925⟩,⟨Z1649,Z5509,Z1649,Z1649⟩,⟨Z2548,Z6591,Z2548,Z2548⟩⟩,⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38),Z3616,Z7389,(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1145 u85 85),Z4648,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1878 37),Z5960,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2734 101),Z6769,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z570,Z3828,(R (R Z7559 u55 55) u119 119),Z570⟩,⟨Z1352,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1352,Z1352⟩,⟨(R u57 Z2076 57),Z6136,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2950 57),Z6920,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,Z4068,(R Z7847 u128 128),Z739⟩,⟨(R Z1498 u85 85),(R Z5217 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2290 37),(R (R Z6343 u55 55) u119 119),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3237 u55 55),Z7063,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3473,Z7248,(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z4488,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨(R u116 Z2578 116),(R Z6626 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z352,Z3665,Z7431,Z352⟩,⟨(R (R Z1198 u85 85) u119 119),Z4692,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1899 101),(R (R Z6021 u55 55) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2793,Z6803,Z2793,Z2793⟩⟩,⟨⟨Z605,Z3868,Z7664,Z605⟩,⟨(R u91 Z1380 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z6194,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2998,Z6956,Z2998,Z2998⟩⟩,⟨⟨Z772,Z4238,Z772,Z772⟩,⟨(R u78 Z1534 78),Z5342,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u110 (R u78 Z2374 78) 110),Z6372,(R u110 (R u78 Z2374 78) 110),(R u110 (R u78 Z2374 78) 110)⟩,⟨Z3276,Z7085,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z113,Z3522,(R (R Z7290 u55 55) u119 119),Z113⟩,⟨Z1018,Z4544,Z1018,Z1018⟩,⟨Z1789,Z5725,Z1789,Z1789⟩,⟨(R Z2646 u119 119),(R (R (R Z6712 u55 55) u119 119) u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z463,Z3716,(R Z7460 u128 128),Z463⟩,⟨Z1232,(R (R Z4734 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1959 37),Z6056,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u116 Z2898 116),(R (R Z6846 u55 55) u119 119),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u78 Z645 78),(R (R Z3994 u8 8) u72 72),(R (R (R Z7732 u55 55) u119 119) u128 128),(R u78 Z645 78)⟩,⟨(R u27 Z1397 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2197 108),Z6258,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z804 78),Z4298,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u27 Z1564 27),(R Z5432 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,Z6464,Z2429,Z2429⟩,⟨Z3326,Z7128,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3575,Z7343,(R (R Z164 u2 2) u8 8)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4598,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z1849 108),Z5847,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2691 116),Z6740,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3780,(R (R Z7520 u55 55) u119 119),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4778 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2028,(R (R Z6095 u55 55) u119 119),Z2028,Z2028⟩,⟨(R u121 Z2932 121),Z6886,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R (R Z4024 u8 8) u72 72),Z7773,(R u110 (R u78 Z712 78) 110)⟩,⟨(R u91 Z1428 91),Z4941,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2260 108),Z6305,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3160,Z7039,Z3160,Z3160⟩⟩,⟨⟨(R u65 Z859 65),(R Z4348 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1615,(R Z5463 u22 22),Z1615,Z1615⟩,⟨(R u110 Z2465 110),Z6536,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3375,(R Z7166 u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,Z7205,(R u65 Z28 65)⟩,⟨Z932,Z4432,Z932,Z932⟩,⟨(R Z1656 u128 128),Z5521,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2560,(R (R Z6595 u55 55) u119 119),Z2560,Z2560⟩⟩,⟨⟨(R Z296 u72 72),Z3635,(R Z7396 u128 128),(R Z296 u72 72)⟩,⟨(R u21 Z1150 21),Z4660,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1885 37),Z5974,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2764,(R (R Z6777 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨Z582,Z3837,(R (R (R Z7566 u55 55) u119 119) u128 128),Z582⟩,⟨Z1357,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1357,Z1357⟩,⟨(R u121 Z2100 121),Z6151,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2954 57),Z6932,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,Z4088,Z754,Z754⟩,⟨Z1507,Z5294,Z1507,Z1507⟩,⟨(R Z2299 u46 46),(R Z6348 u128 128),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7068,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z7256 u128 128),(R u65 Z71 65)⟩,⟨Z992,Z4508,Z992,Z992⟩,⟨(R (R Z1737 u2 2) u38 38),Z5607,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u116 Z2582 116),(R (R Z6682 u55 55) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3689,Z7439,(R u1 Z415 1)⟩,⟨Z1206,Z4708,Z1206,Z1206⟩,⟨(R u101 Z1904 101),(R Z6026 u128 128),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2801,Z6820,Z2801,Z2801⟩⟩,⟨⟨(R u108 Z609 108),Z3881,(R (R Z7685 u55 55) u119 119),(R u108 Z609 108)⟩,⟨(R u91 Z1384 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6221,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6973,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,Z4260,Z776,Z776⟩,⟨(R u78 Z1540 78),Z5363,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2383,(R (R Z6394 u55 55) u119 119),Z2383,Z2383⟩,⟨Z3280,Z7092,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,Z7299,(R u65 Z118 65)⟩,⟨Z1026,Z4552,Z1026,Z1026⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨(R u116 Z2679 116),Z6721,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u14 14),Z3722,(R Z7467 u128 128),(R (R Z481 u2 2) u14 14)⟩,⟨Z1240,(R (R Z4739 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u37 Z1971 37),Z6062,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2914 57),Z6853,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4000 u8 8) u72 72),(R (R Z7739 u55 55) u119 119),(R u78 Z699 78)⟩,⟨(R u27 Z1401 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2203 108),Z6274,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3123 57),(R Z7008 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z813,Z4312,Z813,Z813⟩,⟨(R u27 Z1572 27),(R Z5440 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2433,(R (R Z6488 u55 55) u119 119),Z2433,Z2433⟩,⟨Z3339,(R Z7136 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z177,Z3583,Z7354,Z177⟩,⟨Z1133,Z4608,Z1133,Z1133⟩,⟨(R u108 Z1853 108),Z5851,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2695 116),(R Z6747 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3786,Z7528,(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4785 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6099 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z6892,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u110 (R u78 Z716 78) 110),(R (R Z4032 u8 8) u72 72),(R (R Z7789 u55 55) u119 119),(R u110 (R u78 Z716 78) 110)⟩,⟨(R u21 Z1449 21),(R Z4955 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2265 108),Z6310,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3181 u46 46),Z7045,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z885,(R Z4360 u22 22),Z885,Z885⟩,⟨Z1622,(R Z5470 u22 22),Z1622,Z1622⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R Z6561 u55 55) u119 119),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,⟨Z3382,Z7176,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41011 ok41011)
