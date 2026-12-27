import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s21616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357412712548) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 1062963873282097232) (lf 11208532131) (lf 11208532131)) (lf 1630279) (lf 1711436586065756220)) (node (node (lf 17985282052) (lf 94568469889052) (lf 17985282052) (lf 17985282052)) (node (lf 130304812884109) (lf 6936669404126758780942) (lf 130304812884109) (lf 130304812884109)) (lf 114912791199888) (lf 3309861)) (node (node (lf 7822230220957683957892) (lf 1135006070466150452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 7674566195271317061658) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6913040483) (lf 3408231)) (node (node (lf 103914386186389) (lf 846775146571595802) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138589) (lf 7674737350748855124028) (lf 106115557138589) (lf 106115557138589)) (lf 9298226494919463764140) (lf 85771235688476))) (node (node (node (lf 1335431) (lf 837756401773658142) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 7305577262904345001996) (lf 125905692598437) (lf 125905692598437)) (lf 876635) (lf 17114833089)) (node (node (lf 96217938927759) (lf 94568603975710) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702671) (lf 7674584203072756809742) (lf 11879702671) (lf 11879702671)) (lf 14295916693) (lf 3522869)) (node (node (lf 18143619768341) (lf 1112485874379390988) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515577) (lf 8707745992987516633114) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3252619)) (node (node (lf 18144022454287) (lf 882803943993278496) (lf 18144022454287) (lf 18144022454287)) (lf 4228243487) (lf 2007219) (lf 107214464712756))) (node (node (node (lf 10000375941) (lf 864786795630952494) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 6493992581253686394892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027432133) (lf 3178765)) (node (node (lf 114910844559501) (lf 95669055127598) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766697) (lf 8707800029585975410702) (lf 106114751766697) (lf 106114751766697)) (lf 14363033752) (lf 3178821)) (node (node (lf 1269787) (lf 1112477078420455438) (lf 1269787) (lf 1269787)) (node (lf 864792845361676440) (lf 7674692299359418548256) (lf 864792845361676440) (lf 864792845361676440)) (lf 15504007367) (lf 3383707)) (node (node (lf 855771900802187406) (lf 1112497970618089508) (lf 855771900802187406) (lf 855771900802187406)) (lf 11806208975238779568176) (lf 8389566517) (lf 954870335466537012))) (node (node (node (lf 11342585991) (lf 126453501706336) (lf 11342585991) (lf 11342585991)) (node (lf 12416589993) (lf 8707745985290935238668) (lf 12416589993) (lf 12416589993)) (lf 647183) (lf 3424537)) (node (node (lf 46732801155093) (lf 125355869110368) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 7305703368091958116372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16980287645) (lf 3293515)) (node (node (lf 8043618172539877081226) (lf 806229005626982420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311931) (lf 7674737337554715590692) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 126456924602470)) (node (node (lf 106113677910169) (lf 1062947930162167856) (lf 106113677910169) (lf 106113677910169)) (lf 12953460897) (lf 1693419988264583224) (lf 1026927930309902400)))) (node (node (node (node (lf 155655) (lf 138551552344176) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 5903597691702104670220) (lf 55528894275619) (lf 55528894275619)) (lf 98531217785703672605851654) (lf 16980599021)) (node (node (lf 112711552966797) (lf 837755299040804892) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877965025420) (lf 8707556835206096961550) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 5704933395) (lf 3457321)) (node (node (lf 2080563219) (lf 125351842578528) (lf 2080563219) (lf 2080563219)) (node (lf 1515671) (lf 7674584209669826576410) (lf 1515671) (lf 1515671)) (lf 8634112179769926238370) (lf 3244397)) (node (node (lf 12684861595) (lf 1112497969947000858) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472861) (lf 8707755023276515573828) (lf 139101174472861) (lf 139101174472861)) (lf 139653682086062) (lf 107212853608476))) (node (node (node (lf 1597603) (lf 86871083188254) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 6493947545257412608012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1794253) (lf 17047716032)) (node (node (lf 7600842271574514024582) (lf 6862972508620426952734) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 7305703364793423233038) (lf 1450033) (lf 1450033)) (lf 14295802005) (lf 3522871)) (node (node (lf 88520954929301) (lf 891811141905858572) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 6936714450018637217824) (lf 8120639541) (lf 8120639541)) (lf 16443547813) (lf 3449251)) (node (node (lf 2080595983) (lf 1112497970349654048) (lf 2080595983) (lf 2080595983)) (lf 17114341567) (lf 2056371) (lf 125357413204068))) (node (node (node (lf 13221666949) (lf 864790094165835828) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508196) (lf 8707601870102859120652) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1679557) (lf 3293453)) (node (node (lf 7674638256168252850316) (lf 98967590010932) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 6051252713483388846100) (lf 797232803100295312) (lf 797232803100295312)) (lf 1794139) (lf 3293509)) (node (node (lf 50031738740763) (lf 846775145766289422) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 8707745996286051516448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15436906664) (lf 107212988088350)) (node (node (lf 35736342749209) (lf 1112503468176310308) (lf 35736342749209) (lf 35736342749209)) (lf 106115691323553) (lf 16980549845) (lf 107214464286772))) (node (node (node (lf 11342651537) (lf 94568201322520) (lf 11342651537) (lf 11342651537)) (node (lf 163834346455074) (lf 5682263785514463297550) (lf 163834346455074) (lf 163834346455074)) (lf 1695943) (lf 3195163)) (node (node (lf 83418980840616371656237074) (lf 1144039661221429348) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973625493) (lf 7674692292762348781588) (lf 101716973625493) (lf 101716973625493)) (lf 138553096503452) (lf 3244369)) (node (node (lf 33537319477275) (lf 1112496870032703508) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977629) (lf 7305757426680649449520) (lf 35738221977629) (lf 35738221977629)) (lf 62129722712165) (lf 139651064135806)) (node (node (lf 106113677893777) (lf 936852088599216188) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 8255135803) (lf 13087014984)))) (node (node (node (node (lf 9518817198302440767492) (lf 837755302262030364) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348921001831055364) (lf 7231763265011608305676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1035941177349128326) (lf 2072813)) (node (node (lf 7527046286980976582794) (lf 6420223629252828135454) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 7231844330904412749838) (lf 4228259887) (lf 4228259887)) (lf 14430134419) (lf 3244331)) (node (node (lf 10268893319) (lf 806225706555179020) (lf 10268893319) (lf 10268893319)) (node (lf 1466519) (lf 7674638252865355120666) (lf 1466519) (lf 1466519)) (lf 64328745918533) (lf 3441009)) (node (node (lf 10805813389) (lf 738678303241830432) (lf 10805813389) (lf 10805813389)) (lf 9298023808194401632412) (lf 62129722499121) (lf 107212987695134))) (node (node (node (lf 4630618117) (lf 102266125287482) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855876) (lf 8707556834106585333772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1794255) (lf 3195139)) (node (node (lf 114908697059469) (lf 837756396941819934) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446953) (lf 7305757407988951777294) (lf 62126769446953) (lf 62126769446953)) (lf 16443416725) (lf 3244349)) (node (node (lf 10805780629) (lf 936825696293617676) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 8707601881097975398432) (lf 8120639529) (lf 8120639529)) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 105014166282395) (lf 1062947929088426016) (lf 105014166282395) (lf 105014166282395)) (lf 12819226783) (lf 9224480056518695862450) (lf 138551552737404))) (node (node (node (lf 1171591) (lf 102264245649466) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 7674638245168773726220) (lf 11342766245) (lf 11342766245)) (lf 1679501) (lf 3244303)) (node (node (lf 10134659219) (lf 102266125025338) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 7305631310497920057364) (lf 483379) (lf 483379)) (lf 6107586587) (lf 3227975)) (node (node (lf 10404369013426501156891) (lf 891811142040076302) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 7231916400593078714404) (lf 855787295844221082) (lf 855787295844221082)) (lf 1925227) (lf 107214464483380)) (node (node (lf 53328528777241) (lf 882803945067020336) (lf 53328528777241) (lf 53328528777241)) (lf 106115557171361) (lf 16443416757) (lf 954870335869190202))) (node (node (node (lf 92369178378372) (lf 6862900449926877265948) (lf 92369178378372) (lf 92369178378372)) (node (lf 97318390243469) (lf 6936642382528994508814) (lf 97318390243469) (lf 97318390243469)) (lf 62127843434569) (lf 3326235)) (node (node (lf 99516071190675) (lf 139649520484472) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 7674737328758622568468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510272543) (lf 3490133)) (node (node (lf 18143888187405) (lf 1112503467102568468) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658630518499585720348) (lf 7674728336952530599984) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1639378441600868458) (lf 1026927927625547800)) (node (node (lf 864779649745649808) (lf 1112497972765573188) (lf 864779649745649808) (lf 864779649745649808)) (lf 1613893) (lf 16980598971) (lf 138551552344136)))) (node (node (node (node (lf 1335429) (lf 1134992877669023772) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 5903624713299868942348) (lf 99517145063587) (lf 99517145063587)) (lf 180324806475844) (lf 16980484285)) (node (node (lf 1216014783430647814) (lf 810742501530304542) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3154436111) (lf 6493992582353198022670) (lf 3154436111) (lf 3154436111)) (lf 64327135043605) (lf 3178801)) (node (node (lf 10671546503) (lf 1112477078286237708) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 7674692296060883664922) (lf 1368215) (lf 1368215)) (lf 15906676963) (lf 3359091)) (node (node (lf 12684861589) (lf 806241101060374560) (lf 12684861589) (lf 12684861589)) (lf 4362592315) (lf 111830139851395718072385586) (lf 878300894658461736))) (node (node (node (lf 1155205) (lf 125355869470820) (lf 1155205) (lf 1155205)) (node (lf 15503532199) (lf 7231844329804901122060) (lf 15503532199) (lf 15503532199)) (lf 1925315) (lf 3326211)) (node (node (lf 10805715085) (lf 94569275195432) (lf 10805715085) (lf 10805715085)) (node (lf 1369155863667154984) (lf 7674728318260832927758) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1108003719927611542) (lf 3408193)) (node (node (lf 1253525) (lf 806225706689396750) (lf 1253525) (lf 1253525)) (node (lf 12416622745) (lf 7674638256163890004000) (lf 12416622745) (lf 12416622745)) (lf 15504007367) (lf 3416479)) (node (node (lf 105014032031887) (lf 846775147242684452) (lf 105014032031887) (lf 105014032031887)) (lf 35738356162593) (lf 8121131093) (lf 107214061436974))) (node (node (node (lf 11208351879) (lf 1135012668878323776) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 7674692288364302270476) (lf 11879653541) (lf 11879653541)) (lf 663631) (lf 3490067)) (node (node (lf 14161240211) (lf 11543642184) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 7231862348601457147924) (lf 1466515) (lf 1466515)) (lf 1794203) (lf 3162443)) (node (node (lf 6862900449933387776138) (lf 936826795805245454) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 7305757420083579682852) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 876643) (lf 117660831580246)) (node (node (lf 10625756967207516209176) (lf 936845484885434416) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12953559201) (lf 2089207) (lf 107214866939962))) (node (node (node (lf 1171595) (lf 810742501396086812) (lf 1171595) (lf 1171595)) (node (lf 130304007577741) (lf 8707529813608332689422) (lf 130304007577741) (lf 130304007577741)) (lf 1513271053890756686) (lf 3326241)) (node (node (lf 6641530511650192507012) (lf 8412580084404233699374) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 466983) (lf 6493974574551758274586) (lf 466983) (lf 466983)) (lf 12913288357932333449294) (lf 3514795)) (node (node (lf 88521223397525) (lf 1112477079225761818) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557187741) (lf 8707800048277673082928) (lf 106115557187741) (lf 106115557187741)) (lf 1135037413930598604) (lf 94568469520412)) (node (node (lf 303139) (lf 1112518863486812228) (lf 303139) (lf 303139)) (lf 11953940565910645915652) (lf 9372081034554964132026) (lf 125357412614240))))) (node (node (node (node (node (lf 155653) (lf 125357412778084) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1112518864292118608) (lf 15235063971) (lf 15235063971)) (lf 56630687899719) (lf 16980599021)) (node (node (lf 17985404941) (lf 7084333436405832597532) (lf 17985404941) (lf 17985404941)) (node (lf 846773498580074636) (lf 7231817309306648477710) (lf 846773498580074636) (lf 846773498580074636)) (lf 14027440272) (lf 3326245)) (node (node (lf 7822230220957885309060) (lf 864793389479493690) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515699) (lf 8707583863400931000346) (lf 1515699) (lf 1515699)) (lf 15504023779) (lf 3539303)) (node (node (lf 10537361557) (lf 882803943590625306) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472885) (lf 8707755018878469062716) (lf 139101174472885) (lf 139101174472885)) (lf 1135037413527748780) (lf 107212853280796))) (node (node (node (lf 1597575) (lf 864777999537930270) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 7674512144379207122956) (lf 125906229469349) (lf 125906229469349)) (lf 1486246157188972610) (lf 2081020)) (node (node (lf 7600770206283894702214) (lf 1026915283644481566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11745419407) (lf 8707601871202370748430) (lf 11745419407) (lf 11745419407)) (lf 1745093) (lf 3359031)) (node (node (lf 31338296188949) (lf 846775145632071692) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543157) (lf 8707755000186771390490) (lf 4362543157) (lf 4362543157)) (lf 15906676933) (lf 3375481)) (node (node (lf 2214846491) (lf 882793495881351200) (lf 2214846491) (lf 2214846491)) (lf 12953575611) (lf 2056439) (lf 107214867365946))) (node (node (node (lf 11074117765) (lf 95667175882798) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 7231862344203410636812) (lf 1384489) (lf 1384489)) (lf 1712333) (lf 3195149)) (node (node (lf 11879587985) (lf 1026916384095633454) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 6493947549655459119124) (lf 106114751766673) (lf 106114751766673)) (lf 14363033752) (lf 3195205)) (node (node (lf 32437673631771) (lf 806234502782550030) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8707709967489032486944) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 107212585435160)) (node (node (lf 855771900802154638) (lf 936838887815667748) (lf 855771900802154638) (lf 855771900802154638)) (lf 11806208975238779568160) (lf 7852564565) (lf 107214464090164))) (node (node (node (lf 11342651527) (lf 9664594016) (lf 11342651527) (lf 11342651527)) (node (lf 1450153) (lf 7674737324360576057356) (lf 1450153) (lf 1450153)) (lf 14027448519) (lf 3473689)) (node (node (lf 46732801187861) (lf 11543642208) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 7674638249566820237332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 138553096569036) (lf 3342667)) (node (node (lf 1286173) (lf 806232304161914900) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 8707755005684329529380) (lf 33539064504349) (lf 33539064504349)) (lf 1925347) (lf 13087408240)) (node (node (lf 106113677910161) (lf 882808893070671932) (lf 106113677910161) (lf 106113677910161)) (lf 7121298999747529801888) (lf 206716307161144) (lf 107215269527616)))) (node (node (node (node (lf 286727) (lf 138551552344184) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 6051171644292049518604) (lf 55528894308389) (lf 55528894308389)) (lf 98531217821735768159698950) (lf 16980549869)) (node (node (lf 6346382602072256233604) (lf 864776896805077020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 6051252710184853962766) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6107619411) (lf 3522857)) (node (node (lf 5838659603) (lf 8053981280) (lf 5838659603) (lf 5838659603)) (node (lf 2023609) (lf 6936768489915630878746) (lf 2023609) (lf 2023609)) (lf 1876069) (lf 3309933)) (node (node (lf 88521223348365) (lf 936847139119169562) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971885) (lf 8707800059272789360708) (lf 139100905971885) (lf 139100905971885)) (lf 128658297176238) (lf 1135014318951071772))) (node (node (node (lf 7158066364012550996100) (lf 86871083253790) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 7231817308207136849932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1925325) (lf 2080960)) (node (node (lf 9731956877) (lf 7084333437505344225310) (lf 9731956877) (lf 9731956877)) (node (lf 35737416622121) (lf 7674638246268285353998) (lf 35737416622121) (lf 35737416622121)) (lf 16443416725) (lf 3359035)) (node (node (lf 10268893333) (lf 1112497969007476748) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 7231862355198526914592) (lf 4362543145) (lf 4362543145)) (lf 15369543845) (lf 3473785)) (node (node (lf 2080563215) (lf 936847139521822752) (lf 2080563215) (lf 2080563215)) (lf 12819325103) (lf 1859795) (lf 11543642179))) (node (node (node (lf 13221798021) (lf 98965710766132) (lf 13221798021) (lf 13221798021)) (node (lf 1333096278779019300) (lf 6936768482219049484300) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 15906480325) (lf 3326221)) (node (node (lf 1204243) (lf 1026919682630516788) (lf 1204243) (lf 1204243)) (node (lf 864788446912512144) (lf 6493974571253223391252) (lf 864788446912512144) (lf 864788446912512144)) (lf 745555) (lf 3342661)) (node (node (lf 50031738707987) (lf 882803942785318926) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 7674737335355692335136) (lf 105016045559963) (lf 105016045559963)) (lf 15436906664) (lf 107213659177000)) (node (node (lf 53328528793625) (lf 1062947929356861476) (lf 53328528793625) (lf 53328528793625)) (lf 12953575601) (lf 16980549813) (lf 1135014320561684532))) (node (node (node (lf 756688309946728580) (lf 94568201453592) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 163834346553390) (lf 5903624714399380570126) (lf 163834346553390) (lf 163834346553390)) (lf 13893165199) (lf 3244315)) (node (node (lf 83418980840614172431630340) (lf 11543707760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 8707709960891962720276) (lf 103915996881045) (lf 103915996881045)) (lf 1135026967093543068) (lf 3260753)) (node (node (lf 15944730714125) (lf 891811142442729492) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311925) (lf 7674692308155511570480) (lf 68723839311925) (lf 68723839311925)) (lf 68727060930667) (lf 878300893584719896)) (node (node (lf 106113677861009) (lf 936852084572684348) (lf 106113677861009) (lf 106113677861009)) (lf 1630403) (lf 17114833147) (lf 126456924258376)))) (node (node (node (node (lf 1106053) (lf 864776900026302492) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 7305550241306580729868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1035945575395639430) (lf 16980484285)) (node (node (lf 7527046286980775231620) (lf 7084306415907579953182) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719375) (lf 7305631307199385174030) (lf 3288719375) (lf 3288719375)) (lf 8043744303020015894674) (lf 3260715)) (node (node (lf 14429659287) (lf 806229005090111500) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 8707655920994969059354) (lf 1564839) (lf 1564839)) (lf 59930162274341) (lf 3457393)) (node (node (lf 12684894365) (lf 806234503990509600) (lf 12684894365) (lf 12684894365)) (lf 9298010295745849426076) (lf 202317723697232) (lf 107212987826206))) (node (node (node (lf 2483200005) (lf 105564660170816) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 6051252709085342334988) (lf 3154452519) (lf 3154452519)) (lf 1925327) (lf 3227907)) (node (node (lf 10805715087) (lf 864777997390446622) (lf 10805715087) (lf 10805715087)) (node (lf 1369129474381430824) (lf 7674692289463813898254) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1761367) (lf 3277117)) (node (node (lf 101715631349909) (lf 1112503466565697548) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 6936768493214165762080) (lf 8120639513) (lf 8120639513)) (lf 1892455) (lf 3219847)) (node (node (lf 88521357582479) (lf 1062937480976498720) (lf 88521357582479) (lf 88521357582479)) (lf 17114325167) (lf 2007157) (lf 139651064365182))) (node (node (node (lf 1237127) (lf 102264245846074) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 8707655913298387664908) (lf 11342766245) (lf 11342766245)) (lf 15906480269) (lf 3260687)) (node (node (lf 10403094675) (lf 105564659580992) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 7674566191972782178324) (lf 1482931) (lf 1482931)) (lf 8255135771) (lf 3457353)) (node (node (lf 10404369013426366930962) (lf 1112497969141694478) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004373065261234) (lf 7305703376888051138596) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 7315742819) (lf 107214867136570)) (node (node (lf 10625612834976808796184) (lf 1112496871911751728) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953559225) (lf 991351) (lf 107214866743354))) (node (node (node (lf 92369178460294) (lf 711654507863588892) (lf 92369178460294) (lf 92369178460294)) (node (lf 130304007577765) (lf 7231790287708884205582) (lf 130304007577765) (lf 130304007577765)) (lf 62128917192777) (lf 3178785)) (node (node (lf 99516339658901) (lf 7084360467899201519662) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 8707754996888236507156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523620383) (lf 3162463)) (node (node (lf 33537319477269) (lf 720660606197432346) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696718364) (lf 8707746005082144538672) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 1639378441399517284) (lf 107212585173016)) (node (node (lf 864779649611399312) (lf 936856486645727300) (lf 864779649611399312) (lf 864779649611399312)) (lf 55531042054213) (lf 17114816731) (lf 139651063988296)))) (node (node (node (node (lf 1597573) (lf 756691608480841758) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 6493920523659648335884) (lf 99517413499043) (lf 99517413499043)) (lf 180325276262470) (lf 1720444884832141374)) (node (node (lf 1216014783430770703) (lf 864785697058848798) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524477583) (lf 6936714440123032567822) (lf 97318524477583) (lf 97318524477583)) (lf 1531287650685304852) (lf 3309873)) (node (node (lf 14429708439) (lf 806234502648332300) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 8707709964190497603610) (lf 2023591) (lf 2023591)) (lf 15369789637) (lf 3391859)) (node (node (lf 12684861581) (lf 1112485875721568288) (lf 12684861581) (lf 12684861581)) (lf 4362592303) (lf 2023669) (lf 878304193193394216))) (node (node (node (lf 1220741) (lf 11543904368) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 7305631306099873546252) (lf 15503515811) (lf 15503515811)) (lf 1925339) (lf 3514795)) (node (node (lf 11879456909) (lf 92367030714408) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 8707745986390446866446) (lf 97318524526761) (lf 97318524526761)) (lf 14430150809) (lf 3440961)) (node (node (lf 12416458905) (lf 1112470481350590478) (lf 12416458905) (lf 12416458905)) (node (lf 12953526441) (lf 8707655924293503942688) (lf 12953526441) (lf 12953526441)) (lf 1892551) (lf 3441021)) (node (node (lf 7010483411371519295630) (lf 882803944261713956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222010417) (lf 8121131061) (lf 878304193998700596))) (node (node (node (lf 13355835527) (lf 9664462920) (lf 13355835527) (lf 13355835527)) (node (lf 11879653541) (lf 8707709956493916209164) (lf 11879653541) (lf 11879653541)) (lf 5436465167) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 139649520484424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7674584206371291693076) (lf 1482805) (lf 1482805)) (lf 14698569883) (lf 3195211)) (node (node (lf 8043492070650799079562) (lf 1112503466699915278) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 7674692301558441803812) (lf 1548349) (lf 1548349)) (lf 1007723) (lf 9664815200)) (node (node (lf 88521357631641) (lf 936847140595564592) (lf 88521357631641) (lf 88521357631641)) (lf 106115288670369) (lf 2023655) (lf 107215269199936))) (node (node (node (lf 1269899) (lf 837764099160358940) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 5903651735997144842254) (lf 103915460010125) (lf 103915460010125)) (lf 14027440332) (lf 3178789)) (node (node (lf 7822122132367603810436) (lf 837768493180338228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466967) (lf 6936696432321592819738) (lf 466967) (lf 466967)) (lf 12913153246644708950046) (lf 3375461)) (node (node (lf 103914654638235) (lf 806234503587856410) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665325) (lf 7305793462074738245692) (lf 103916399665325) (lf 103916399665325)) (lf 1135037413930598572) (lf 878300893853155356)) (node (node (lf 6644080675) (lf 936857586157355078) (lf 6644080675) (lf 6644080675)) (lf 954875284410613892) (lf 2072701) (lf 13087146080))))) (node (node (node (node (node (lf 286725) (lf 1135032463510175844) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 5460875833932270125068) (lf 15235080355) (lf 15235080355)) (lf 98531217821735768226848834) (lf 2072827)) (node (node (lf 147336437276676) (lf 810733701276532764) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877965025444) (lf 7305604285601620901902) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14027423888) (lf 3375401)) (node (node (lf 1237015) (lf 1135009369001033786) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 6936714446720102334490) (lf 1564857) (lf 1564857)) (lf 15369789603) (lf 3178861)) (node (node (lf 103914386186381) (lf 1112496870435356698) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 8707800054874742849596) (lf 106115557073053) (lf 106115557073053)) (lf 17114652847) (lf 107212853477404))) (node (node (node (lf 1335443) (lf 86871083057182) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 8707529812508821061644) (lf 125906229502117) (lf 125906229502117)) (lf 1695949) (lf 17047716032)) (node (node (lf 7600842263877932630150) (lf 94568604106782) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819226767) (lf 6936768483318561112078) (lf 12819226767) (lf 12819226767)) (lf 2007253) (lf 3408183)) (node (node (lf 10330428900450345598996) (lf 882803942651101196) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 8707800036183045177370) (lf 3825639465) (lf 3825639465)) (lf 15906676901) (lf 3408249)) (node (node (lf 2214846479) (lf 1112496870838009888) (lf 2214846479) (lf 2214846479)) (lf 12953575599) (lf 2023651) (lf 13087637576))) (node (node (node (lf 13221601413) (lf 95667176276014) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 7305649320498383061004) (lf 31339370061861) (lf 31339370061861)) (lf 15906513101) (lf 3244301)) (node (node (lf 14027071633) (lf 95669055258670) (lf 14027071633) (lf 14027071633)) (node (lf 106114751733905) (lf 7231817312605183361044) (lf 106114751733905) (lf 106114751733905)) (lf 1753240) (lf 3227973)) (node (node (lf 32437539397651) (lf 806241099852414990) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124059) (lf 7305793446681575456800) (lf 4094124059) (lf 4094124059)) (lf 15504023721) (lf 107212853870620)) (node (node (lf 855771350710796430) (lf 936847139790258212) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115691421873) (lf 7852433461) (lf 1026927929504596020))) (node (node (node (lf 11342585989) (lf 138548129792096) (lf 11342585989) (lf 11342585989)) (node (lf 1515689) (lf 8707754992490189996044) (lf 1515689) (lf 1515689)) (lf 1712335) (lf 3490073)) (node (node (lf 83417800140907063963435012) (lf 11543707744) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568007182266614972436) (lf 7231970434992514236436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 119860996178076) (lf 3178833)) (node (node (lf 18143888236565) (lf 806241100255068180) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860085) (lf 8707800041680603316260) (lf 68723570860085) (lf 68723570860085)) (lf 2056427) (lf 13087408248)) (node (node (lf 88521223381137) (lf 891816092325429308) (lf 88521223381137) (lf 88521223381137)) (lf 565315) (lf 2056315) (lf 107215269593152)))) (node (node (node (node (lf 286739) (lf 94568470151196) (lf 286739) (lf 286739)) (node (lf 10773132748219717271556) (lf 6493893502061884063756) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1035945575865442498) (lf 2072821)) (node (node (lf 7526974222789667537028) (lf 9298023790048298139676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 6493974567954688507918) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430150867) (lf 3162411)) (node (node (lf 5838725143) (lf 806222408020246540) (lf 5838725143) (lf 5838725143)) (node (lf 1564851) (lf 7231916395095520575514) (lf 1564851) (lf 1564851)) (lf 59930162520133) (lf 3342701)) (node (node (lf 103914654638229) (lf 1112503467505221658) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 8707800060372300988486) (lf 139100905971869) (lf 139100905971869)) (lf 139653681889454) (lf 94568603738142))) (node (node (node (lf 1409392645) (lf 95669055520814) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 7305604284502109274124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1679499) (lf 2064576)) (node (node (lf 88520417992845) (lf 783713204097630238) (lf 88520417992845) (lf 88520417992845)) (node (lf 62125695688745) (lf 8707655914397899292686) (lf 62125695688745) (lf 62125695688745)) (lf 16443416773) (lf 3522875)) (node (node (lf 10805780631) (lf 936825693676134412) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 7305649331493499338784) (lf 4362543129) (lf 4362543129)) (lf 134706081079461) (lf 3506553)) (node (node (lf 88521357615255) (lf 1112503467907874848) (lf 88521357615255) (lf 88521357615255)) (lf 12819325087) (lf 1859763) (lf 13087637616))) (node (node (node (lf 1105927) (lf 98965710962740) (lf 1105927) (lf 1105927)) (node (lf 1333096279248805926) (lf 7231916387398939181068) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 13758931085) (lf 3162383)) (node (node (lf 1812111379) (lf 98967590142004) (lf 1812111379) (lf 1812111379)) (node (lf 864788446778294416) (lf 6936696429023057936404) (lf 864788446778294416) (lf 864788446778294416)) (lf 1007707) (lf 3162439)) (node (node (lf 10404224882845128286226) (lf 1112496869630050318) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001528627387) (lf 8707755003485306273824) (lf 138001528627387) (lf 138001528627387)) (lf 1884328) (lf 13087637648)) (node (node (lf 53330676293663) (lf 846775148047990832) (lf 53330676293663) (lf 53330676293663)) (lf 12953575585) (lf 16443547861) (lf 878307492936286266))) (node (node (node (lf 83572548485252) (lf 774706007795548188) (lf 83572548485252) (lf 83572548485252)) (node (lf 163834346553378) (lf 6051198666989325418510) (lf 163834346553378) (lf 163834346553378)) (lf 1695887) (lf 3277083)) (node (node (lf 83418980840616371454885892) (lf 138550008840304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 7674728321559367811092) (lf 134702859460773) (lf 134702859460773)) (lf 138552693850268) (lf 3293521)) (node (node (lf 33537051025429) (lf 1112497969544347668) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 8707709976285125509168) (lf 68723839311901) (lf 68723839311901)) (lf 68727060930661) (lf 107212584845336)) (node (node (lf 725166411895472272) (lf 1112503469786923068) (lf 725166411895472272) (lf 725166411895472272)) (lf 1728707) (lf 16980599019) (lf 13087146056)))) (node (node (node (node (lf 1138821) (lf 85771571429404) (lf 1138821) (lf 1138821)) (node (lf 10773348927599102173188) (lf 7674485122781442850828) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8486466157489704943750) (lf 2072765)) (node (node (lf 1171471) (lf 756691606333358110) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 7674566188674247294990) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 3309867)) (node (node (lf 10671546515) (lf 1112473779751305228) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 7231970438291049119770) (lf 1564823) (lf 1564823)) (lf 64328208785445) (lf 3482023)) (node (node (lf 103914386137229) (lf 738678307805233184) (lf 103914386137229) (lf 103914386137229)) (lf 9298023808193998979228) (lf 202317723697200) (lf 107212987891742))) (node (node (node (lf 4630683653) (lf 11543904328) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 6493974566855176880140) (lf 6912548903) (lf 6912548903)) (lf 1695883) (lf 3252619)) (node (node (lf 11879456911) (lf 86868935573534) (lf 11879456911) (lf 11879456911)) (node (lf 1369155862660497448) (lf 8707709957593427836942) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 14430134471) (lf 3309885)) (node (node (lf 10805780629) (lf 1062947927746248716) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 7231916398394055458848) (lf 12953526453) (lf 12953526453)) (lf 1612353544697692198) (lf 3375485)) (node (node (lf 105014166282383) (lf 1112518861070893088) (lf 105014166282383) (lf 105014166282383)) (lf 17114325151) (lf 8389599349) (lf 878300895061114926))) (node (node (node (lf 1368199) (lf 105562780532800) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 7231970430594467725324) (lf 11879653543) (lf 11879653543)) (lf 1695823) (lf 3293455)) (node (node (lf 14161191059) (lf 105564659777600) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 8707583860102396117012) (lf 1532083) (lf 1532083)) (lf 1794259) (lf 3490121)) (node (node (lf 10404369013426501148690) (lf 936826793187762190) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 7674638258362913259556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8255283307) (lf 107215269789760)) (node (node (lf 10625756950164884652056) (lf 891811144321777712) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557105825) (lf 1040503) (lf 1026927929907249210))) (node (node (node (lf 92369178460292) (lf 711654509474201628) (lf 92369178460292) (lf 92369178460292)) (node (lf 103915728511117) (lf 7305577264003856629774) (lf 103915728511117) (lf 103915728511117)) (lf 1513262256791076936) (lf 3211553)) (node (node (lf 99516071190661) (lf 7084387489496965791790) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 8707800032884510294036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6107619359) (lf 3318163)) (node (node (lf 33537319477261) (lf 806232304564568090) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187765) (lf 7674737344151785357360) (lf 106115557187765) (lf 106115557187765)) (lf 1639378441600868452) (lf 107212585238552)) (node (node (lf 1335331) (lf 1112503470323793988) (lf 1335331) (lf 1335331)) (lf 11953868501719538221060) (lf 17114816699) (lf 116561319559252)))) (node (node (node (node (lf 1138823) (lf 783713206245113886) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 6936642381429482881036) (lf 99517413531813) (lf 99517413531813)) (lf 745551) (lf 2089211)) (node (node (lf 9961593105864873598982) (lf 94568603779102) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879702695) (lf 7231862345302922264590) (lf 11879702695) (lf 11879702695)) (lf 1745107) (lf 3391797)) (node (node (lf 14429642887) (lf 1112479277309526028) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 7305793443383040573466) (lf 2023575) (lf 2023575)) (lf 15369789605) (lf 3506547)) (node (node (lf 6936696433977169445004) (lf 846775146974248992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592287) (lf 2056437) (lf 107213658587176))) (node (node (node (lf 1351813) (lf 138550009004156) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 7674566187574735667212) (lf 15503581351) (lf 15503581351)) (lf 1794187) (lf 3547567)) (node (node (lf 14026940557) (lf 864786797510000686) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783081) (lf 7674737325460087685134) (lf 106114751783081) (lf 106114751783081)) (lf 1753300) (lf 3522881)) (node (node (lf 1319065) (lf 806229005224329230) (lf 1319065) (lf 1319065)) (node (lf 12953526425) (lf 7231970441589584003104) (lf 12953526425) (lf 12953526425)) (lf 1892519) (lf 3539325)) (node (node (lf 720663361889681550) (lf 1112496871106445348) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738221944865) (lf 8389566565) (lf 878307492533633076))) (node (node (node (lf 13355901063) (lf 125353990062152) (lf 13355901063) (lf 13355901063)) (node (lf 12416524453) (lf 7305793435686459179020) (lf 12416524453) (lf 12416524453)) (lf 647239) (lf 3227925)) (node (node (lf 46732801122323) (lf 1144030865128407124) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 6936768486617095995412) (lf 33538661720085) (lf 33538661720085)) (lf 16846119067) (lf 3244363)) (node (node (lf 8043618172539944263818) (lf 1062947927880466446) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026805) (lf 7674728330355460833316) (lf 35738222026805) (lf 35738222026805)) (lf 1941739) (lf 13087408224)) (node (node (lf 88521357631633) (lf 936845487502917680) (lf 88521357631633) (lf 88521357631633)) (lf 12953526449) (lf 2023639) (lf 954870336271843392))) (node (node (node (lf 1155085) (lf 963864888726962204) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 6051225688587089690638) (lf 130304812884133) (lf 130304812884133)) (lf 114912791199888) (lf 3195173)) (node (node (lf 7822230220957885309074) (lf 864790090944610356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516135) (lf 7231844337501482516506) (lf 516135) (lf 516135)) (lf 6510223393) (lf 3391845)) (node (node (lf 10805813403) (lf 806241100657721370) (lf 10805813403) (lf 10805813403)) (node (lf 139100906021021) (lf 7674728343549600366652) (lf 139100906021021) (lf 139100906021021)) (lf 1067481769849749676) (lf 878304192388087836)) (node (node (lf 319523) (lf 1062958375723958342) (lf 319523) (lf 319523)) (lf 1026932878448541828) (lf 68727732019261) (lf 13087211616))))) (node (node (node (node (node (lf 548869) (lf 13087211632) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 5682236762817187397644) (lf 1351717) (lf 1351717)) (lf 98530627489893313900199942) (lf 16980598973)) (node (node (lf 95118293082253) (lf 7084387479601361141788) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 7674539167076483022862) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5839167571) (lf 3408169)) (node (node (lf 2080579607) (lf 1135012667535917120) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 7231862351899992031258) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 3195245)) (node (node (lf 10537361549) (lf 891811142845382682) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472877) (lf 7674737355146901635140) (lf 139101174472877) (lf 139101174472877)) (lf 139653682086094) (lf 1026927927893983260))) (node (node (node (lf 1597587) (lf 1026907586123563038) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 5903651734897633214476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1679555) (lf 17047716032)) (node (node (lf 7600842271574581174410) (lf 94568604172318) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 855780697969049742) (lf 7231916388498450808846) (lf 855780697969049742) (lf 855780697969049742)) (lf 1745045) (lf 3424567)) (node (node (lf 1261038684137005078) (lf 1112496869495832588) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825639449) (lf 6493992592248802672672) (lf 3825639449) (lf 3825639449)) (lf 16443547845) (lf 3424633)) (node (node (lf 4228128799) (lf 891811143248035872) (lf 4228128799) (lf 4228128799)) (lf 12953575583) (lf 2056419) (lf 13087637600))) (node (node (node (lf 11074183301) (lf 837768496401563700) (lf 11074183301) (lf 11074183301)) (node (lf 10920724719606218145828) (lf 7674584201973245181964) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14027432077) (lf 3260685)) (node (node (lf 14027202705) (lf 98967589814324) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544936) (lf 7674539170375017906196) (lf 864788446912544936) (lf 864788446912544936)) (lf 1736856) (lf 3260741)) (node (node (lf 50031738724379) (lf 1112485874513608718) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341787) (lf 7674728328156437577760) (lf 4228341787) (lf 4228341787)) (lf 1884388) (lf 86871083409438)) (node (node (lf 1318945) (lf 936838890433151012) (lf 1318945) (lf 1318945)) (lf 12953575613) (lf 16980549861) (lf 107214464221236))) (node (node (node (lf 11342651525) (lf 94568201125912) (lf 11342651525) (lf 11342651525)) (node (lf 163831125229602) (lf 8707800028486463782924) (lf 163831125229602) (lf 163831125229602)) (lf 14027448463) (lf 3162395)) (node (node (lf 83418980732527781374738436) (lf 125355869208676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 7305757411287486660628) (lf 103916265447589) (lf 103916265447589)) (lf 138553096568988) (lf 3211601)) (node (node (lf 18143888236557) (lf 846775146168942612) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 7231970450385677025328) (lf 68723570860061) (lf 68723570860061)) (lf 1941613) (lf 138551552508028)) (node (node (lf 106113677893785) (lf 936852081955274803) (lf 106113677893785) (lf 106113677893785)) (lf 581699) (lf 8389615675) (lf 117660831105096)))) (node (node (node (node (lf 548899) (lf 810733704497758236) (lf 548899) (lf 548899)) (node (lf 10773348927599102173218) (lf 6936615359831718608908) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 963883583311200390) (lf 16980549821)) (node (node (lf 7527046280383705464964) (lf 774711505487986718) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 6936696425724523053070) (lf 1433647) (lf 1433647)) (lf 14295916691) (lf 3195179)) (node (node (lf 10671562903) (lf 1112467182681440268) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 7305703371390492999706) (lf 1466535) (lf 1466535)) (lf 55531981545509) (lf 3285391)) (node (node (lf 10805813397) (lf 1062947928685772826) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697964) (lf 139653413453998) (lf 107212987498526))) (node (node (node (lf 2483134469) (lf 98967590404148) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 7674539165976971395084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695939) (lf 3162371)) (node (node (lf 97316511015053) (lf 6862999530218191224862) (lf 97316511015053) (lf 97316511015053)) (node (lf 62126769446959) (lf 7231970431693979353102) (lf 62126769446959) (lf 62126769446959)) (lf 14295802005) (lf 3195197)) (node (node (lf 1253527) (lf 936847138179645452) (lf 1253527) (lf 1253527)) (node (lf 3825541145) (lf 7674584212968361459744) (lf 3825541145) (lf 3825541145)) (lf 134705543946405) (lf 3539321)) (node (node (lf 88521357615247) (lf 1062937480237834272) (lf 88521357615247) (lf 88521357615247)) (lf 17114325179) (lf 1728691) (lf 13087637624))) (node (node (node (lf 4764852231) (lf 864793392700719162) (lf 4764852231) (lf 4764852231)) (node (lf 1333096279248805924) (lf 7305703363693911605260) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 1941709) (lf 3211535)) (node (node (lf 82814444134824463330082835) (lf 102266124894266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 434227) (lf 7231844334202947633172) (lf 434227) (lf 434227)) (lf 745499) (lf 3211591)) (node (node (lf 10404368998033204142098) (lf 891790796242968590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001394393243) (lf 8707800039481580060704) (lf 138001394393243) (lf 138001394393243)) (lf 1867944) (lf 107214061830190)) (node (node (lf 35736342732825) (lf 1112492473865175088) (lf 35736342732825) (lf 35736342732825)) (lf 106115557171377) (lf 16443547829) (lf 107214866546746))) (node (node (node (lf 92368641507460) (lf 6420178592157042720796) (lf 92368641507460) (lf 92368641507460)) (node (lf 103915728511141) (lf 6493920524759159963662) (lf 103915728511141) (lf 103915728511141)) (lf 1712209) (lf 3293467)) (node (node (lf 83418980840616371656237060) (lf 139649520484464) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 8707745989688981749780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523620439) (lf 3342673)) (node (node (lf 33537051025421) (lf 936847138716516372) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 7305793455477668479024) (lf 68723570810909) (lf 68723570810909)) (lf 1639371844329750628) (lf 107212585041944)) (node (node (lf 864779649745649816) (lf 891820490371940420) (lf 864779649745649816) (lf 864779649745649816)) (lf 1859779) (lf 16980599003) (lf 13087211592)))) (node (node (node (node (lf 1204357) (lf 85771571560476) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 8707502790911056789516) (lf 95119098552483) (lf 95119098552483)) (lf 44535120453701) (lf 16980549869)) (node (node (lf 1216014782356905990) (lf 783720903766032414) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 34637904994319) (lf 8707583856803861233678) (lf 34637904994319) (lf 34637904994319)) (lf 46734814781461) (lf 3326251)) (node (node (lf 14429642899) (lf 806232303625043980) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 7305757414586021543962) (lf 2023615) (lf 2023615)) (lf 13134604257418382426148) (lf 3506545)) (node (node (lf 10537312397) (lf 1112479278651703328) (lf 10537312397) (lf 10537312397)) (lf 1564735) (lf 202317723467824) (lf 107213927809064))) (node (node (node (lf 4630814725) (lf 11543904352) (lf 4630814725) (lf 4630814725)) (node (lf 11745435815) (lf 6936696424625011425292) (lf 11745435815) (lf 11745435815)) (lf 1794243) (lf 3318163)) (node (node (lf 14026940559) (lf 94569275064360) (lf 14026940559) (lf 14026940559)) (node (lf 1369155863667154990) (lf 7305793436785970806798) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 14430036119) (lf 3350935)) (node (node (lf 12416393365) (lf 1112518859728715788) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 7305703374689027883040) (lf 12416622761) (lf 12416622761)) (lf 1892579) (lf 3391869)) (node (node (lf 87421577519247) (lf 806241101328810020) (lf 87421577519247) (lf 87421577519247)) (lf 1581121) (lf 8121131109) (lf 107214061240366))) (node (node (node (lf 1630343) (lf 105562780926016) (lf 1630343) (lf 1630343)) (node (lf 1384615) (lf 7305757406889440149516) (lf 1384615) (lf 1384615)) (lf 5436465223) (lf 3326223)) (node (node (lf 10403111059) (lf 105564659908672) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 6936714443421567451156) (lf 1466531) (lf 1466531)) (lf 2056411) (lf 3539273)) (node (node (lf 102815008792731) (lf 936847138313863182) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 7231970443788607258660) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 893035) (lf 13087408200)) (node (node (lf 10625756967207516225564) (lf 1112497971423395888) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953559217) (lf 974951) (lf 107214866874426))) (node (node (node (lf 1155211) (lf 711654510547943452) (lf 1155211) (lf 1155211)) (node (lf 130304812916909) (lf 7674512145478718750734) (lf 130304812916909) (lf 130304812916909)) (lf 1513271052884099144) (lf 3277089)) (node (node (lf 117110136316053) (lf 864786790799114286) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 6051252716781923729434) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8523538463) (lf 3490145)) (node (node (lf 33537050976269) (lf 720660610760835098) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187757) (lf 8707755012281399296048) (lf 106115557187757) (lf 106115557187757)) (lf 139104127590573) (lf 1135014318682636312)) (node (node (lf 2617548835) (lf 1062957276212330564) (lf 2617548835) (lf 2617548835)) (lf 11953940559313576148996) (lf 16846250171) (lf 116561319690324)))) (node (node (node (node (lf 1204359) (lf 810734804009386014) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 7231790286609372577804) (lf 95119098552453) (lf 95119098552453)) (lf 876623) (lf 2089151)) (node (node (lf 87420906365063) (lf 954857689606422558) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243183) (lf 7305649321597894688782) (lf 12819243183) (lf 12819243183)) (lf 14295916741) (lf 3506485)) (node (node (lf 1253401) (lf 806241099718197260) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 7674728324857902694426) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 130307497681061) (lf 3539315)) (node (node (lf 1302559) (lf 882793492458659872) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 2007251) (lf 107213658980392))) (node (node (node (lf 1613957) (lf 810743600102408238) (lf 1613957) (lf 1613957)) (node (lf 15503515783) (lf 8707583855704349605900) (lf 15503515783) (lf 15503515783)) (lf 8634058124478226382986) (lf 3383707)) (node (node (lf 97317584773261) (lf 95669054930990) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 8707754993589701623822) (lf 106114751783057) (lf 106114751783057)) (lf 14363033752) (lf 3547567)) (node (node (lf 1515673) (lf 806232303759261710) (lf 1515673) (lf 1515673)) (node (lf 12416524441) (lf 7305757417884556427296) (lf 12416524441) (lf 12416524441)) (lf 15503777959) (lf 3359103)) (node (node (lf 855771900802187414) (lf 891811143516471332) (lf 855771900802187414) (lf 855771900802187414)) (lf 35737953509409) (lf 8389566549) (lf 107214463893556))) (node (node (node (lf 13356032135) (lf 117657408634966) (lf 13356032135) (lf 13356032135)) (node (lf 1384613) (lf 7674728317161321299980) (lf 1384613) (lf 1384613)) (lf 5302181903) (lf 3277077)) (node (node (lf 29139004497941) (lf 117659287814230) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 7231916391796985692180) (lf 64325524299797) (lf 64325524299797)) (lf 14698586269) (lf 3260747)) (node (node (lf 8043618171440365453450) (lf 1112518859862933518) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 8707745998485074772004) (lf 35738222026781) (lf 35738222026781)) (lf 15906726115) (lf 125357412974692)) (node (node (lf 106113677910173) (lf 1112503468981616688) (lf 106113677910173) (lf 106113677910173)) (lf 12953526433) (lf 206716307161204) (lf 107215269396544))) (node (node (node (lf 147336437276676) (lf 94568469757980) (lf 147336437276676) (lf 147336437276676)) (node (lf 130303739076749) (lf 6493947546356924235790) (lf 130303739076749) (lf 130303739076749)) (lf 114912791199888) (lf 3227941)) (node (node (lf 7822230218758660702340) (lf 98963563479092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516119) (lf 7305631313796454940698) (lf 516119) (lf 516119)) (lf 193520556703776) (lf 3359079)) (node (node (lf 86322065875085) (lf 1112485875318915098) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138605) (lf 8707746011679214305340) (lf 106115557138605) (lf 106115557138605)) (lf 1135037413930401964) (lf 878307490923020316)) (node (node (lf 811043) (lf 1112518863621029958) (lf 811043) (lf 811043)) (lf 8412670172895966150788) (lf 14020088513050675347516) (lf 138551552344160))))))
set_option maxRecDepth 524288 in
private def p21616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e46254cc1884a10c4272429b85360c7a371c6e30aae133c2114cbf8a36149c2d84cbd87d2128c1ff470b8aae1c2a321c7330c8532c60988cb099770f6c6594baf81862eba65cc0310a2618d2321c643010132ce0298cb2996f0f2465ac29f059532b605c8cac9967015418f4cb1996203ea620c077017e11446204bd3889201dc05f8bd29963007c0354caf8e1215ba656c07708a2064401c808c9957112403b8bd29953326403f4baf827a01d6131807380e6004c03a46a587d21124251804b07f508c61808599175e1a92114c231003208a2052c07900b20a8c0524ca7836e0c7a652c4d50b61328e00681529943099418f4c83994205d46414ca1947a05bc5804c9f84d6327631b866e8d530c0435f86a88cd31ccc3344c9b895616c2609c3e9089200fc6094c998e66190a64bc3ed087d31f624a84c687fb0fa402583fc972b0b545ca4c4b835e312a346cc7d0d193256028803b00d5324e30f82a50b19324663284e886ab0b541aa4c8f877a0ada646c48d0b61322e04388288e371c6c2cc4c89808205fc0698100990f00841154c858042089a641c169145d32061f480488e0f1c1c39986e698e31124638465b8e66196a18ac31507c531c61f484e3095a127c638465d8e42197263fc0cd02a531f639886c086a70b541a94c7b80f2014405b80a28ccf074c33387310ce531e602880ab178531de0288039015601ba63ac4d909d131ce37786798d6e19e2638c43f18df15942b185b098a701e46294c6d877a075a1e6c3cd0c5931ae144822a98d30fa401f83fc98cf11642308abc98cb17c41a94c6387de16c2357c7330d5d0cf619e83e298c30d741064c5f97821c1220ec41d18313176144883a98b7110c240470f888611ea359c70f0d65192e35b864a98b305bc0414c578946139262ac61d0b1919de387867698a701440544c5180ee014405580a2989f0fa422680450a560ff2626c07b1897034c5ec4c4980f2014405980a2988f0a241134c4582ea020a621c45100f202b4620c191011930fe29d858a987b0b6c116466d82ce30bc0668c0e8c1f1c3c33646078c0e183c2d84c3b8bf618b21e6c3cd07be0c7a61cc427085a30de16c82d7005530d629d84109867090c15c469b8dea1a6a606c031181930c6132813700e101260248449095e0fea617c02d02e201fa616c1b3036a0c7a11ac235171d1c2e0168085173615ba1bdc6f50e150d46226809285e30b541bd82f305e20d44023821b01a600aa615c2d301e60ce41794c2983f22e5a613c309060a0712120c53d04813096371842298471b0c3734c218062020460fc47517ef192c35b86ee8e7f2fdc39f47478e661c1a21ac747085a10d423d434984be089a168c2d102860d2260ec2d106911d1e60e81c700f601e40de81c700ee01e43a34c1d80f601e40d181a514fd1d1e06487469837133c0d4814e983303340a74c179816020260ac64f0d871ccc3614c1389460fea608c64100fd303e0a78ba10c81303603f83f51817192c35b86ca8e7b117c02780831746025a35ec6bd0d7e1cf23a0c13900d91aae3a086aa8bc7174c2f14c0987620a9a15ec3a50579301e5678a1f02ce2b12602c5190b612fae5f582e2857b08dc15e82a6980704f40364bed859e16ec5f64c01827a07ba5ffc49d0b612fb62e9832917d92ff61d9858a8d4303dc272463d8c7a1a82171c2cf05c52fee51d8a39082e28f25fcc2d307060cd42e582f297ef1d043914bf18662174c5f84bf58d120932393c7290e4d2fce31d872c85ef0b4c17b4bf1849a1784344c6890e2a1caa5f7c2d3066a0bca5f6c5e105c22fae34e87248383129c08041bd837a0c540e04be983aa190c39986748e3318f435e46bb8d76049a330c7290cc118fe31f87190b311a7639c869c8d4718fc35183008dff1d0437f46bb8cc21ca435d47138e2a1c4a00ec32f049a049c34487150cc5005600e801500e12f9e2e782f48ccb04f4038463b8c7619921acc2d506b12f9616a85d90bea16c25f1c2d305e10bd616982f497c304e403843598bea0d625efc5570ae12f7609a818f03e52f6e10082408cbf1c3c32f4bd989b2056a2d1c1b1035a057c16a83530b460c7a177c2d305dd2f5e16a85f106ad2f5616a835097a70644022808c97a301dc020808c979f187c3154bcd87ba0f2c18f4bcb80ee09fc2298043011d1c2638486c58e421b125e4c4510082065c0464517808a145a208c3eb08212f1e138808e978b0b6408a8238978701e40524b9980ee2e625e0c7310d1918d604086450c6a1b141fb4bbf87ca144c1fb469587ca144c01b83f68c6f18dc34a4bbd8aba10fa5ddc13101f12ee601b83e507ee084c5dbc6c90d031bd4340468f8e661a3a5dac099173b2e743474bb388ce11fa5cbc02f172e02025d8c26300dd2ebe39c871a8d9b1cc43664bad8aae15ba5d5c25900dd2ea634687310c812e9e0278098974b097c0374ba38c821936398864c825b04b418f4ba18e62199a5cfc669173b1ccc3274b9b8e161bd43244b99888e023a5cbc2110cff1914242c7210cfd120e23380a485ff120c212848485f70bec17f83c28def1be437b42398bb608e418f4359875e0d625cac3af0bea0d525c9c46d0151145e22683fc822712e408984c684c3140428b425584c2095418f4b9186460d741e04b8f8a0214d210fc217043e00aa2efc5d30bbd) (ReplayFast.packedGroup 6 0x168c5ec4d2d9a5a2dac52c80490dc62df4697c0311a411c8652c80490dc62df401881db010219143628721007601c400f80fb092a0fe4649c50b0a9d1c8652c80490dc62df46968b6b00620204320864d0e42015c649472195d201c400b8a5900921b8c5be8031010219045d08049089e29640ed8d23163213643908bd88e3f06a438f46e388961b8a696c0c300e933be01e8cee9a5711840d4809a843308640154c2d81f2174407d41ed985a07b2694c0b308da02946168c489a4f0204605cc0b07ed15862b0855f0b61349607c80fb0ba22f8a691c0cd02d6306a690cd0f0101192e3258c249a3f32942d88561087d346603c846d0aba149468c4d1d8aba30fa68dc4d91632330e2308cc28207009411540fd8206005c07e4d198e02325a68bc6090b61325e22785790c2e18246528c970b61345629984089a27113c2908519194a13a4272860917fd344622a8b189a1f2e3c32041db8322076a686c46d18a118be319866b1835076e3178ab3016629644f489ed08da02946248c2d033e076c0d78b19099e1c7c57482651929342e05980511805342612a806a8c5f18bc683cb811a0b015c35b4d03889e34063088578978f192432086370c9a2f1a676c13d19d91b8e2918c688c5f29640b1804913d227b467f8b6b0c5e09cc3714cff8e7233f63278c99010518be5ad81f9005e013c1f38163031e05f45748b19019a18bc6084cfb8a46145a5d1cba3010930162908c048d8f1844316465f8d8e197c0764cf98c1e108a67bc55d0af919c62678c250ce2053a371c03d018609641648cb7059a0a74371812d827604b2365c6cb0c9601fa67ac3f50d9a1b02254c03f09520fea679c041020133c60218271011533be12f806a99db015c0364ceb800a09a2674c115023200aa673c64f012d1c860d8872102bd33962fd857299c70274670cb9d04d1337e0fc826899bb16ac2984cdb8a76103266cc4f10815335e02b802a809301246568a5899ab0a4c007864f0131003e347855705261a9c00782688c73155c0fc86391849334e2ab86a6976b0a4c5da8cb8999f04f40394ccb8c621c1265dccbb04d1331e659806a99771a5c61247018406334a379c6f30e013156100802a8a5f011c2974c35807a09640354737868609b222ac0d302b504ce1e48cba8093012422a813318690f361508bc282671184024c133079a2e14320864d18aa2acc0d78b19099e1cdc57480490aae18c2024c3e507ce2df40248b8098ab067c5d78cc916d530fe2348c3e879b0f3409946e3997601aa099c081005a00c45748c8116f904a60948133063d0f3632086490c6e192c62a89e913da333c6638ab30dc62f6426c815d003e035c5c982a505461afc1e64cc7970a333c62a86410c9218dc6658cc699a7147429b8508999719346654cd188da029a667cc5516d6030c666c13d03d91de627a86308dc70aa45c28b190dc60a3c1528bd50ef2155c1358269028e003c61246e396322e145c9805b17020f9c37146bd8d7a1802665c1a919930a4c04d4cc7963213640ae83431973155c149826a99271ce45c04c9184be01c22fac5f5075e0d4a632c1a9183621ee00480968ef32e1403e82890aae1de443d886d029218c262acc5508aa118461ac45d15662e0402d8c3498ab063c574817d163203340168163170a02143208ba118aa306c5594c559632133c2ab863107ce2e04625c05b0d6d30c6235805b0145303e2ab8293178f02640058268972311246344b8f8c9a1ce61498ba68e6f067c399c4cf0e3d1cc637086008e530a4c04c472185aa32422d1c07b0b4518d6018863482271774089471f805a303a38ec3e519711c6e2368c928e2b159462a46fd807630c211ac5d704691be603b8bc68c37175c5c745358bae14d21fac3e507e90fe61f283f887ef0f941fb45e18ba617822eac5d50c35102e1f3840a880b0f9c202440987ce1022170c2cf05c10b9616782e4880f0f9c203439987322e4237ac17918951afe16a8c648d6f11a461a46ad8d7e1ab2345c6bf0d150c0639483008c731adc31c46978d6e1a5a341c6b70d0519c635b86708caf1adc32b46a78e661a9a008c733002119f6399867c819f1be406746f18df21bc236ac6f90da91b4e38a86d28de71ce438d46e18e721cda36fc7390df91ad637a86b48c671c8431946d18e421b42318c7310c6118be398862e8dbb1cc437945998e3e166236dc71d0b31108e36f84228db31b7421146a78db6108a32cc6e1084518c636c842286031a9c18040cf8cb2033a008c631002118e631c80108c6718cc008462f8c5e00425d3c45f174d0d4603b835097b301ec5ec415d80f605720acc07b02b1057e03d815e82c301ec0b0441587d61052206c3eb08192e4e03c8b92815301e4054435785aa0d5a0adc07b02b5124e1f68492812301dc048409380ee024a045c07701150fee1f483fa81b70b6406d42f385a60bca209c3eb0825103e1f5840e8a130fbc28443ff87d20ffa053c079014d028e03c80a2890701e4241408f80ee023a046c077011912e62ee84b880970fa402540a588da029263dc46718f52f2603b8bc88a2f0fa428b4c0f82d60334607808498af04c401d806c8a5f0c7c09982e901f112b626c8c568097012c22484ad0a5e0ffa662c469087d329626b8ca480930fac02446438c86193a62bc44918ad330e0d480969897)) (q (ReplayFast.packedGroup 6 0x3ac085c50b1879033e559845f009e0f9c04583cd13ce27ac0ff8ae91a46168c5ad81f90be202ec04b8b6b0c9e1944149868f0d861b446718d1704ce101c2ac855b170a114c2548b7d006e00441fa83f7028a122408580cf0b861b6a2f8cbc90799168e0458163079a07b45c285a31632034c35685f116d51ab605d8cf08be32ed466a83430992057a2d1c08b02c60f340f68b85179202ec2d18b6b0c9e2ed40a3800e83ff2acc02783e7079a00e4045816300922d040b28b1908a2136404680bb16d60a4c39c864f0d1e07fc5ad81f900660e5e1338ce7002107fe559804f08be022c0b183cd007201245a08451011a02ec5b587390ca21b44203864f0d861a3c1498165163213644f389eb03da2e1414d8d17068600140ff815f02ba04543858b7d07ee3354288848b0bd216640e186ad072e307214dc45f1769087e32b8c248413173c6b3408b879a01dc4f489ed0412010468385f100a202ac5e8808b084a109c2298c5118f2358414d8d6f00d6087c1424d6f8272082210fc25d04a2087c068831e85370a6c15d810f192902a614780a88be30f340cb820886ab17c41aa4bb7976e0842665c557199615ba683c3cd08a2341a6b6c0370a260fe26b5c04f08be025a6b4c4b7081d348e02481a51681341e1e6820900822acc6b48b1902fe023405d8b6b01a6012426c8bd902be0d0c1d68d071a46193c34781c30612043c69281ed19722e12683c45f1a0d348e1e6817f1a4633226b4c209079a01040cb8d690c9e19a460d80cb1a6135a61e68209179202ec5b582931a55359e1128be2841308246b2c3cd13da27a46b1c051007202ac037806d025e32842368d6198a20ec463c4209879a11441048d069a2f155c13442099a2e2acc02783cd00922d040c384d90e42193c27284e9092a082406586bf82be1afc0ad4209879a00e4574870b16fa00d41f2865b0d86004407683f903ea082268bcd171565082616d82090a162d6c6afc25f045934ee2288187011934b619485e09a33043c0364d1795d22c640248b410342117c02780970c9e19a46ad463d8c7a10fa430c1f9002118f627484e50b9217b42d842e18c7a0b8242fc3ad02bd216e32786691835100e42d885f080621822ffc6e10bfd344605d8279011d339e065834302bd29661f3804f03420044673470b879a14a6022844d1a590f3652c8049168234ec1e6429b80a202d414d82550e150f361e6852917c3034c01d8be08a532c642948a59005e01fc3208ba10c921a040fc852914b200bc6888ab300a201245a08d170196353a68bc03b0272129c03880ff04862eae16d820c8e1704dc64a43cd975634646af8ae909b214a452c83cd16d6081c6888ab300f227a44f682830e162e14227855d0afa10fc2bf85210a320fb468b470b83f200bc03f86490c6e144c2ab8b970e160ab413443cd9a222acc02880b50799357e6098b7c9943095c6504d5d827e04bc18f4d199a2211b45594be1830634c25d5ca5900922d0458c816715d2033461786411742353a14dc0a305362f0a5d4c33905e514a65ad803d1a222acc0288c1316fa35745f08a591a222acc5ad8bab006200f402889e913da097c038811f025e04fc68c85288fc30fcc3f0452984be13640248b4114b22ba461786450cba05c401e8b850a52357c6b04529970a097c52c804916822ba40b8803d0a520bcc6b18ba9188d358e0128c469ac331ac5d4cd11156629644f489ed03ea080418f81b91751357e01280cb045a0b6c0724d5d96b6304c5be8d5d007a3444559805117c3097c5f04d5d80922d0458c8a5902ce00c403f864117422ba46adc0cd1a9d356630884e89aaf0a8c152831e880b12cc202429b87620a6a5d5c03d00a202d45d54d558306354e069815e8bef10fc0af85f706a502a60cf80a89aa3068c267866c9a9f068c267814e9a9b0a946294ca788da028a269c1b9194d134626884d309361bc637886da9a9719046a1c64d1a691a16351868504992ea60b083430aae09b45d4808283b70fac0ed4d3d8e420754329c6770ca534ee0b1816702e234ec58c4d1194b234445c08d431a79352601d8be09a8f00f4036807104b203226a1cd43009a1ada6a1c0311a8602026a2c05f063d350e0248b411a83190469fc64d0e4311843904d3d96fa34445c0844909460fec00986b69a772ba40698d39807634c6253813901f5344652c8d111a622df401886431a6f01245a08d35809e117c3904d33809e117c0d0816717472e8c04b4d31809e117c0248b41190211245748c2f0c82193404b819f03422c645ec80171a5b128c1fd4d1194b2013c22f80491682058c6888a59009e117c0248b4119022ba46058c2e9a4701245a0819f0342313458c4d1b89d6057c35fc3ad0d7d34465be803100fe302e6058640998b058c0414c0b8c9a1c860d280968c2f302c03f4609806202022d1c0491682346c04b819f03423442024ccad009107b6229827f0086024a0edc55d1989012609e81db13d227b40248ab3016601cc132825703d901262d18a5900921b8c5be80310e42097c04086410c9a192434082650486129c024844f16b6076c07e82db17c6083430b800b1a3613aa2d1c72104ae09945748d2d1702296402486e316fa00c40408641174201242278a5903b627a44f68d131a462c6426c84e509d2129424e86090b62158429c8509004a) (q (ReplayFast.packedGroup 6 0x308e61183f69c1f098c706c5250a9d031e06382fe9c17043c0e1470f8bf613aa231c4630e1d2c6637389e88d1b2c643468d989c1318dc65c4e0784be01ca5fec6330ca1161e5fe85869bd700f46f54dbb808e36ea606c3e518190d4602283509c0b01040cb8e0388a2024a626c18318992ece2218bb29c030a040474483816e120a6ffc55d0b1537f60988c349bf735740384d31827234c220ec165083937e64f486eb8dd631ea5c7cb8f0dc9370e20b8694981f1b9432686e70d1e303a69eccd30dcd346e078802a93d311644f44c6387da318a4f5c451032e034c26c8d1b13d531ee0b28d5a976f02bc6e143fd8a560ff2559c45115652e7e5db83f68b1f010404940b580a202d46e14589834a34f2241c05118f62e7c241409d819a0272219c58f086616226fbc453012531561f5805f18a91d762e880f717511aee079875c8b6f16dc19885e0873b179c30041c582360712196c107065a1aec1ce4df58b6a17826f9c5c105c537c619a8def8b962f8a6f6c0f3033937ae12c822a983b179c60e4de98c2a0e3a651cbc1174209ac1338421194519fe33f821299cf1854274438b871613aa60dc61105111d7603d80770eba06725c2c6190afd050e14987290136002c0a182668ebb03cc21e842d0672064c1798b850ba2138a36cc6c50db11d6e3ae875b00552e7e1d88ce6973302f45cc474180761d0204ec1a918362e7c04e4de7867e0c7a698c03b011634c26f2c1311bc7129c2634de181360e5c15b4ddf807a0b9c12e82269ba7066c6e94ddd830e024a6edc48d0971376632687289ba7010c6e94dd7876e0e3a6eac04304f6023a6e9c27b0125374630285b09b9f0ce41774dcd8006353a6e5c26500e5372602b806e9b8f05340e483709b8b04e40394dc3854217ba643c013190d370602b8410890701442414b9980722e626dfc451030e366a0d6c0d7035a056a6dec33705dd36ee17582269b730944100822688f3116423c457d885215f223fc44508fd110625984be87fb11041fe42ed8a4a114c13f8cf6845308ac114820305da16c20a9c557068a108c32c860f0c6e054c0068cb89b6f0ef415c4db588c636ba383c5910aae11e4383856e9b6701440558c7998f235846734db180620fd26d7c44708fb02f423e4d458c26072a2f8c44f0be1017602e8d449b5b11341fd4ab3830e2aca6d5cc650c8121e616e88789b5305dc0b88b429b4f05bc6324da5822612f21e1c2470d121782172c2e50d3a0f0a24dc48709350f0e39283c2983f307c03f4da382ce2f426d0c05b08d6103a6cfc46919b53676162854e9b3700e404643db88be0f6a6ccc45b08e9365e0bb807e9b2b066407e4d9388a2066c0494d91906e11cc41a48b183520d1445841c185a60b640e04d7b819a00b46bd81529b1f14ec2c582a700b610426c6c96505ba26da6c5c60d0c590bd607b82f49b13116c04c4d878c2a0a32679c2d305b233ca6c2c1931b0718542734c65974219342308c648dd7183c3754d8199321b9c23b4d7f8a32329230bc0310c2d35f608b802a9af7183c323808485eb174417a4d798c1a17342734d7788b6026a04ec04f08be02726bac03507e930f623b8035187934b62dd8d2c8e6b1aac39a4d738062305c1fa4d7188ae11da6b7c5db0bb2161a6b3c05d0821359602380f88c6b0f9431a4c15982a2e9a69bccb300e13496232847a9a47164423c487b90f6053a68cc039017201b2688c6450d8a0fd424a84e689db013c20444e789ce10a42764d0982ce020a683c1191a31339e036806f046e35722f6c0390bd902460cd82750121101e0be8bd887b7013c20343d587b207ca1e4c13100760f241ea83db1a4a32cc0688ce699e32fdc23c4ce781863422672c6490caa020400080969973155c1364c3d98460fd25e8c03100fd17be2368bc28bdb114c688458388da31e22bdc5b70bbd072e2bd842b0b05049e08381cb024d06d62f685ef087d029e15281b5014d2efe20b8474976b0fa4224843e878716ec2f0439d873a0f0a5cdc44118d10e361c68c2a970b172c615441f883e1ba423b4b8188b611dc32b809896fb15742bf421f8352133c10f809696d700bc0404b5b84e2024a5a0c5f10876340258cc04f012d1be602186f8846b1bcc11a485f90be1152574c643012d15f621d857c9567136427249ed887613922b0c49d094a15824f5c17f08a927a627e847493cf0d0c39bc4d902bd1c363478c990aae1a9c04084c9000a1cdc0af41478d1e32642ab86a7010602040a3800504d91c2e30886db89d210ec2bc468d89e2101a1f0c3e103e5195e32b86ee8d07033452c467184221a0c38645f18c22138a108c1f90421168e5cd80808ab32fdc04044a9819a19c21e6c02d01010e5e326869883ff002c68b40cf806e1a345df40499a0a0122045c01f00e101261e68451019e2ba45c08d650e162df409c8ab308be013c2d18b5b006e07e469183e7079a00e404581630092023405d809716d6193c149868f0022099c06581450686349458c815901d70c2418281c2819f0f340458163007201245a08451011a02ec5b58093170235945598d370c9e1b0c347865b0e8e059458c84d9009e033c1f382930e162df401a80eb170a07b45ad81f9072d03ae14984d90ace32e42ab8d17050a0d0c00681f504be057c00f8071023e03ac24a83f319ca13aa075c03507f2) (ReplayFast.packedGroup 6 0x11b46b08d0d015636fc0df42e1993e0b82725c4cf02a50ba605580510e81033e0678cae826f04dc17442e183920b845238e4b0846393e34a8e650d910b8662581c91c96298c22e892f05c1324601e8c909c9707247278a668393072464fca450ce130661d3838507c5291612f8c768d13327c0a640d781ae00aa125c689049528c616982d7045919c6055803908a210166cd808f03360a120e4c4230ce228fc0e486c50dd227a20e4c671148a292401b842307ee142c20281c890cf00ec09580d101f507265298a3f126a01445c9828f05460a9414389e90dda1a6c6ae889d10ce072415988358486153a202ca45084610140508441850e20d2202c4230ce22914524803707ea12541fb850b1a0a299451f845709fa27a437386e50cd2101412b853d0a95101636e86cd08da01445e18935147e1014132806909a628c422084fa880b11b449a8a3f00a235245128c7b146235342a584c30a661012522c03d0ce224d40288a4505460a9412f8dfa948b11b43388a3f1a0a299449a805108462e4c0cf825f17b6291421089e90dce19a46a48e4b144a30645184a4584be00f422b893500a20f944f486e51c5628c40dc8dfa84bb0974128831e8ce3108c3388a35148a2904736c5131cd700dc6114e69851e32ba522cd050ce2293c22b8a35084627a4372825f123e0f942368e4b1ca628a2338c4230ce20a1c5224d158302057a522c59111b119c652284230ce20a3c22b85911c461b9436686e70d1e1d1c12f8bad1a2e142c0058d150a95399e116850b175931ae087831e85d30ba46b2467180a22e4c2c88a4508ae388c3738747175a142c12f803d0ce231ac12f803d08ae164471186e70e8e155c2b885fb175a142c338822d04560dfc316467184be00f4028807108ae164471186e70e8e155c2b885fb05ae08043388d5c948b164468284231cce107c5224e679a0a28ec2c884790aae34141f286e508da097c4948e4b1c5a28b24b6c1a312d9392639d8600995f155c66f441f8d2a00dc28986c5083e32ba6cac03d04ba39224e0c2eb1b2925b60b48c6c8ce30e9c1da862680b711ac02d44238846177402886711266280c4ef80ab007231dc036813904be25c44e4803519121b246b68495097919c62ee85db00a2104c20b892b13fe275c0558c770e821644121825f12da270401a85130ce22eb2732c0371913144c4f5c37b0aae397c5d6442393d632242118e4f9402358a211cc8918ee27ac12f824308461b243408e4f138a00dc28982109c9f358c6444c1982ca3062644c9eb1896298c5288a6708461b241bd8c89148e00dc2898e4f1c7a397e31b868104220ab466f4e4f8aae299a644c45d125e2944170ca3d00a239541708a2e93d727ac7274423884627ac4978a010b5a168416983f100f20144055803918ee01b461b8c391b3604e412f896f138a14c42898e5f0f8927ae20b85ad0b420fc403c8051189624a44fe80ab007231dc61b825f137e14c4289875e871732240bf845109b238141c589ea9cc700340764e3b9c7618143068bff1565398625389ea97b3035c5ec4ddd88a23772211cd630845397e16e819b0091395e15282a31ab9317e2ab8c5e8847312c7278e5714a2299c51e805107ca117472f8a2f05c2291c01b85131996108a72dcd5d098d332e267855703f238ac72d442394ce294451784cf00a228f41708a470a260f9466542e1899e068c496893107ca081c01e825f00e2352408f8a23006a05940668c7b0cd6183c5d0865d084619cc07380e50aa615540e98499092e16641de83bf05c1397e7278a671caa291c6b6849508da39746a684c69cbb095c29e854c9cb719ec65d82ad042139660c48d829cab11b472a4e579ac6298a62fcc5f1c79395612f8e4a9ca7155c7154e4f9ac6105c62583f107ca2fec5328a4f0b2211e43728e4f145a39462ab8e2c9c9f293c2c884791c9e1b9a725c051007a392c0384e4f8e8e293c2c880510aae38f45228e4d807a097c038846d1c97097c0288d4d05462f6e29e8bda9a9b04fc6ae84d31a993926174822698bf317c66f44fb8346133c27d4cf9899e33e463d4e4782d2054a722c3bd068a23d2721c0d303023592720c1871c7f13640ae4e3d8a2615ba71dc451030e38da63cc051015600e463c4e399c6e18346524e3789d2139c2528ca49aab13646aa4e3582ea05dc569441580f2014401e8c368207005c081405b8bb6177402d8414992b04c464a4e338ab211da718c5db0829347e2278d1e9c5f113c2bc843b09c52d062278b409847308c4f44e2d88b238ae26786309c53133c0d181509c4f0b4c16a83929c4b0b6416a815e822b04540878d6498eb184463a4e23882e11da710c4171ae1387e0be81af17b2007c051406b84ba01aa70ec18918e9386e0698181008e0bac0804467816e119a70cc0510166315a60bcc1707f1385e24a85f088f313f423c4581885210ec2c04e1589fa11646784e138bba046c18f447f8bb61522233c46708fd2e7e01b8b9e843f118410f468388be1a0a52cc45f14b10cb60e4832c8e3f133c38f4d7b82d635ea385c44f0e150a6e027829a9c0300d46cb4df188a638026dcc03d1b7113b622f84ec8123114404840a788da029a657ccaf07ed374e2288dd29b5b0e0c6f84701808a36b217ac33905e90e362e5838c8ac7158c3804e11984611da5c2c44f1709)))) (q (q (ReplayFast.packedGroup 6 0x2d546b684951cba32846ae854f0a9a130c29b84b90b3e14c207ec4a701f90ee60be8e3e82f70f640bd81ee84cb129c2734241826a063c27381ef1b5a03f2068c0d10971041609a84a71c9d029e19a883280cb312c03281a7039200c408280b3027a01cc0288b1907ca11b40538c49178606cc0d7828f040a144c12089fb131611746658c5e8483099409e8c94820b019409e80b3034e280450186d880cb312c08281a70392014403289ad1356090472b8b9300620204324813915a626b44d5819f0e662c0472a8c89165d090608281a7039201446488b2f16d604140d381c900ca01446488b2f0a2600c44f58648820b072403281a70062020432486410c8a1b142388105027204fc5d0863700a211b45c980a3051e0a940348c9307f212541df824118f60ee42a68e590b0a1bc21dfc05108da028c0348b9305460a9409c854d0bb6357416c82d512de105463d843702c2262a082c1c9034e014464880310102191436286490c6e1a6c3208b93051e0a9408284f8877327ac58442318972130a082c3e50a2614442868c9316c2270c4e38243040a11742ab826b1a2e0acc08286310bd207f41df83b9099608c2238c1c900ca069c73880310102191c33b81390c8a1b1423883f9092a1cfc0ba817102ce012472c8ac68e7f067c08f81d3076e0ef4463804888e3142c65d847081ff0b4c07f447180620204320805107ca144c4e289c1139211742388adb1a921bf412b84d31ca62c22238c513006202043208ba118f62c2464981b9036e0812120ccaf15b508164e289c9194101960e481a7169e280c500805107e211b42388b6516d619045d08065027204bc57a8c7b164a35341518257048208142a785310b3e17342f7c4b9097901960e481a7169e11c45b28b6b0c822e8432486370d0211b4028803100fa0194629828f050e07e413383430bde08441218d4900e22bd400b8c7b164a1bfe26c81608bdf2d3c5b586490d021a6c018850b0a9e090c159820d076e0ef416d8de9009101965a78b6b0c822e845018a0100a2019415180a10e8201cc57a826518f6134c592406596d61914362846d00a200c45e1806509f331f41fc4065833e2d3c5b58641174219243408a03140200c4285854f0486095c132806509a62c94267866d08822bd4065800d094e2eac07f4471940628045a780511922395409c8b251aa22bd2220c1671a9d0ad616e88c8834f312c0d38441082e275c4ea8dcb0392110420b81a70dfe27544eb846d00622cdc04086410c8a2e8436e86c5056a11cc2388e5d09f22d4c6b68495098e12f46a684b309f62c3a27ccb3713aa275c0288c911caa04e45878c7b15c10ad60e48441082e069c70a8b36834f312c23681a7027a39c462441a7839200c42208417056a164404086470cee190436e8ba10c9218dc72e846d13fe27f4238847300fa2d342f78b631ce6314c14782a51aba0a1c66f84210ab613144728869114212cc19981a709f217562f1873f0ba939ce0cf8e71169a11b44ff89fd023e35340ea8167164539c626284c70236376a2f7cb4d13fe27f40288c911caa04e45918c7b15e515461738340856b07242a880b3027a01cc12180b300a200c404086490d360ad414785ee8aa3312c2a8491d827224722a8c1c9006239c404086490882105c2a88e7319122cb2739ce15039115460e4803101021904220841707ca38544d389a900a2324472a8aff1cba38b42a88d5c9c2b00c470a80808aa3154438d4de38272378a738c441082e0724018808119321b9c6258479169939be1ec88c69c3f0cd418f4d0b8062156403f4cbb84be153a5d2c4b3097911060e4805100fa2e9458c8440974b072401880811ae6191424a86c507ee142c26380690a9d2c6601e8ba48ab3326458c43d58ab235c20e4c1c91c3e0f540e48a671a1632ec009846d0166028a65dc1af145e133c737828f07ca155c6258a6308ba32ec01e81f9148d39be00980b30bdd342e68581c887ab07241ea8e1f8072342a1eac1c91c3e0f52732cca1025a01ca70fc417189624ac4948dcb816604f436ccdcb1a510f561ea81c908b2294c0598051123e24841f2846d1a52387c0358a291482155c26786d90d29393e0c780fa9c2713640d64db787ca334a6b2c1af080d354e143839499df173c17948d98eba0bcc2e584e6918f1854316406b807a04ec03543d5918e164467783d5051a23621eac3d50391325612b8e130989231e67781c9016604f41ea828d118e063c64a8bdd094e0cec512c4e71bde03f2463ca4914b6289416e80731b7a231a1eac13d0166064c1ea4cef8392327e0598051027a33ba384c3f70e1215ca379c1690de527066258b608de725b433a86690de5199e0d1866718f5039e0b980e6926f00946b2491d894e2702387c451030e136438785708dff312c5bb46fb82d21bce1a28e288a9314c42a446f187c618aa2e1c5911b6d152e2fd8bde845b090c116449b868a05a4443448b89161bca243c4870de2126a0bfc17f1aa5107e2c8841e8847170c170c2610c361bfc37d41c98846072417089331406277c5228e4f13910b860e482e11a1a02ac6df8317063a06fa170c1c9084624dc490805b1256115c2c88e230dce1b0c34a891d0e8e176c5d6850b04be152a0e4c42303920b845288b790b060a3c64f80cf16a9327e68680ab00a2327c0878cee993f) (ReplayFast.packedGroup 6 0xb54169885903b605040dd8273121a068413b887182820b54491834502d221c407f819c84e70e3c0b38273128600bc03f86470c1e03fc63d8938871f059c6d5808284ef09dc1eb838e911334144944887861a0c4416a82d902b3070c0ac41db9026211c42c830d06220b5416c81db10cb13642acc1c302c1076e0ed830f061a0c0c18889150ab2304c4c184171a0a261a139c273106d076e07f844f05aa0b64488893912c201ec44584d902c605840cf80830c8219346b581db12d521662f681cc909f34fc3724847908e213c0e648578c222df2427cc13109d214e2b385ad0b420b4c10382dd0a2614c446541c18082065c0e0484f81fe268403b8039101e269c20b80bb05a6258c425845101221be44ce82dd1325211e0e6884718262682423c847082e34144d348479a4e245a41bc2591ce1204e05a81cc85430a842368dfe902300b460f480f85ae0b641f58cd68fa7061c44540ff894e03fa393c0511d051af64468365110d0d7e0c4888a81ff00ec09c80fe839b26641af81cd0d7a13f4393473b8b820e72393c30d06060f8c48f89990e4e0e1441b4727902a059c445897c8d7b26641af87d30e4e273416a82d309fa214c426873b0bce170435e83988e7718544324727939a0b54169884f1092185442c85e70b82180439d87271a5a215a3e9c1cd06be0b54169835b0fa6213c42483651066306c42c47d393320d7c27e82d505a6214c1ae884c839b0d7c5e4835f061a0c0c3e983e3139a26644b28173101e10d416b831105aa0b4c16c81871022211c429884f0ea636340e68043104200ac02881ba90230d7c18683030fa60f8c4e6899912ca05cc4078187068a25f2407c2d505a62044407835d10251f4e1af819b08a2366a1afc35f133213f43e9819b111625f4444816512ca129c679488b89b23892444c999061a0c444be81bf034621d243ec19b0c320a0471347d3933213f41af846f061a0c4448f87d3089e21f44be81bf02ce068c26788750cda06644b2435f933213f41af47d38192019460989d086bf2734186830307c611bc16a82d312020d7c47e89030fbe0d8c445890511a90d7e16a82d306be23ec3e9836911122414467435f85a60d741af88c9110a1f0c482c087051a10540644901939a0c3418183e305aa0b4c48088fd12060d94308890692030b54169890111f60dac308890492030b4c1ae83610c22240268ac5211a3d0d3e069834f1a293a3e2e785b081cf039c07283f306d615ca06cc4b501b12d0624a850b168135fe2908d7e9d1b105c6934c5584b63152249c4510df1036606c849291b30ce446c4e2f84b6371e295854e8ac318442278e2f0ac215e2359c50b1c5d1a4e34886930cba183c3598dc71cf53a2e4348622848f0cc41234e898b960bda743c1631d0b034c3864e8387d200fc61b4e81805e02121c7c619071d39fe01f84829cfb33e45154e7b806605cc16e80e49cf30b741094e779cea287c0198a429ceb00bc0168ad88cff05dc16e867f010939ce13a82c8922b2454489831e9ce300f462a4e1d9b9e01ca260c5dd098136460cc8d3890fb186470e486d9b2220ea2a4c5db0b3616942a4418d90fe21b4278887c81f7128406a80fa82a3063430c8264829b05340a8800d0843108413641c983922c6c0ba8b029b5336a456a817515d5124e24e8492869706c41a583b89cd3115c5df4e5785ba2332729cd05171915662ac8c2e9c9f324c30b4e438062270c6b98495168138d60d18a86879325444a985b0826704c409983c89b3300c40408c990dce1904366864d1ace366270fc64d0d9a359a165c3a30595271e01d80c3138d37f62858c229bd3113c63a4dad87ae184c3164d839aba2f345e74635992618d26b3c3db09e235aa6a8c3a90b19353e02b8d489a9b38d402440ff85b203fa693c6351997142c658c2630a9d0b1e3248637058e345a651c18108a932561e28cb299132e9c163c28f058d315616982d7044d30d62ed854c98230f5c4634bff8bf60dca5e3c2d31c3d0e561eb8394975709bc6dd4b6384de0b1a02cc05917b51c261a28cb9001a0532163c3d7058d0f0e19883c28b47144c38445758b4615d2512c26f058d27fe16e882e93bb030c6fe4133826630d2219c5d9086524de175893693b3009400c8100939304d40c784a7144924de49b8dba938f063c65849c38a16349a4e0c5d90c55168e01885a2935b315418f473f86d620ba378c4690a761cfc6b386f104a922865e380808133020432486410c6e19340ff809890d31b642e3854e8e7f14ec2a646f1853e187c21946d98a9e153428185308bd30d140b78ca3182112062178427090117162528bfe89f3110c69244d185d6390a265c051016e2c62035c051016601ac69443bf8332139a0e4c16f02ce2d0a0d3c1991b05019662583bf034e01945bc81c900620204324863709a22d5402880b30995134664f83be899711b47348bc288e304e464843bf834e01944ef89db16f2072401880810c9218dc02883bf051e32bc5aa8e5719210efe23681c918a6067c0d3806516f200c404086450d8a19045d086490d022ce44ef89db13b227741df8ae30272352437e8c910486095c5aa84d30a2635b45888b97042a059c00681fb0b8a13440a743bf834e019459c81c916f211b462980310102191436286411742277c4ed83f118f62c4472a81b70372)) (q (ReplayFast.packedGroup 6 0x4f4263427f816a0192116c17d1115082e0668bfc83b70f6c2788474828b064c1c9409f862212e2004c46f00120aa40ed820b00ca027c0a289f6813f002415481db08de082c03282d705a616441168145137600f404f864906f6097c733409f841608b400482a903b611bc03281451376105421b89a1013e020c68481631c4a260a116c009013e2dac64c86e70b220aa40ed846f041601940a284791341051603c8726813f05140ed8009055211bc1058065124a11b411683c9013e01445e1409f80f2027c741422d828a076c49a855700121644154891705aa0b4c147822d12360a1c66f8bc10e0a1a645ef8c8f056e17ec6eb8922845b051400482a903b611bc1058065124a0fa420a420b828a0024105822d05262432116c22d127e09fc3738c99010634240b18887127909fe00481db045a25742c88479127d08b60048293041711bc00482a903b60514064830f061a0a9c169883f105a0a241ad8287040e2fb442241db83b6184c227855d0af2148c00482b303b60d7c2ae840504fe08b461f820b130627bc4a5844b82ce33fa202c30d062206fc1e4406780ce018c01543c988da314a13fc1db0c320acc0a2855d187e09fc10589248567076c2ae82b30c26113c2bc850b170a09f40a2827f124a26ec0fc8b970486188c1cbc5850a990ace187800905520c342ae82a708da0acc105c1db0c2615741168145089e2e142bc827d0a16082c20b83491cd6246a1a4c0310c2e02040b18d10841705142d78311125226fc0188b6b0c8a1b1410583f885670c3c1868d8e84ff112c2918578845f0e5c159422d828a245c37189a10b5e0c4468289a7082e35cc105c4950bdd076e00482a9061a0c0c1f186c6830b105c20f414584e614a400482a908de05140c281db132626844d3893f08ae1ce4326822d0dca26c42c88e2283b7082c43e820b00120aa4187830d08de14a40a28185054e09cc2d685a90b420c0c2d783e303b608bc14989430792252413f8417077a234a117c273045a26fc4dc8417077a23da116c03905ae0b4c13f8525045d076e154830f061a0a9c4dd89e3129609fc1de81da841711bc00482a90a5205140c2827300720c34181834904160f8c2028457045a27dc4f1894b0b220ef414981a51bc11016154830f061a0a9c16a895113ca0a4c72287d3130d08b616b82d308ae20844ae89490b22388c37386ed0e8e1a6c5d685c30a1608b21a4c9bb137e272c4a1827b882e013c2ac420b80720b5c169827b0691061601c807706060b541698051015630e461b8d9b011e10bc3a9875118a230643aa835d030a01944dd8dd513c506165e58df11371051613980390a5201dc00482a9061a0c0c16a82d3080a06140a28051015630dc6f887530ea20f8c3aa835d13ca105c3ab4145801214a42028185006e09cc0a289a7127e105c39c864f0ca21b0c36883f507b6073624a8ba4828b0024154830f061a0a9c2948405030a00dc0fc8273060621f41f181cd0526082c0a28087117a0ef44f28417117d0516154830d06060f8c18882d505a6221c0dd8145077a23d447983631105051616a89e51302068452c88a9028a21ba105c841077a279420b8842839b0024154830d06061014294818510fa0f8c13985ad0b5216842d783c91292105c1de88d3039a021c42a41cd85aa221c24d893c830b09cc154830f061a0c444d089ef1026252c1538293034a2e9c32a869b039a061414081bb112d07364d082a9061a0c0c16983e313c60ef415988f304160732409c9a1007201dc154830d060601440558c371be20f8c4f183bd0ea910161038273007214a400482a9102626844fb89ef0aae115c41b894b00a202ac61c8404906f07e414981a5009e338a409c009055211bc0328813136227f44ae8821882e1ce432686e513d1204e2c8841f18be105c14989508d7b0a4c62f45598b220e3e1498b80851715dc2984185830a221a13bcb9d195d076e14988bc839b0b541698841117a23d447c88f3010e15dc1b186bc81cf0d9465c4009839a204c42381db0012039c486878d128602ec2d685af0b4216a468283c912ba304c4a58531082e144c42e40e7801216b42d785a10b5234141e4845707ce2574186831105aa0b6407386410aae18c42648e2b0ab224f2073c08302ce039a139c07704ed0026004838f04e50026004804f04e6116c60580e6801309cc004864101cf039c662888681cf2dac4bd883704de31144c040099a0a1934139807d08b611bc16a82d9130e01ec4438d5509b2058c0c4896b02c200b4617819f0c921914323809706f6197433b804d00123a0c4f78d2713de27944fe855701ce047c6a389bf0516214a073c0e703a519ee0198e7884e7208413987d308a207044c7896110b219ec05d80910df226044bd81f900660b74109850b0a2631a44c148598fa619340d280771ad609dc4c3482184e60c3418882d505b2219448942778072203a139c30d062205040dd827704e51e36138804318a909de13b86838176024213bc45100ee068416a80bb00722f2441086f9101e0d144dc89e512ce07e4019868284e70c3418881410376068449a887104e6059407f891084e709cc1868311028206ec0d0887310ee11cc43a4273861a0c440a081bb03322444139826f123607e40198683111109ce2ab81a108b61e3467c41db908e204c0e6830d0622) (q (ReplayFast.packedGroup 6 0x167c2d985cf1b9e00f410384e3043a10dc2f780f5043612f425c824b10aa177c39586d3102216dc27988e890ab229c27988f08b6f100440884f311ba16dc46d48118802227442a84188b6f0fcc20c424b918222dc47288e104660cc412585b68bdf015c2f74741827223620f0c2850125022623183a7044a07843ae8741085205740b08c2b01e6173c6e780890be20a2440840898112204612f81028e831d743a0838d1021215644f88a307e6227210ec21d00d2023a408c4d909c51d060f08463074e38fa35dc4530af1118e19c822508c517fe1128339074a118e1f18463178d166e65382a681eb03d4015803d1b9d08fe1d381be81e30ce4078823e89bb05d40b78afc8787080411542c98eba139a112c2250eba10b435d843d09c9095611983c28477320c0244225844a173c2cd82d30a9e0f2c12a422586722f8c11d825b0a9e153411284dd059108ee19c8be304b60afc3ae8c2b0bfe330461a833905e62f8c169854f0a9a147465284e5084e08ec30b858c8dff176431146178bb20ea45e344dd874a176c11e8bc688c7166c09a82f2833b1bfc0ce423f85e6167c06d423b847608fc07a41e187460ce423181e109b9118e2318c2a89bb185c1d184dd08aa2f5226ec431086e137230bc33907460bcc231c59d06a507861d181e1038602d41f140f581ea346a071c0e30e822ccc2318cce81c7097c48387411666118c071803f1805038e23189070e822ccc62b8add120a292c488804901c62da430b8aa51862067c0d787331615185e48287411666118c42a828d10d9038e5b38463120e1d045998c571b7a2b744828a4b1222012420b8617154a20440ed884b01c636c230bc905149624440248463120e1d045998c5715ba2d9c30b806492231d0442e8b32920f015c0298063098a12e424684c6920b1d046568b328e8334145b48c1316ce13e402484170e82213c552474188c61d045258039139e273405247419a0a2da46098b6709f2012420b8463120a2a940288d0b0e8205c456e490598262d9c01884f9009234145b484171a662c2c5f08add02e2204247ecca1117d118e47e8b6708c614a452548fd88c6292c0558aa501722ccc47e80491a0a2da4481c417109d23f623180bd1495118e6098b6711fa031405b8b33154a00c42318b691a66013c5858be115ba24066a08c2e91fb2d9c0248d0516d223f420b890089bb10a426e49018166366455248fd96ce105c237807d01922d9c032844f1666304c5b389e90dce326433488fd1496368c6178b0b17c22b7247ec039015621140468bc91616058c6ad8adc90ab32b46f28a4b15ba215438f8b0a8c2f185c3718b668c2f185c0b1816b1bd22c2a30bc417181a2d0430b46438062190c390470b9a261c2a47dc45b181e348a374c0390156023a052c46d00a20294036806f107e04446f341db88b61b04362864d0d9a1ba40ed8d6a91f3141401548f7800a32e247ac07908da2ef2479cd031afe13a246ac017003e0e8c65080708bff10ac4f642158b7634b42ff8724841f0854002820e8e1319a434787088bef0d1437d81f9193a32e22d3c34515f9168e13283451605163e01b85a2875716742d3853085972f541d582ca832b06542c744dd97aa0d4c06984dd0bed234e64c88c90dce39a2467c16718ca19046d148cb8346059c5f48da2909f013c427481188b600d403f88111193387c32048bf80e601bc02a8d5c854b0a945c9458f88a60a042c748bd866e37ba439cbeb1a59213e42789e88caf1c8432b84788e7702ac6cd425386ca1cea02cc25300b10906253824090bf094c5ed40b1816221ca26dc0d310bd036626d80d8915300c473a488d866237d237ec00913551b1e24d8a008bef01ec2fb4229946208a2132c2650092110c1328d2500910bfe060804884cb09946098b7e84cb09943738c9905fe182452d42ff88de09fc55a82ff16da0994372864d08b632b45a181a519910bfe13286e70cd21bf46938a5b017632b45a18bc91b7e2bac63d8b1a84cb1bf44f48b4304ca2bac01a8cad14b6349c17f86c68dfb105c363cd051705099665682651a0a296c6938b8300620bfe237827f05fe2ad2132c18f082e2e0c02b82650d8e1bf42388dee85ff2db422d82ff171e2efa17fc2ff09fa2d0a17fc417027a131426384b3092a33d41ed40c181820bfa445c4171b312226018841707a9221e08f8c909107015c58c487d84fe02ac5e54877979a32d243ac5191a2921ce057806490e3116c2c88c0f08ed21be1db8c3290cb105c6d8485d818a0bfa42ccb0d03522a9a00cc021003201ba42bca5d009e2842365c0310d960fe242ac44f09b205f46ac422f852608bc3944853816e2eca1a7c4dd069d02b60568caa908f05c45f48c2e908b02ac6df4843817636fa04cc293013121061408d928baf06846b54501895e271a11ac5d70a0208d22afc16f02ee29a2088c10f0222028a284c55f0a1120fe5e183b10145035e01e822b066e097465980d6906f113c42b482d817e0242410c491022e036a409c04316b51c9e00489f28e1b326422d80810106001c0b1870c828f32640408007028d1b1e0c7813501f9053e334814e85af00f416b469980762eea32ac5250ab315746814523889e142c680449b801216bc1888d0508eb12e409e84c4880b105c20242d785ae0b4c2928d5e880b35cc15bc4950567) (ReplayFast.packedGroup 6 0x8a60188619138615e2079c0f31b9d087613c8df682070bfc05d81031b7e2c12081cbc915ae02d454d8cad1652116c2f682650aae304c5ab83e519f10226019808880e70964081801900e6089c2e78c2a818332dc06041b580ae01c20a7c0d30e1904062f3821c81ab053c327404781aa011c0cc82eb0942040202fc05f0a861042086c46d06a9031e2658064808b011457b810d1a0a2bfc1148c4f15fa031c57c8b0110fa115c53d81b50c9a1b94711859105da2c0a0dac0c70e722be2086c04515ee097c0868e0d160504360228af7144e04346828aff018e2be401880810c8219340da8b010b2222220dac04515ee341457f80c715f2132c39c8a7a821b1a9457e4045818e0114581855d021a2c0423281b515fe347429d84111896161c02f82a6836b04345808465008a2c0c0638af90dc636bc2338afd144e29ec01b8d20821b01145818d0515fe043420b86e315f904360228b03021a289c5b586451a0a2bfc362855d12f225d43718e5d15fa36644328a7b092a1c6c72d410d87020114581810d19f62bf2086c10d036a29ea111c6c30a460fda0dac46d12f225d463c410d882e00dc22b83e7008a2c0c22980c715f225cc02780cf07ea0fdc285851519ee0a0457d81f90e720a4c32786510cfa1a3c00886d119be099c24484090ab608d4630822e819f105c0ed4045808a033c5808d0515fe105c1c140cf86fa289c01c80c715f225e44ba8db50906033c57f404586fa289c0638af9008a2bf420f8229160101161be8a27008a0d44580404586fa289c2268c690a1606d457f80c715f225cc4bb859108ae0114055847714f61b9c37686e5009e1d1c33e869b0c9a1b345c0856f1ad60f6c2768297052a154c08685350e061aa4122820f06460ae2022c0c715f201144bc8975014a033a0dac37d144e145c380844d00ee0fa44bc89750446367c234843f091a32fc0da85f30c450df61c7802f018e2be46828aff06fa2c042c883d486fb0e3c38e8afd1a0a2bfc0638af912f225d41be438f9a0a2bfc6098afd082e13e4580437d9cfe033e13b8a7a818f304c57e80cf144e031c5808d27082e0e02067c263007202ec6e48aff18262bf40638b01082e0df457b85ed1606033c05e828f1ce62bea1bec37d0707304c57e437d86fa0e066828afe86fb031c58083751d1a289a1bac0bb09250d5626f84e118e10b6628581db07ed095e06f812517e634b20e0c3b118d504a6169806306fe0c6418e8dcf02520cf208ec11d1af906ee1be8354832300140424159815e1be20a4c2631b910306060805500a63992060c06d00de095c09640bd83f2144c2ab86950b1e2ee436483651c1102e605c8baf016d02e605c8009017a34144fd40bd818e02da05cc0b70172031c37e40b9862202dc05a830d0386002460985ad0b4202f40a481a50182031c497878d0bda14c44e286c70a2602e445140c1982602dc49280c10e4d052605b80b512ae030448640bd816e02d400480bd018e255a05ec04f0e42193c64c80ff001202dc61780c712dd02e613a80490fa6255c37e830d06220b54169898b037606841a288af03820b744b74089819a07e431c80890c66193c3488097029232e205bc19108ca316c05c89b7007a21744cc8435101e27541ba89d1061a0c4416a82d9017a02dc48f8945006234cc027897d0e420564327816319510dd605c83fd136d0d7e027864286a31134232847c845311946d740b98172064624d89da8173081c05c8d25088e111414340b98172126c4ed8145888a349205cc35f13b6002405c8145123e06441a8414593c20d7c4ed802f010219241bd86810c6e05142858b910171051600481f90aae084c65c857305aa0b4c2fd8365028a038a05cc35f13b6278410385ad0b4214c44e880b9123e1c7468282288173144c00480b910710d7e1af8b99123d0d7e429837506be142c5cd435f928a07e40178c8112ca1c7c33f897d06be038a1bac9e103f2081c2d685a10a6227442898835172d0ce616982d90d310c4e22d809884ef0a4c13b873884531b1c187830d00ca105c28982a713aa254414988c284471adc0098d9f085615941fd8cbd091a32fa0a5c3a1020e1a8a044c68f03f2334c008814b1971018e044822900c60e0c11142d189fa211a111c2230c46153429e861685932bbc5308171169109460188c168473109c274422980c60ce409c8be6844b22341988bf4843316e42ef40d7807a035a0e5c27f019105761d383a519a1040e12c822481ef01945b940db8a9e08e42a3406381120e041c184e705ea0dfc01e806301af09441e1406381120f6404483810706139c17a803d01ee0dfc24e80d7087a10dc26c84d701b6018c11440d781120e041c184e7067203dc24e84a30976185c17a81cb06fe0dd416984e9084a10b4213842b088617e410c815f02ba007c0128103074e070c2078deb01ae01a45e2806513ea27c44d284fd0805086601e808906fe036c10c822988fe08a210cc427085a018e01e80630431092e41080db091e12f2112cc871631072e044838306fe072a044c339044a022418983e3049604d45fc424b86720894044831307c6079c164421d873e0b4210dc04f082e0e3a07ac367073903c63c0878300550226044813917f1022604480f10592079c6f640f1811203c423183a70bfe185c3ae807708a21d041c68c2b01e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8963f882e10fde1fb418587eb0b0a1edc26283230f3a0ab41198224871b023416187a4870317d43e7430b86160dfe19184c484d30d6c014801b0046009c1bf83850f7e09a4078432380d20232185c5330a990b863f487f305c21fcc3f484f306461e3a170c4ef0fcd08de2a6853d054d08be110853082d70884145415785a6172c2d8408d82d61d540468611011a0c2c1f783ed0c1a18141178751046e0d743a982d502ae2f942d887490ed217741704237811a183430a82368617023421b84270e8a13942e486150c2208bc3a88369046f08dc13280b909021d8c2c88048845f0234302860d0c2a0fbc1f682d30b620c2c1178381094e13021c0c437084e0e3435042e189ee1d6211bc029004e006c011875b011a0f5411b42bb8e5e178a130c5c907a905ae04680290036008c01386210ed205ac3ad42378ed205ae279874909de0c8c3ac408d811a1112052c065149902363b3808d014a05ac3a64215842a15b44018bed0f8908563e38bed100d05ae110844c814b02342b3876707de0fa405285a10a621132052c0a5088e0aec1d2801b004605ac03640a5811a159c22383ef07d218942c280a50b4214c42a3412987de0fa4208408d890208dc3b38439084e08542bc808d0252189417083ed0c3a3012094c2d305aa126c0948048846f111c0468439084e08542bc8625076615fc1708481046e0aec011859b0c3a098217cc3ef07da0b4c74742618502142c121801b07da3014683849b040a30a4497421589021b1c04680a585c2111c11b82bb003618941d980a5054d04a61c083c0811b111c15d8261074a1d9c21c84270036008c17c857f0eca01b40948751011a0d6c1bb82150bce1d4a046c3a50036008c036808d05050be619d83a500460be41d683a107c50be6143874c84c30984110874c85c317643124261888e081c3b3875f04c2161431142618b7a1d84130876505c21b7c17c87250bc505ae11b8439004610bc2cd8d6f02d511363af856d0ec5111e3b380230052006c013875b0eca16d43b18439085e162c2a285df0eae1d7c39584730ada1c4c2c9440d88e6164a172c32905c90e6e19985e083cf17042da87c8811b109c00d808d075a079a1cbcb1905190df65b8851316f10dae553841715550c8e1f683eb06f90b063d8840d0f590aee1cb82a907de0fa43b3825b0eca16d42ef872b0e5e1c4c38c8447089a159c298874d0b9e0b0415d87510eaa1d3c191836b0735113615487670eca16d42ef872b0e2616543b144478ec61d7c2b68594872f1d9c3b285b50c461d943a582a917e20e5c119874e888b006c011806e87030dac1b087ba867300cc33f4133867204ca063c0b5018d0a8e234838082030d9c08040598546016202fc46900bd10a62148e388267030c099420584be08120b2c1650ccd10fe3e98e3a886b10d43fa443d8352011221dc0290036008c013878503d21d6a21ac3f30ff110b640083f30fed10ae21580c514aa05b4515442b95ca2b140b78a1e884b155c027821e8823173c29843b18bea0ec2207c439085e0e946a8440d8ada1ea2127c3a5054d092612782f9049110262fa87d88807006c011866487fb126c4f943d58bb217ac63143c388be026219bc5d703421c2432740a9815231b2104c8bd066e082435d43c18f7a0d943e643b58fc21f721d8c7a306ca1ec21d6c4270036023c1c2808c8683105c4698bd0825b04b41a043a1827a34621c7c03115d1025e22e804f034a025c3298c6c867f0fbc47c416b867e05aa0efc3a703be0f8a19ec0e1071d0afe1d282bf03d509a6199826883d707ac19e42fb959e05dc51c42e39b2a009409b41bb99d60202092c0df06d20b8c34f869d0c761ae417d812482af055c1d681ba83cf079c19e439f86760b041f1439b87360f021bfc33506fe0f8a1cecd8101050e3e1938df28657301c0628a3902ca28aa134c5bb01be21ca114c39b04660cac3424099852602642ab8005000209a45ce8728842300dc10841c58bba13120e0c55d089e11b46b78c63194a23d20d3c29711e905ae11b81c08277129c0d340c5818a05c40b5804502ee058c09d8049045207121c0c5411b8107164c6898b038a113c30c8d130db507166098b1f00ca071209dc13b045305c40b58baf008904ee062817102d601140bb8163027608a41c08065071e09940e2c61507b204f42628c010c4e0ed40e2438f805a16444448d0506262a121c0c17102d601140bb8380870733c45b54381982639bc58a437d823612e217fc08117ee348a114c16b02e201140bb8e6f01c504ee0b8816b008a05dc0b182290276304c58a413b82c605dc0b58171008a08a430c82ff182604ec4c2849b089e13a46898580827705ac4c28171008a186424d844f005a09f40408b070c9219040fc86810c9a15746828b1d0af21ce428585190a422a0c1098ca5016634a406f88f502761d0a17fc17102d601140b181770452304c5864229845204f417f8d05162d0bfe20b8c7d1ae508a624d844f0c3208a4274841708760bfc4c488f285ff113c30c84e908620d4417f40c582e205ac0228163018a04f4666885303e60e9c0e284c486ab329431e43518bba176c20642ff889e18646898e3709d214e4218850900421042114c619089e13a421d822885e7329424f8c6f17690a5e26a843d086221d2122c6030c16318a117c5cb05e5) (ReplayFast.packedGroup 6 0x24e19981d104ad00a61848314804f0c0c05c82a907c5008e24d89c48037008c31184390052009c706854d0036008c217858d084e10bc23d8065047a0a9c1d2862a804f00a461a801b0126052c011808d087210dc21383e9085e009c43480f1048a0b54187849b0b1a0a9c050816108f601244c583450f4503c618b830d048900a612f80f100460fbc1f486230b8e1844298401b855202e421380930872006c2bf8245011a30d401182c50c55006e15480b9012603c401183ef07da00a40ab801b0b9e04a461a82070b6217943d7833105761a2c3d98331048e0bf42ea4157804603c401480930f2d00a604683ef07d20b1431285c704b614c200dc09300460fa4014801b0486089c7454093804618ac07883ef0126171c1f485770a620884011808d0872109c21782c308f601942c6840f046d052e0118623004618ac213842f07ae11ec17040f1885e03c4213847a81e3008c078862a81eb17241f783ed1ba103c601180930c22023421c842f0a9e0b1403282bd0b19036e2ee84bc8127188c011c02303ce0c8c2634023812610e421380f50af2176407883ef07da10bc1f5847b0c5a05ac1d4815700ca079c19d83230a8e036c2c2861d0b6216cc2e88023098a046c0f587fd0ff61f0c3dc87910ede174c2ef82cf06521c8c395814b0e26164c2ca8417052a2afa0f5c1eb100e1f243ca8775081a0c9c09386610e2107ae2ef872b0e5a1c4c31d840d0ee61e4c19981268047176407a816b07de0fb40f380930c3a16c42d9862d07520c8c07882c103d6200440187710ff20e6c239872d0dee0e1c3c38385004507ae0f5809301ea0b042ec816b07de0fb430e85b10ba218b41d485130ada08543e3835b06de008c3c441eb812603d416085d902d60fbc1f681e70c3a16c42e885b30c5a0ea4191880b100a1ddc3e5851305ca2fb406f835b00461e2a0f3c0930a9d055e07a862d0126367404640f581ea024c2ec80f1084e0fbc1f6842f08f6055c0b582610c0e10b421a847300920d742fa828a82d7024c1f683eb0622153c25c837e82af03d42ec85eb02ae024c07887c50f8e0fcc3e0826101720abc2a385850f6903d62ec85eb02ae03d431087bc82af0fbc1f6815681eb024c07880f504c218841da40f581e2024c213842f05aa188423d87df0f9a1f8c1da847303d5024e049816b01ea18843f140f58126089416a816b0fae17642f582f90f8e03d4213842f06ba126c23d822e82d703d40498225017217642f582f90b8e109c1f783e9085e079c158847b093608143d0816b0f3108166f1830d06220b544b7822f06ba0b74102879a845f171c1f783e917da012410386130a61079e0f380f10126089416a85d90bd60be421383ed085e0fac3de87cd08f61f7c2398da503d7138430a877f06c601220f3c621012503d60498225017203c411282d50fb217642f582f90f92201c2e3842707de0fa4217862108f61ff43f2847305620d74024879f0f5e184c117409381ea03c421b8427085e11ec316809310121ffc23981e705a61ec20f3c3a900920ec411c8023811a0b0c0f5801b00460e32049c62d075210bc213847b01ea03c4046801b0046024c3fe8d2d0e4a1a740f387a7058607ac3b7825306de10ec1c442538a1602341f58049067a105c11c8251010e295a0f3c239070a1e9a049c0f50c5a10bc213847b03ce201c19485e30e4a1b8413483d707b20e040468439084e006c2bf81cb01260de412987d684d3079c40380f50652178c396863b0c5a1eb41d4808d058607ac3b981270f26078c1f1830b0989079e217842708f603d4078847303ce09a40248365081109a63168437084e0f5c1ec826905a70e142744269811a10e4213801b0afe364c0e541e781e211cc316842f084e11ec04684390036079c1eb83d905a60ddc1bc826885a703d40788d2d0e4a11cc0f386e10c5a0b4c1c0c38504710b4e12987a283cf18b41d4842f084e11ec07a808d0036008c024836f06ca0ec416181eb03ce0e343be41e787de0fb45f285cd098d03d607883810c5a0ea416987c703ce1f0c3e484730bbe1c9439686e10dee03d43d0808d0036008c16181eb0ed60e1c3bd838d83d20e261cf8070870f074427f40f58f420e141bb877b01ea1eea169c5d905a50e062ec87cb05a7187417c42698afe09a2145c7d107e61f5211cc437047108962e383d482030fb41f58da481e303c4315810101e218b2080c10101e21f6c3f789c1085e109c23d83ef07da0f5412286070b961efc1c08d2d0e5e1c641ae839904ca012420f8bec820303c43ed87ed0fde0fbc1f482d305aa168405c87bf0f9e0abc1ae87b70f4a16145f682070516151a078c1010c420e34080808d084e00a400d8023085e009c23d87ef05c208941698303061a1efc0f583e306521db40e381e303d21e3c078810704ad0b86046842700360e241c3861307b209a604981ca844b04043f987e9071a02341f7801b07da008c1128269186a181c15f807084d30cec21c83ef07da10bc1348d6f0c0d09a61d2808d07c6078c279878e844b10bc21c858c82030e3411287f105c21fbc2da83a9011a09a40f5876d07361c8c355810106160f8a080c08d086e00a400d8023004e078c0f4878f01e2056c0808b950f9d0c2e1f683eb061212e2134c2e10fde0ea41ec830b0eda09a43d2430b844a109c21b84bb09c5)) (q (ReplayFast.packedGroup 6 0x2cd4083c55d170a15e413e8297165623d45b58a910c82013c6ec40dd9ae60d2424a86b2814f00740088a3f1b5a00440538a3304fa14946a240a78036157451a8a391232002422786190af2142c14b88f503f208dc504401d803a029c32a8b48814f0374746846f014e01944458a96820711bc12f808f0192371206ec01d0022195451f408f80a211c200ec4570022023c06e810314722cac5a48b3d05f639dc56780b51d020b7454886410c8a013c326865d17462e9c227855d003a041c08480e4803b3a04322865d0c921ad434082dd055205542858339041e00340fb801d01c905564cf89a3055215e42fd81f906e608a4106410381ba023c0088e8d147e28cc51b8a1905ba105c0fc855d0a462ee206ec011020603745a44103811e00442378103014e09fc6d48341152d040e06e8a3e81eb36f470e40dd850620da04ec01b089e23d414b8160811f0044047809d14722cac05a802f1522013c04086410c9a35ac0cf8c4d1986011204ec08f1d1a0272053c4171c8502760478011147e28cc05a8a09006e113c51b84170aba076c1fb850b17c215e402281bd17ae22c2047c0110506023c04e80dd09b2034c0c18d5509b6203435f835301ea20f42ce882f06da029c5f140dd808a0d14418835717ae2f541d1859d107a0c144198be30e7d0276008846f019220dc0ab408f906e0992044c11f0989004660980dd011e114437c8bc9044a00445a28a9315a22cb401c8dbf0bda0f9422d8045169a02240268bb08023024422886f917920f9c22b8dbf0bda0114008809d009e055420b8103017a26444ca8ac902be00d40b54103959a02240814155959e0224595409d95222a2c20b820480230f9c5a48a9715aa2cc420b804f03f200d406680110c9e1b3c3738d671cd1023e60980dd08a2366c0cd808f04162cda047c0dd011e027402783e71b7e091c022409d811e159c1128a8d152206142c882611c41023e22880dd1b36066c0b18dbf008a00e4047822502b602745a481551675074642d8cc282ab086c142409d809e0f9c5e48bcb013a07440fc815500660334317415582aa2b2a0e8cb2702ab0a4c0aa409d81c62b34149809c82b711446cd819b179229ac5488a8f152e105c5e58a8b05ba03cc42540dd81760372094c3e708490376112803901ba2cdc54681291ba621045938b3b03a2056a094c0dd0252056e6098b34825303740718225151a2cdc0ad8b3b01ba2cdc20b8225151a266c2288039001202f459385630252021c0bfce37085218142e284e48253155c02783e70251057e20b8557009e115c1f38e2117021b9c37282990e8e334c366856f0ae213b41ed850d0a22186c2fe848a82b7056c20b803702fd0376112803902be374c4208c1301ba2d145498b2d169a164435e40dd830a037413b8b2b082e091206ec04f07ce26cc4d78b491662105c01b81f905261ce411b864f0ca21454287867d0d1e1b0c00886d119be0fd424484ed07b6156c11a820d01ba121a0c2ca911516061454b415f9826057c105cb45044a2a4c59f89a90526082c5a6859118be2cb42b1843f167e0a4c0aa804484170894549829308a20554022818718e905561a284cf035234ac32786690d1e08bc0aa40f385ee03cc25284c682bf094c0af823d04162d242c8804f08ae114439c829b19aa193c2d384c90e8e061c2a584e88417094c0af820b0437081c133821b0b2226d4134c563087d099e20b821b0b22033c2d182930e72193c328868f0da2099c276800503fa0fd421183f68417094c0af8039082e013c1f382851c0a37740228245083e00dc56a873903f2082a122c8711661057e13482ed167a2cac02783e705261ce40fc864f0d1e099c1a185a7030e1364730815f048a2b3a134c2ed0aba09a40fc8523046d09a62ae8009132e20dc68180871a25094e1128a91082e094c54b8591083e388454582618dce1d1c2c88257975a142c65d4253803615744a08451001220dc3088d03010e0a5c27442478aae087a0e8c41703a109160658033002108f659e827b04c908e616e82f7119908de22b8417006e2e7c70883f7055a3052117c00d04cd089605a8c13001211bc0558d0d0b06067c1478451179236fc6cd804502c6066c112806516922cf456785570b4e033434442259b7e11b46b08d0d037e0c74110c01b0aba114c47a82971a0508560e88a38840b2a3c05e8a9083d7176c21941e784ea364a0e8c1db1b85069e3268c8882ff0b642ac414b8aba11b41508d6f029505ae1f381db07ee0fd42b48495043e2acc0224161850615f20adc2ed164d055e0328b48829714dc00d855d08da01e422781a7192d039e2b980e7042503e626380f9098904a66ee821f008904660598cd0821f28e43998ace8203040444988ab055a22ca080c10111220abc44a410185560ac445640f98b9a3232075c1971c0a01dc26c80ea81df0b74731867a81d7006c069804102fe056c26d81c301d6043c08c8c2d05e203e2074c0ef000603a207ac36f107903c60b38cfd0bad02860268900813f02d45b7408d8336339a00dc101084e10bc04f847b00360fa4078808d08061c9a046c54f0b9a02840468c6281e30c8c04f408d811a0fbc1f6842f0c3a03c438a8607057e18aa04fc4c5094a02841f683eb013e12e418880f4813f0fb41f580f1013e318a078c61d0c45028621c842f1add) (q (ReplayFast.packedGroup 6 0x27427e8567082e39a437386c31b860074237827e813b13f400480b1006e105c2378e6912061b9c36183f70a1602740578a16813b11b413f80b5089e15746b785790c320272058c0af1491025e04e8d7f02b500fe334868f0299006e008801b012e00fc22880e1030e1364673803f0022006c04b80b101c2061c228821d044702ec6cd421d812a03ac26c81870a52013c2b3845109fa195c2c88adf01c605cc16e888509d236f443440e18a52025400881bd01c2087427e81a50176209210ec04f1a6a195c32785910cd22c3463d8ade841305a419b40b1809e025404b852909fa069432b859116a202ec6df81bd104900fe008801b012e02c410e8009012e02c422884570a5208240cd82230d06089401f84d919cd00fe27e85291a461bac01f42238e7629ca104c5290446210c05a8208844713f429482251a46088c37386ef0d5e19e44228a73155e05cc16e83bd18da0dc40cf83431c81089629489d31ac62a9a111c4fd0a52348c3738669007e31ec1108ae4807f00fc562421d8a52129c1c58e0508ae0f9c12284fd099e089410e8275044634f46914225894e0e2c2fb824484470ba4553422189fa348c639896c843b0ba45574209955e17dc541419584c621a2058c097001214a454e89bd1ac5025e20b884f082e39b4058841713d21b9c3a386690d86065401c80b5017634ec04b4195882e159c228846f00ca29b454c8c7b1aea164453e8495030e13642a584ea8163105c2b384a717920e2c0588e6d012f115c1f38a7d13d2133c69e401b8022006c070890302d608dc29484fd1a6a193c3348c7b047a13646df80bb16e6023404b826482d70024057c6110dfe02ba0b0c2851bb903f60c38d5881df15846bf85f0815f158431185191afe18742e285f080370044004801b01fa02bc077822508da304c0b540ef8022002429480ef129a29cc27e803910822abc16e88370ac2344c0798087109902be0088009015e14a40b089f91ac62aea0b0c195094e0e2c29480ef048a2abc10d8aa6815f065c5e48041015e087411240fd8022006c20b80e101fa00dc237816104fe00e405d82631a7602441658a8904ca0d14428416188a209e46fe8cf681fb006c01b80fd09fa11bc0328a79006e105c73486e70cd21b0c1fa849518f62acc54440fd89fa157420b8e6904461b9a070c1970082129c09c886701f608c200dc0090a52006c11a8a9d137a088200dc52908a20024237841701fa00e40b088410aba17b400d8a9b153229b41de817309fa27a401a86e70dde308c35786c30cf2142c1fa81d90af203845ff40fd8a5211bc0cb8e0502c204e42ae81950452082407e40ef8aba08842368d6e80db197424280ee807f1144541898501561cec01c805100da066c0978dcf162a00fc47e424585d22a0a11ec529164108de2948aee846b14a45af408d88a20232117c6110dfe1582114c1971a6108962948aba843713f43794215986631da106c2771499082e54e80b516a1081653e827f160d061655d80b516e505ae01c8abb13f236ca0b0caa304fe2d7a0aec04f0cad03be01980ee82af003433d40ef82e603ba086c55b0d4d022e00b808a812f05cc04b403f877a0b740ae8848803b213c505401b88da35bc6b14011803a00fc00e80111476006c0ab8b4d13520024304864906f6155c0b0850b04a215cc24a85fb1cba04320b0ccb10035057e6ae8d36821b18b4263812f1799006e00e801b1526116c0088a3b166e055c04c8b4c807f304c5a2401b80f200744d4800908de055c13f8b45007e11b42248b9107f6149c28d849f021a006a0adc6190af1055e008801d14761b8c5a289a90012053e2b0850b1afe385c128401d9826007200dc01b06a9051e00d8ce8823b006c08e40678036019a087c01b11e9042600d8414814f006c61b402b803600aa00ec45700220074053814f02123a3405a8a91021e09bc12c81470c9e32220a3cc99028e0f34567410f9d1a02d4548804f08ae0f9c5958b6b0c8219343668d6b04c61534299840b0aae1de2084c011003a029c0048109166a043c008801d014e053c0848b350b222cac5b586490d36055c12182b9076e231a0abc01d0ace05562a786d90b3e17346d2414f88ae0f9c0a78417167a055405a82631522013c2ab81570c9e1b3c6b5854f0a9a142c299840b09ea18c461287050c821a5c2b9808101060d9c47b4155829e105c0048b3502aa043e08783c31521043e12f803d134a014402c84711bf60a940dc819f021e01120aac14f082e2cac59a8b6b0c9218dc34d837b0b222cf40fc8bad17be32e428583611866153a0a7c45702aa3a3405a8b3d1522053c0abcc99028e0bec041414f809e115c32786cf0dce1a320a3c147029e01120aac45707ce042459e8b350b2235c41ce86e702c6137474282fa8213159c2378065111216444458a8c820f164471940dd851e28941e283cf1966217c6fd40a7802200742378bfb1472029c06e82590ace09fc504854d0a9e14cc28584ed0d9e1b0c1fb80351bc6286206ec46f1472159c13f8a09042a28ca031c31900c636e2053c46f1472159c13f8a0910e228d200ec0a701ba00747468b48803b03746d6801c81bb029c22b846f01ba2d240ab8609082e30844648a9681bb006c00e80a708ae002406e8417134a2cd42278619020d037600d84570012113c30c80dd134a) (ReplayFast.packedGroup 6 0x2f8450786fb140d029600980c708de02f405284570b2211dc373874704ae000a063c0bd002611bc50b80b5018d05b61378199008e0bac303839482d7011c70d834f193505766dd819905d62762086c4cd021900760b6801c82b3100400880d5000502960528a0c81ab00f412f813d00e2014c00dc13d00360aca063c0c714c1033e3528002817b126c0018525045d007606a8d6a8007000c20080bd175e007205ec0bd082e349c00140bd8006033c05e8c130552082c0278d351202193c56c866917c22c1c0b38dcd1a6502f620080bd002105460ec811f1a6d033e06780bd02d5033e60980bd08020044067802f1a960202077cba50815033e05e80090006100405a8263129a153c2a683ab0a6e1b642e2859f1b4902f65d780038006033c05e8401003a004c5208151006e248405b84170e16058c0c7817d0326286c51480e305ba033411780ef0a16125432f83f682a3105c009846f14a6019434a81db1419033e05e80cf02a2004c48d80ae82a3033c05e8003002611bc0328a0b082e004c4388a48819f000c01b8417083e02f41148401003a000c20b801308de031c06782b707e9031e0328a16817b000c20b84010c1232643738405015b27a4008404b97c2054470c815a8007304c063804b002610040018b51154e2dac3208ba1015a00446f18adf02e2378c56f80b7012e2d4427e8c7b050e2c3443f818901e602f2056c003154e02dc4e98dca8007004c22b840102b20574008800316d619045d0802f0012025c27e82ff1bc60b245778c7b16420a1c43f818901e602b2001c009012e2d7c2c8846f09fa11e417f86e7000622a4334844117c208120aec46f027a07141fe8dca82b3115c2008a9d005e0564008894b09fa0bfc0578aba82b3004c09e8a9d129602bc73784c71576378c1468aaf094a164411c8a72825313f400840c78802007402580131826284449289271b95012e063812900950346143886c8097126c609804f0802012c5a8802f01a200444808d3315be2f8458640d198262d4401789d3012a04f404086410c9a35ac0cf885909b205f420383b9035a0342025c49b182602bc0258b5e8253031c60980950802010c05b89d316a22dac320864d1ad634d40cf8859002213640be8407077206b409e80d191aa3002063cc130026249406880c681ef113c30c819311e503460098c13041a290a063c0af14c102f615a80e2815b0ad4132409d851a20ea025cd0f16d5010e22b8098802711440948012807f11441114013807e14a40098417080201f4656801d05da2dcc2b180b7044a00446e980e313a6082421f8b0c807f01f42008cad003a29141768013080232b4008807d003a304c6e98417007e2aec39c82650ac6193c334868f008608c4590404393f210fa01fc40100fa00746e98011082e115c01f8aaf0ac6010c1108a828087253421f403f8b2210040ae80108027004c4228237007e1004656894700fa09a400e403f802621140c3821d03da00fc11b84570086012c4af8268809721142c884770dce1d1c0258c3d092a155c387404b929a09a2021c01301a224ec134403f8026061c256401b9bb61312009c451002603dc04e803f046e004c021801b0012031c53f856708de0194586897f0086114403b846d0096158c29582f307fd006e6208c4314fd004e11b80c7007e027400d8235105a31045e98013176e2a0453e80bd1505006e2b3846f080229fc0328b0d015a006a063c0c708a204a607b821c818f027401f8cad03a22c4a01fc03f018e08f410d81291bf203446e9845102b229c44098163042908f6063803f013a086c6e980e302d2374c10a80e28437071c11a421588ae0f9c7254129825200fe01f80c7038e100403e8c4f003900fe06381c7080201f400e8451007e03de05d86f8807f0274237803f01ee031c0e381d1880201f4176801c807f027406381c7080201f400e8dd3007e038a07bc0f71559052e06681d0818f10046568010813b14a410e8dd3018e159c237809d042a052c58a827f10e22a020a5c457018e164423b86ed0d3610046568011191e0a3c2c180c70552052c063859108ae11dc376869b080232b400885c304861b9c361803519260fda10ac09d195a031c22b859108ee1b9c334840118f6004204ec0c70552034404e823d1589027665680c708ae164423b86e50c9a08746e984010022034423785d7013a29c443e8ae4813b32b406384570b2211dc376869b080200441de8215018e1004656801101a2115c2c884770dca19342eb809d14e5031e609821d04361004656801105da2c84063884f1511086e65682351ba6100400882ed043609920a5c14b1505091e2b1817e8453126c0574033806608a2122c03310c108f62b380d108de0194561887114d108a60b680cd03f20d14319866b18fd074602781d081a31004068801b04be08a2068c1970082129c09a8105097e03ec0684237995a10044278010807f05a40d085d7068a00fc32742358802006a118c1a1068a05a40a6421d880232b400d415b8482309c4e4414b90e22c32058c1f5005502762c88e210dca0f9c728401d8022006c04e801d0162004400d801d1826159c42b8a110cae1644526826302a903862cf84a51b4902c60088c130ace13f405a8a4d0b220a1c471409d803a05ac6098a60812f11b4227855d0296043c6b78096803b)))) (q (q (ReplayFast.packedGroup 6 0x496289824300d2083c2638681092a1b246b6406d877a0b741b9806d0d6102ae05980aa823b0324055c2871075028e2368d0d0dd202ac6b08845014606fa08cc0c918b904162cc868b020904460648862810b05bc1a285e9010a0a3c3248641023218dc5d0819f029904260e7810881fb005c07e410f894e0efa084c327024901ce01e8072820f155c0dd4105865e0932081c31b062e0a9c0f540ff80222d2a031c0631ab9028e02880a3107e01e401e8309063a04440a38217198d01c601e8d3700e20cd464240fd892203de08e84b881bb015c33240cf808638d454a40c580862a440d18a8280bf11a402b80af00be37ea05ec46900be01761a8805d1ad20c7a05bc1b9054902be2ee8e30815b2c7c63d8aec814b3414008408f811e25b204bc08711450076682801c811f19d433986690c9a21ea03fc6ef0cf21b940d284fd18ca075c58a83bd16190076114801d13f602ba025c0c50abe29c2019c345084235ea011c4cf0065007632a801d0046012c6568039108201fa025c003142a24bc04b401d803a13642278023000603f402540898196279a00ec55d00460074001807f170a0a04025407f8c2202bc3168027861a009a025c92f015d010e0d2843c803b000c09e8cad009607144978a2f144603dc26781a9019a007402440238caa008a015c02d1b2d008e6098023009622a40158043000601fc6908ab880ff000c021802b015e01ae69789568057008c227810f09aa10042368c49036611d2011c043004600ac0018c13168e2ae4027844b163e2f844808aec805700ac084806a8057008c03e8c1307fa025a011c02b000600c4011406b889e043c26b85590a3e14b40e040238caa008c03e8b2f012e2a840278d3316122f844808ada8057010c5b586411742081c03e8003005601ac6978a9480d7000c1af895b12ae053a015c44f012e043c2d785a10b5216b437e80ff09b200ac63d898a80b3304c5b84043817202ba015c97112de16c2011c2d70045007e03d80d30055000e6f180028027181c2d8831f069a0e4a001c003002638bc0098401017a022402180c7003d010e00f80430112004c7468ae51a96311200fc003002609646e380430026022474680b514e62abc016817700fe19241bd8013016a022400f8e8d129a0aa405c800304b200f42a7854d0a1614f42ab85730bf6188c316861f07ba057a021c0030d4a004c20080bd0112007c0098e8d00b205c44b4804300060aa405c8259007a155c06e808908ae22845d3800519c1010e00186a50026100402180bc80b3004c20080bd00b2000c009826f0112096404181a70c810166001801304de096400f803d0112010c295822b03ea0b1c04140438026022474680b514e630bc32486370112007c0098e8d016a253400182a90172096401e826f07ae2894147829d053e345c0fa8d5d1bbe34da009c0130006100406a40138006010c00981028087033c0448003080201640528043016e2b7c4e9806a8087023c00f804301110296047888b0111023e04780590112000c0528c9f129a29cc4a580c502ee056455740a580b2023c0448003002610040088009065605c453989691ca9023e02c801f0ace0224001845708de100420b803100ca041c05b8a6f128e01ae062817702e2023c07140598006022422b840104be016404a804f068201ac56f802d1746067c052813d0116101c42c40a5834a0042035c0a500b3000c12f803d08de01ac20b80ad016e0dac4e9805100e204bc09f805104be00f402c8d571bf60f2430f83a70c5502b6001840101aa007c22b8089010632643738d23080204a2035c003003e022422b8401018202dc0828adf154e274c016807f193201ac37380ac820b0224001825f1c9d03062c8839c817b2ebc008408f82b2004200fc0890006004c20080bd011e3a3408280c1003e096428084af002204b40ba8264803f058c12c849b13f204c400880c313ba32dc00f805500a614ba098c1c702ea0994137816b040636ea082cc13020904b6137815c820b030404480bd0936023c746800304b200f420089f9020a00440618131031e277465b8cc7003e04da082c0bd011e0aa40448e8d030a030439e819f0342313459040c1982602f420081050022030c00180890936023c7468259007a27e406041059826022405e808f1d1a0aa40c28aef018f013c48040bd9826000c01e80890026097c06380bd16e605b455d812d04ca074409e808b020a2bbc0bb8cfe83a32aec5b98401002205d467f412d95762dcc24d81d113f224740968aef0696031467f41d19576158c5b9849b080200440b58cfe82db27e4001825f093600f4044840100d60164028801100e2047c6ae8139054a2bbc0cf82d082d727e4164816702d62c820acc34b025b097c01e813d192234dc02a83d105ce04b2063c00304be105c31a8088814b33fc044408f9c1e000a044c0cf017a05640e380090006004c22b83e70802029420b8a6104be13f40478a1110ae34d432b86510b221b44526854d1bc630442998a1f14aa102c0b984b301121622047c25f007a249c530805900a2023c6fd8a1f054a155c0dc8e7c814b05644278013014a031c05a8a10818f000c05280bd0ac607440ac81c70012000c009846f04fe243c0b689e90dce19a406341d18006096c05e8159002611bc13f8a05006a324c61140c784fe) (ReplayFast.packedGroup 6 0x13f4043808f00c301840aa408f834a066c0c38265011e2c8a043c1cb01a101a66828cad0006299401880810c8204f4737801b098a099408d81171b4e101c591404b812600640258cad001216440328069017a13f412f84510ac6218c61a808702fd02f6656800908b20f946e98cad151e25042288563087e05fc02281631c9501a604980190096164403280bd09fa11e400186e70e8e1b0c6f1886302ae242c39185d3019601a4043c08711c5032e54f894f14ea38f46b68499092e15542a9863e817b32b4052409380ca00642c8804b012632b46df816c812702f4656800908a2164412f8563186a10fc049817e817b32b401c84510b2202f427e81a5116a06f426c81871bba339c14240bd995a16440088069030e024e04381bd00862292025c01900ca012c04980090b22044404bc4fd029e0042049c019009616440e58c5c809739bc049801900ca304c0d3804a80db000c509404b851a16440258a0b141e144c47382b31bc6173411c8a04809700c404086490d36164404e828d11c604f4435806d02b6012c44081dd03d203cc45288d7119a13cc196835d11de2e54468406d827a07142c8809d051a08b40be84d9035a2f8404b81b11102078c46b806d014e2a6a049c1a70125025e0be840703de21bc04540938032019460980bd0126064c30a83d90c520a1c1ac839081270a342c8883b027a21ac04988a5184e07740f189c91102235c17780a7119a037c0848a1d0a2217042ba4093827a21ac471819f035613cc12088ef172a234404981e911ae0cb41b0835d012d024e09e886b11c6220460083df05de23ac04988cc817b39bc0be84d9035a08b42c8828d107601ac45281b103c60a342c888d71102270403680030b222f840538d0516b1029e1b68369012f23b474488cc80db1644146851311ce35e4298850319421532035c19f0772101c0be822d00f6238c27884f311be23bc07e83af18020f7c05e4019803201ac0368b2500ca2b045a782931a56193c3348c7b1bc62bd2036c06d140609a4036818709b200e4701808d050901b60328ac100da2d3a01bc037189901b6533835f1ca501ae00c8cad00ca2b04533803100d62c940d484610102339432086370c9a050c632406b82fa13640d68a6700ca2b042308a030d8e01ac036819f0362097401e838f009e03745c6406d82fa01b413283d9180101b620380cb004a313457a803d006205dc70086450cba097c15b8251021603b2035ca6700ca2b045b28b6b0c821934035819f1ad6394a035cb6502fa01ec5338c4d080e2bd400b8d850c2a0f640bd82f51aa5005e00b8049051a05dc43c818d1b7a037407e400f899e003a01bc4db1c16134200cc1311826019400c806b019e2a1c0368037152a374c02483bd08a200e403b8097032e29dc0b2811f1a0a026e0ac8c90812f256c4ab8246806f00640328aa100d606f40678a8700da133c54a8037009206cc0cb8a7705ba03cc44c8087103d00de28980370c2a043c0ae89eb14ee19bc20e406d899e019454a8a150cda378c53b406b80ca006454a806b01d629dc0368aa112b609a2036c513030e114426c808d156613a402484950bf605cc036406b8032072c04b8065142a00c404086470cee19043668a9517c229dc0b8806b031201241de809b11062af204dc45d04be381c58c854d023e013429981d319b20762035c065152a28545f08a7702e2072c04b880d1a0a01ac144409780ca285401880810c8a1b145508d6d092a2a845f08e5914ee012414680f513fd023e23084cf02d2023a033c25f0369009e22a84db10ce070a00cc06500ce00f400c825f0a9e30d428e843f037a033c01380971cba026c043881b055a0ac440e824f1045026e44782ad0562225c127889a804f374c228817f061a0c3c01382a70201025e0c380cf037a322c0af401980ce072c44181cb00ce01946f1825f1c0e038400c806b84be381c0978c35007a18540c788fd125e01ac4fd4019803200f45d48c4680cf019406d8d0500cd01a613981470365019e01c80771bc6038436c806102c6061c03380970a262d8456d814b1611019e1d585310b4a16b4282816b00ce04bc125406188a200e403b8d9b00d201840e284c50136029c07e817f067e141c2a340db9a0a072c07086d90376144c0dc849501b6131c25e812f022616ac2d78531194220e46c3818e83772cbc523835f16c106e62898d6d04a21b0451e8d4314c502be02b82a308d202bc0bf4097830e06f40678097104d06ce01c845103c104c609881a784be00f406e80d482b3008404d41319a0a32b4032813102b2298a098c0650062020432286c5026200c404086450d8a19040d1ce6f027a0acc2628049092a12746d38d6d09722c240be8e12830b23ec55b409b898e0614262400f801e0a4c327809a82bb144c01b83e502b9063e31683a90c4505ae26284c701f212340b54185891a03da0b7c00314b904c60988aa082db010c0de882882d7141407b415f9bba033c0de88a481131a3c0fc8245011232e20aec55713d619620acca1504ee291a074c5e31a5a086419980e882af055c48540fd804a03f20abc57b0bc634b4484832117ce23fa0a7c6150c5a0f4c1e380bc829b00f412f80dc828f0234218805c827f055c73d405d86a2336c6e084b50a7e14e4303862d078e0f4c02e4131856e35b2094c1cd0815)) (q (ReplayFast.packedGroup 6 0xedc1e583dd02a101661e78c94800308a4154846f000101460ba8ae68097000c532401f8bba007a01bc46f001500a617582e31946136c6dc8115063d009e682806c8037007400540198306009a005c00b00022de400bc0031a0a2dda005c00b0a52000400580171a0a006400884fd08b2000c4eb8037003600a42b184cf087e2c3a01bcdd303360182014cb6f07ca275c071801b0ac610fc7238b0e8037038c6f18ae101c22dbc5a9806101e61b6416e8125109900665b8806515562dd459c81a51ad6193c027845d07ca277c01c855719a6087c2648b11011a10fc6ee85630509005e656800b800200a400580030035002e000800b0052006401b8065002d00de01b80b9029d00de00180c900222aa460984fd00062dbc4678b0f027606245708171102900a600580010032294401480591672019455588cf1622062430a813b1cb22b8c24a81710d96205c2b688188053072c02c40199cde002e000800b0031005e60980168033304c00c401f8bb6104a00cc059002f000c6828b6e8017000403280170396002c001801b0006007c02b8018803f2cdc5548643009a00661cb886c801701940e583f101c629445558b39009605d43218b110016013458c828d16aa20341be833903062b8a00bc001002e000c00c801b9a0a293a00cc0650006038c00c8d051552012c587401982fa13640d68d050035005e00080651556294430486450d8a190468280d50345000660980190002003e5c58007800634145c44005802205d45bd4001802e000465680090052114405180290002374c65680170b22116400c8c13000a031400384fd08f2003c47d809c801f1bbc33c84fd00fe31b455740079522003c0224005802e000c0008cad0012114400c8c13030e00140578184800b002404740018052005c22c80191826000c00f805b00ba348c37286dd000200140038a5d145602b451c400788b2348c3738c99010624741954005800601740048005029e2972002c14108b2348c373868f0e8e32641ad859105fe0014003870717be04340838cb90b7a18041488735183900062c880c9010a00dc0008050806f062426c803680bb002404b405b9cde007a028c8fb1421007e01480170b22116400c8c13003e01a4028805b1a461b9c3778c990cf2017452a8a2b12da28e202ec083014e059c26e8b1480b7116427e8b3d008a029c26782890f56054a028c05100f20024001803d08b2136402f8d230dce1bb43778c990d3619e402e805b00d6060c62680d309b606dc09b89ac80d7000c02e846b0b2201ac52a8a39143e323c0b980a880d70f345678c4515c9017e0288009007a13f44d280111b4212dc05b825d00bd01a600f80170b220462000c4591a461b9432686e719320bfc1e68001159e1c84539405d8142004200fcc130032005c0148591003e02cc62e401f8006007c0a68a5d156e2dec0258b1c803f00f42c8822d02fa13640d68289107601ac45281b103c6235c081825d11720aac4628c09060e01541008db901ae007c6774029805219c401480170032304c2c884590006021c049806900ba13f423c86e70dca326436e80ab14ba28ac056c46b09f612cc66d40ab8b220e0c6848b0680d3021c049859108b20a1c02e84fd08f21b9c0c485910f56000c03482ff1d0a22a202ec009002211ac02e40a79472137459e409388b2024c27e80a48127000c2c88d230dce32640498d05014329746228b7a812728e41c18b2a810f164405540298052005c00c8c13010e066c04980031a0a0612043c017005232b42c880191826021c0de80c5050a229204eca91155e05a45414093995a0024228808f89fa02bc0084087805200e40b04029802e164400c8c1300520472042c1bd018a20a2014ce6f000600a4034cd0514b900a62c8809d051a00a44718069155e2c5438f815b15c901a62c8800308b201a4060888103ba07a40f288a511ae21ac1dd81270cc61b4c20c406982b610aa014c591013a0a3403588a503c6164414688d700522d5c557802f062500a60be888117c2029a00bc019182627cc0348ab9002e00a40428451014502160148c13003201a455c801714be2d1c2ab8d05170e0f9c22e8085163e133c3258d08810b01444f989f51c9900a6609801900d22ae43388d05182600645ae8a5f00d22ae400b8b6b0c822d1c4f989f50052021458f81890c2a0384316818f1cba1b641e98ca109a62f62042cba118f6021a014cb5d14be005c5b58649005e2d1c024828d077a05d4014808505ba021e6f18aec810b1ad41b9856b0ada397a014ca5f168e01240ba83bd16d6192434d8c8f11ae220414783c90052012411f81df03060cd472b8aec802f01440598b19002e32b452f80b303260f645ee81f115da067c0d78733163d005e6568a5f16ba00bc0248017010a2c7a00bcb5d195a297c03c817d0dea06bc00b8d6480d3304c00c8087011e01a46828b8680d32d1c0d2846113ea35ac327866900d2158c6f1843f0159023e6828b5d04ee2e1a043c4611826006465680698132297a025cda70c82316200bc01715d90066025801900ca01a40018d05157d01a602586c7003201a40d3808708a2097c2b18c3502fe3414001801109fa023a043c06904be006402581a7007a000c0e58dc90022299401e825f1b92378c58c80a115e501a66828c130032012c03480030022) (q (ReplayFast.packedGroup 6 0x39a00bc0010176005c5e48026802f00041ba80130bda000c34180490176005416e81731b7e018c066834503f21a4c65c401580022ebc00b400f8cde183c31b8647032232e2005c7310d0d00066098d05005613e400580010046098c6a480210272005401d854f0a9a029c281853101ee12ac2614001975e00640118037000201fc0078081034a0f9c6b580a50e7a3a1c3274001806a00c401b8471009a2f8403e804300022e8a01bc09508be319a01ac25b04de36ec0108470803313e400d8023003204d401a8037007d00d60118019026a00d401bc18b017e0f8201ac019004600d404b84cf08c2007401d80c319da016c02c804f0c9e330a01ac037004600640bc8135018604cc0f94019805613e400584f9003200fc011807f001e025401a805701d6019c02081e70bee012201ac02304e2381200cc02b09f2008c00c81971a720094020813901f6129c03b8d0501ee130a00cc0950046129c00c8097013a00d41f28424806b341402d4023804600ae0a2801c8047341401184f900360204015803500ea031c01f4035975e01fa015c07307fa02ec01c8263006a2ec4028806a804713e40118d050056017c022805f175e0d7c03640459a5e01a2015c00b175e098c0118d05008a03fc22f804f1822153c2a680490146142c299802b0d96190424a86cd01dd01166938045010a1b5438b872d0dae1a2c61786450cba05c413182a901d2023c45d80e10492081c36c4045985e1904366817104c6117c027854f0a9a142c29981290d95008e27c8023001500d615480b904c62ec42a488bf00aa014c43b402387ca341401a809d010e022c05d83751b7e0244027808d0046018201ac03500e202ec1ba8cad1b7e0244036804b009100d6682803504c615245d78263006a0aa405c83e5012a011c01c80bb03ce36fc45f8bb1009203d40de829f009a01140d2881b103e207416e82df04aa20aa023cccb175e0aa405c83e5013e0284023805b0132013c390864f0e8e196c33e86c31ada126424b808900920b7433d813f0152083c0fd81f70aaa0412044c0990cd231ec04b8189011100d61ba805b04b2324c1ba8baf0132013c390864f0d861d1c2ab8035055202e41fc80a9892a00dc2b985fb098e063c72e8d5c814f167c66e402380460122052c06701e20202032c345009100460cc812d05d609bc49b84b105c636e4095801080b336dc04e405184de0162025c087009617dc032401989b20062022c03906ea02ec0f380511b7e2f240248045004601b2000c0010475028e0008d4c8093000402440a1800224b204fc001126102760008a66813700044ac4099800228f204bc001145d024e000895a811f00042cb408d80022d92045c0011719021e0008af4810b000420d408180022e1a03fc001168d01e60008ab880eb00045764073800227d2038c001144501b60008ad280d30004571406780022c7a032c001158d018e0008a8680c30004592405f80022bc202dc00114c5015e0008b5c80a30004597404b80022b6a023c001148d00fe0008a5e806f00044994027800229da00bc0011529004e0008aa0801300044ab400780022552002c0011429000e560800188de00740008003002e002401e805108de001413f8003093609640038e8d0026257c55f80671a9e047c53c84fd119630bc0b88a890c8e19dc02d856301b2362c6e8862c80273414009845b000a001c74680510062002412c800315e604e4238808b009a071c5f08d9103922c8c0d08ba280270144003800909fa06944808065108d004617580470332004a003c00900060dd4003400980e600da003cd050095001660980070007009c00880510006164470a4003804e0144008846f04fe001402b8d0504be00f4001803f001200c41f28aa912a6155c04086410c8e19dc27e8e2d150a01ec02f8e5d00fe016c5e78d5c80bf058c0b88d3114e9015e6828003002211bc13f800500f22aa2028c0a5007f11bc5d7801a802300042378011003f02d400d40118022015c00f8c13000a02e43788aa6802300140018c13013e2ada002c02708b602646828037007e02e40138259000a2ebc00886090c821934028826f034a190c6bb804d051e324461a8a25078a018a028c003175e004430486470cee069427e8643009a11c4648811f03aa211c028400584b2009c001845b182627c45d78011034a339431b805f051e00141378a25078a018c038405f820e01843204005802213f40d28003012a01f4609846f00be001462286410c8e193433b872103aa013402ec11f1a8d00fe23780790015009e013846f0035009e01380bb0926009c01c81e7004e00fc05d8039029202d45d780111b7e000c5588a9f0bee2a1201fc027017600e40a48263175e004427e807500de047c026858902c600fa013c03708de017413f806d004e01ca02cc0590599009e01380691a0a000c01e82a90172098c4958b6307ae0a7414f8d5d0aa234da034c45907ca34141318c350006069415480b90a9a14f42ab8de300d228842548a2d00f601fc0978d8280ff00f404d407984c6304c0aa407384c6304c1548549017205542a7854d075614fc29c8195031e357407c4029830200a2036cbaf01490176682805c80d702ec356827100e501a652b817314410196026888680c319345e081ff1b11017e609800316f50176609816e80b7) (ReplayFast.packedGroup 4 0xc221800080073494000c01f00360004002801d00050016000800b0026001c3248019002e020c00240078002002c0098259192600040078027002e001400580130aae00641bd8573000e012400a8c2f0c8e19dc31b81c7001200940fa8021006609b4031834306c21cdc0ce819f03a600040058013002e00540e3805c80130004007800b0026155c1bd8573000e17ec0068c3b0002002c009803d04b2024c00483cb07ba0b0c659806e801b00f412c8deb044e173c5f7862c800f000400a8017000a003c0138c2f0c8a19742fd802d0c6e002c0098557003200f412c809b000e0d6c1378b6307ae0a3c68b826b001a07d40fe83430bce089c1c882db0312039407680630242048c2df834706023922007c0010c6e008c031800b0026006412c8017000a00542ab8011175601241a2800f1c5100460008259012600240fa820304da004403240238002002c009803d0126002403d84d90306355406984db068604dc6598557016209b200cc001002e001400a8093001205c40b38175004e018c02484d904de00a2005c0190c6e002a00cc001002e00143248b6a8017000400b8005005e304c03c868106f6144c00c8001002e00140178c1300f20aa4340837b0a26155c0fc82111a2e32e42b98213064a08cc2f385c10016093200cc55703f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21616 : (runProg 6 (evenMask 217) (s21616,get4 s21616 0) p21616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h55 h68 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4680 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z859 65),Z6618,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1765,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z5098 u22 22) u120 120),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1141,Z7057,Z1141,Z1141⟩,(R (R Z2061 u112 112) u120 120),Z3495⟩,⟨⟨Z510,(R Z5636 u112 112),Z510,Z510⟩,⟨(R u27 Z1377 27),Z7299,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2490 57),Z3786⟩,⟨⟨Z703,Z6250,Z703,Z703⟩,⟨Z1538,Z7697,Z1538,Z1538⟩,Z2804,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4772 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z6908,Z922,Z922⟩,(R u37 Z1885 37),(R u128 Z3294 128)⟩,⟨⟨Z334,(R (R Z5215 u22 22) u112 112),Z334,Z334⟩,⟨(R u119 Z1184 119),Z7087,(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u110 Z2150 110),Z3570⟩,⟨⟨Z566,Z6056,Z566,Z566⟩,⟨Z1394,Z7359,Z1394,Z1394⟩,(R u116 Z2578 116),Z3854⟩,⟨⟨Z726,Z6310,Z726,Z726⟩,(R u27 Z1570 27),(R u121 Z2934 121),(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4815 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z6947,Z985,Z985⟩,(R u101 Z1932 101),Z3372⟩,⟨⟨Z395,(R (R Z5424 u22 22) u112 112),Z395,Z395⟩,⟨Z1238,Z7149,Z1238,Z1238⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3632⟩,⟨⟨Z618,Z6112,Z618,Z618⟩,⟨(R Z1446 u124 124),Z7436,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u119 Z2632 119),Z3881⟩,⟨⟨(R Z774 u111 111),Z6368,(R Z774 u111 111),(R Z774 u111 111)⟩,(R Z1628 u64 64),(R u57 Z2953 57),Z4436⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4884 u8 8) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u116 Z1033 116),Z6998,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u47 (R u37 Z1973 37) 47),Z3434⟩,⟨⟨Z475,(R (R Z5488 u22 22) u112 112),Z475,Z475⟩,⟨Z1329,Z7229,Z1329,Z1329⟩,(R u110 Z2374 110),Z3668⟩,⟨⟨Z670,Z6170,Z670,Z670⟩,⟨Z1504,Z7531,Z1504,Z1504⟩,(R u101 Z2734 101),(R Z4032 u8 8)⟩,⟨⟨Z809,Z6482,Z809,Z809⟩,(R u128 Z1652 128),(R (R Z3076 u44 44) u52 52),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4716 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z6886,Z892,Z892⟩,Z1788,(R u110 Z3192 110)⟩,⟨⟨Z293,(R Z5131 u112 112),Z293,Z293⟩,⟨(R Z1145 u85 85),Z7065,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u57 Z2074 57),Z3512⟩,⟨⟨(R u27 Z524 27),(R (R Z5839 u112 112) u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),Z7312,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2537,Z3813⟩,⟨⟨(R u110 Z707 110),Z6260,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1542,Z7738,Z1542,Z1542⟩,(R (R u119 Z2854 119) u120 120),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4780 u8 8) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z6920,Z931,Z931⟩,(R u101 Z1891 101),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z352,Z5223,Z352,Z352⟩,⟨Z1201,Z7109,Z1201,Z1201⟩,(R u108 Z2158 108),Z3579⟩,⟨⟨Z592,Z6066,Z592,Z592⟩,⟨(R u27 Z1398 27),Z7400,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2582 116),Z3861⟩,⟨⟨(R u47 Z739 47),Z6316,(R u47 Z739 47),(R u47 Z739 47)⟩,(R u91 Z1586 91),(R u121 Z2941 121),(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4827 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1012 u4 4) u52 52),Z6956,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,(R u110 (R u101 Z1936 101) 110),Z3378⟩,⟨⟨Z403,(R (R Z5436 u22 22) u112 112),Z403,Z403⟩,⟨(R Z1250 u120 120),Z7188,(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2276,Z3639⟩,⟨⟨Z634,Z6126,Z634,Z634⟩,⟨Z1470,Z7450,Z1470,Z1470⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),(R Z3984 u8 8)⟩,⟨⟨Z783,Z6372,Z783,Z783⟩,Z1640,(R u121 Z2978 121),(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z4959 u22 22) u112 112),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z7037,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u119 (R u101 Z1996 101) 119),Z3443⟩,⟨⟨Z482,(R Z5498 u22 22),Z482,Z482⟩,⟨Z1347,Z7240,Z1347,Z1347⟩,(R (R u110 Z2379 110) u112 112),Z3691⟩,⟨⟨Z674,Z6196,Z674,Z674⟩,⟨Z1512,Z7634,Z1512,Z1512⟩,Z2754,(R Z4048 u8 8)⟩,⟨⟨Z817,Z6502,Z817,Z817⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),(R (R Z4564 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4756 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z906 u22 22),Z6891,(R Z906 u22 22),(R Z906 u22 22)⟩,(R Z1814 u100 100),(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨Z297,Z5194,Z297,Z297⟩,⟨(R u21 Z1150 21),Z7072,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u121 Z2106 121),Z3521⟩,⟨⟨(R u91 Z546 91),Z6034,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),Z7335,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2558,Z3828⟩,⟨⟨(R u110 Z712 110),Z6293,(R u110 Z712 110),(R u110 Z712 110)⟩,Z1550,Z2875,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4801 u8 8) u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z6929,Z935,Z935⟩,(R u101 Z1895 101),Z3319⟩,⟨⟨Z383,(R Z5248 u100 100),Z383,Z383⟩,⟨Z1219,Z7119,Z1219,Z1219⟩,(R u110 Z2162 110),Z3601⟩,⟨⟨(R u68 Z602 68),Z6071,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1403 27),Z7408,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2592,Z3866⟩,⟨⟨Z753,Z6338,Z753,Z753⟩,(R u91 Z1596 91),(R u121 Z2945 121),(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4839 u8 8) u100 100),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1018 68),Z6974,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u110 (R u101 Z1940 101) 110),Z3385⟩,⟨⟨(R u65 Z434 65),(R (R Z5450 u22 22) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7193,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2294 37),Z3645⟩,⟨⟨(R Z642 u5 5),Z6134,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),Z7502,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2700,(R Z4000 u8 8)⟩,⟨⟨Z790,Z6454,Z790,Z790⟩,Z1644,(R u121 Z2982 121),Z4480⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z5061,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1133,Z7042,Z1133,Z1133⟩,Z2017,Z3449⟩,⟨⟨Z488,(R (R Z5507 u22 22) u124 124),Z488,Z488⟩,⟨Z1355,Z7257,Z1355,Z1355⟩,(R u47 Z2389 47),Z3713⟩,⟨⟨Z682,Z6204,Z682,Z682⟩,⟨(R Z1521 u22 22),Z7644,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R (R Z2777 u22 22) u38 38),Z4100⟩,⟨⟨(R Z827 u112 112),Z6536,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1712,(R u121 Z3138 121),(R Z4584 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4766 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z6902,Z911,Z911⟩,(R (R (R Z1842 u4 4) u44 44) u52 52),(R u110 Z3204 110)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5209 u22 22),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z7083,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2137,Z3545⟩,⟨⟨(R u91 Z555 91),Z6044,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z7345,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 Z2568 116),Z3833⟩,⟨⟨(R u110 Z716 110),Z6302,(R u110 Z716 110),(R u110 Z716 110)⟩,(R u27 Z1554 27),(R u57 Z2929 57),Z4264⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4807 u8 8) u22 22),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z971 91),Z6936,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1899 101),Z3327⟩,⟨⟨(R u68 Z390 68),(R (R Z5323 u22 22) u120 120),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R (R Z1227 u8 8) u22 22),Z7129,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R Z2222 u111 111),Z3615⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z6102,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1423 91),Z7426,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2623 116),Z3875⟩,⟨⟨Z764,Z6358,Z764,Z764⟩,Z1614,(R u57 Z2949 57),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4857 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1027 68),Z6984,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u47 (R u37 Z1960 37) 47),Z3408⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5469 u22 22) u100 100) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7205,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u110 (R u101 Z2311 101) 110),Z3661⟩,⟨⟨Z665,Z6139,Z665,Z665⟩,⟨(R Z1499 u85 85),Z7513,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u37 (R u21 Z2719 21) 37),(R Z4020 u8 8)⟩,⟨⟨(R Z803 u8 8),Z6461,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u128 Z1648 128),(R u121 (R u91 Z3038 91) 121),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5089 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1137,Z7050,Z1137,Z1137⟩,(R (R Z2035 u8 8) u38 38),Z3475⟩,⟨⟨Z506,Z5536,Z506,Z506⟩,⟨(R u27 Z1364 27),Z7295,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u47 Z2403 47),Z3763⟩,⟨⟨Z698,Z6236,Z698,Z698⟩,⟨Z1529,Z7664,Z1529,Z1529⟩,(R Z2800 u120 120),(R Z4131 u22 22)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6560,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1737 u38 38),Z3155,(R Z4652 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4684 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z866 65),Z6620,(R u65 Z866 65),(R u65 Z866 65)⟩,Z1773,(R u128 Z3186 128)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z5104,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1142 u85 85),Z7058,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3496⟩,⟨⟨Z511,(R Z5656 u112 112),Z511,Z511⟩,⟨(R u91 Z1378 91),Z7304,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2516 121),Z3792⟩,⟨⟨(R u110 Z704 110),Z6254,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1539,Z7702,Z1539,Z1539⟩,(R Z2805 u120 120),(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4773 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z6909,Z924,Z924⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z348,(R Z5216 u22 22),Z348,Z348⟩,⟨(R u119 Z1193 119),Z7092,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u110 (R u108 Z2154 108) 110),Z3572⟩,⟨⟨Z577,Z6058,Z577,Z577⟩,⟨(R u27 Z1395 27),Z7367,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2579 116),Z3858⟩,⟨⟨(R u47 Z728 47),Z6311,(R u47 Z728 47),(R u47 Z728 47)⟩,(R u91 Z1580 91),(R u121 Z2935 121),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4816 u8 8) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z6949,Z989,Z989⟩,(R u110 (R u101 Z1933 101) 110),Z3373⟩,⟨⟨(R u68 Z396 68),(R Z5425 u22 22),(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1241,Z7176,Z1241,Z1241⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3633⟩,⟨⟨Z621,Z6114,Z621,Z621⟩,⟨Z1447,Z7441,Z1447,Z1447⟩,(R u119 Z2639 119),(R Z3976 u8 8)⟩,⟨⟨(R Z775 u111 111),Z6369,(R Z775 u111 111),(R Z775 u111 111)⟩,(R Z1629 u64 64),(R u57 Z2954 57),(R Z4444 u112 112)⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R (R Z4885 u8 8) u112 112) u120 120),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z7001,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,(R u101 Z1985 101),Z3436⟩,⟨⟨Z478,(R (R (R Z5490 u22 22) u112 112) u120 120),Z478,Z478⟩,⟨Z1330,Z7230,Z1330,Z1330⟩,(R (R u110 Z2376 110) u112 112),Z3670⟩,⟨⟨Z671,Z6174,Z671,Z671⟩,⟨Z1506,Z7536,Z1506,Z1506⟩,(R u119 (R u101 Z2738 101) 119),(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z811,Z6494,Z811,Z811⟩,Z1653,(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4724 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z6887,Z898,Z898⟩,Z1791,(R u128 Z3195 128)⟩,⟨⟨Z294,(R Z5141 u112 112),Z294,Z294⟩,⟨(R Z1146 u85 85),Z7068,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u57 Z2076 57),Z3515⟩,⟨⟨(R u27 Z528 27),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1382 91),Z7332,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2541,Z3816⟩,⟨⟨Z708,Z6262,Z708,Z708⟩,⟨Z1544,Z7745,Z1544,Z1544⟩,(R (R u119 Z2855 119) u120 120),Z4184⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4781 u8 8) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z6922,Z932,Z932⟩,(R u101 Z1892 101),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u68 Z380 68),Z5224,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1206,Z7110,Z1206,Z1206⟩,(R u108 Z2159 108),Z3589⟩,⟨⟨(R u68 Z593 68),Z6068,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1399 27),Z7401,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2583 116),Z3862⟩,⟨⟨(R u47 Z742 47),Z6318,(R u47 Z742 47),(R u47 Z742 47)⟩,(R u91 Z1590 91),(R u121 Z2942 121),(R (R Z4355 u22 22) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4828 u8 8) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z6971,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,(R u101 Z1937 101),Z3380⟩,⟨⟨Z406,(R Z5437 u22 22),Z406,Z406⟩,⟨(R Z1252 u120 120),Z7190,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u47 (R u37 Z2287 37) 47),Z3641⟩,⟨⟨Z637,Z6130,Z637,Z637⟩,⟨Z1476,Z7453,Z1476,Z1476⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z3988 u8 8)⟩,⟨⟨Z784,Z6390,Z784,Z784⟩,(R u128 Z1641 128),(R u121 Z2979 121),Z4464⟩⟩,⟨⟨⟨(R u68 Z188 68),(R (R Z4962 u22 22) u120 120),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z7038,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u101 Z1997 101),Z3445⟩,⟨⟨Z483,(R (R (R Z5503 u22 22) u120 120) u124 124),Z483,Z483⟩,⟨Z1350,Z7245,Z1350,Z1350⟩,(R u110 Z2380 110),Z3692⟩,⟨⟨Z676,Z6198,Z676,Z676⟩,⟨Z1513,Z7635,Z1513,Z1513⟩,Z2755,Z4072⟩,⟨⟨Z820,Z6503,Z820,Z820⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),(R Z4572 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4757 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u22 22),Z6892,(R Z908 u22 22),(R Z908 u22 22)⟩,(R Z1815 u100 100),(R u128 Z3199 128)⟩,⟨⟨Z298,Z5197,Z298,Z298⟩,⟨(R u21 Z1151 21),Z7073,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2112,Z3522⟩,⟨⟨(R u91 Z548 91),Z6038,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z7340,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2560,Z3829⟩,⟨⟨(R u110 Z713 110),Z6294,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1551,(R (R (R Z2880 u52 52) u55 55) u64 64),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4802 u8 8) u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z6932,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1896 101),Z3321⟩,⟨⟨(R u68 Z384 68),(R Z5264 u120 120),(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R (R Z1222 u8 8) u22 22),Z7120,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2170,Z3602⟩,⟨⟨Z603,Z6072,Z603,Z603⟩,⟨(R u27 Z1404 27),Z7423,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2594,Z3868⟩,⟨⟨Z755,Z6339,Z755,Z755⟩,(R u91 Z1597 91),Z2946,(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4842 u8 8) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 Z1019 116),Z6979,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1941 101),Z3386⟩,⟨⟨(R u65 Z437 65),(R (R Z5454 u22 22) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7194,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u37 Z2296 37),Z3656⟩,⟨⟨(R Z643 u5 5),Z6136,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1495 u85 85),Z7503,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u37 Z2706 37),(R Z4004 u8 8)⟩,⟨⟨(R Z798 u8 8),Z6456,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u128 Z1645 128),(R u57 (R u27 Z3003 27) 57),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),(R Z5063 u100 100),(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨Z1134,Z7043,Z1134,Z1134⟩,Z2028,Z3469⟩,⟨⟨Z497,Z5510,Z497,Z497⟩,⟨Z1356,Z7262,Z1356,Z1356⟩,(R u47 Z2392 47),Z3750⟩,⟨⟨Z683,Z6233,Z683,Z683⟩,⟨(R Z1526 u22 22),Z7649,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R (R Z2778 u22 22) u38 38),(R Z4108 u120 120)⟩,⟨⟨(R Z829 u112 112),Z6538,(R Z829 u112 112),(R Z829 u112 112)⟩,Z1726,(R u121 Z3143 121),(R Z4588 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4768 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z6905,Z914,Z914⟩,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5211 u22 22),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1180,Z7084,Z1180,Z1180⟩,(R (R Z2140 u44 44) u46 46),Z3550⟩,⟨⟨(R u91 Z557 91),Z6046,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z7350,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u116 Z2570 116),Z3835⟩,⟨⟨(R u110 Z717 110),Z6304,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u27 Z1558 27),(R u121 Z2930 121),Z4268⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4809 u8 8) u22 22) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z977 91),Z6937,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1901 101),Z3337⟩,⟨⟨(R u68 Z391 68),(R (R Z5412 u120 120) u124 124),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1228,Z7134,Z1228,Z1228⟩,(R u108 Z2253 108),Z3616⟩,⟨⟨(R u68 Z608 68),Z6104,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1425 91),Z7431,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u119 (R u116 Z2626 116) 119),Z3876⟩,⟨⟨Z771,Z6362,Z771,Z771⟩,Z1617,(R u57 Z2950 57),Z4424⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4861 u8 8) u100 100) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1028 116),Z6989,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u37 Z1962 37),Z3413⟩,⟨⟨Z455,(R (R Z5472 u22 22) u100 100),Z455,Z455⟩,⟨Z1307,Z7207,Z1307,Z1307⟩,(R u101 Z2320 101),Z3663⟩,⟨⟨Z666,Z6140,Z666,Z666⟩,⟨Z1500,Z7514,Z1500,Z1500⟩,(R u37 (R u21 Z2720 21) 37),(R (R Z4022 u8 8) u112 112)⟩,⟨⟨Z804,Z6462,Z804,Z804⟩,Z1649,(R u121 (R u91 Z3040 91) 121),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5090 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1138,Z7053,Z1138,Z1138⟩,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3488⟩,⟨⟨Z507,(R Z5591 u112 112),Z507,Z507⟩,⟨(R u27 Z1365 27),Z7296,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u47 Z2404 47),Z3775⟩,⟨⟨Z700,Z6238,Z700,Z700⟩,⟨Z1531,Z7688,Z1531,Z1531⟩,(R Z2801 u120 120),Z4140⟩,⟨⟨(R u1 Z840 1),Z6570,(R u1 Z840 1),(R u1 Z840 1)⟩,(R Z1760 u100 100),Z3158,(R (R Z4660 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z872 65),Z6884,(R u65 Z872 65),(R u65 Z872 65)⟩,Z1786,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z5120 u112 112),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1143 u85 85),Z7059,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3508⟩,⟨⟨Z512,(R Z5691 u112 112),Z512,Z512⟩,⟨(R u91 Z1379 91),Z7309,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2523 121),Z3810⟩,⟨⟨Z705,Z6256,Z705,Z705⟩,⟨Z1540,Z7709,Z1540,Z1540⟩,(R u119 Z2850 119),(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4777 u8 8) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z6914,Z927,Z927⟩,(R u101 Z1889 101),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z349,(R (R Z5218 u22 22) u120 120),Z349,Z349⟩,⟨(R u119 Z1194 119),Z7107,(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u110 (R u108 Z2155 108) 110),Z3574⟩,⟨⟨(R Z588 u44 44),Z6062,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1396 27),Z7374,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 Z2580 116),Z3859⟩,⟨⟨(R u47 Z733 47),Z6312,(R u47 Z733 47),(R u47 Z733 47)⟩,(R u91 Z1584 91),(R u121 Z2936 121),(R (R Z4332 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4823 u8 8) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z6950,Z1000,Z1000⟩,(R u101 Z1934 101),Z3375⟩,⟨⟨(R u68 Z397 68),(R (R Z5427 u22 22) u120 120),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1244,Z7178,Z1244,Z1244⟩,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z3635⟩,⟨⟨Z624,Z6122,Z624,Z624⟩,⟨(R u21 Z1455 21),Z7444,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u116 Z2677 116),(R Z3980 u8 8)⟩,⟨⟨(R Z776 u111 111),Z6370,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1634,(R u57 Z2956 57),Z4448⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4887 u8 8) u112 112),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z7006,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,(R u119 (R u101 Z1987 101) 119),Z3437⟩,⟨⟨Z480,(R (R (R Z5491 u22 22) u112 112) u124 124),Z480,Z480⟩,⟨Z1331,Z7238,Z1331,Z1331⟩,(R (R u110 Z2377 110) u112 112),Z3689⟩,⟨⟨Z672,Z6186,Z672,Z672⟩,⟨Z1507,Z7543,Z1507,Z1507⟩,(R u119 (R u101 Z2740 101) 119),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z814,Z6498,Z814,Z814⟩,(R u37 (R u1 Z1666 1) 37),Z3105,(R Z4544 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4753 u8 8) u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z904 u22 22),Z6889,(R Z904 u22 22),(R Z904 u22 22)⟩,(R Z1812 u100 100),(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨Z295,Z5146,Z295,Z295⟩,⟨Z1147,Z7070,Z1147,Z1147⟩,(R u121 Z2093 121),Z3517⟩,⟨⟨(R u27 Z531 27),Z6030,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),Z7333,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2547,Z3817⟩,⟨⟨Z709,Z6264,Z709,Z709⟩,⟨Z1545,Z7773,Z1545,Z1545⟩,(R (R u119 Z2856 119) u120 120),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4799 u8 8) u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z6923,Z933,Z933⟩,(R u101 Z1893 101),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z381,(R Z5231 u120 120),Z381,Z381⟩,⟨Z1208,Z7115,Z1208,Z1208⟩,(R u110 Z2160 110),Z3596⟩,⟨⟨(R u68 Z596 68),Z6069,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1400 27),Z7402,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2585,Z3863⟩,⟨⟨Z751,Z6320,Z751,Z751⟩,(R u91 Z1591 91),(R u121 Z2943 121),(R (R Z4356 u22 22) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4831 u8 8) u112 112),Z88,Z88⟩,⟨(R (R Z1014 u4 4) u52 52),Z6972,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u101 Z1938 101),Z3382⟩,⟨⟨(R u1 Z411 1),(R (R Z5439 u22 22) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1253 u120 120),Z7191,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u47 (R u37 Z2290 37) 47),Z3642⟩,⟨⟨(R Z639 u5 5),Z6132,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1477,Z7458,Z1477,Z1477⟩,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨Z787,Z6450,Z787,Z787⟩,(R u128 Z1642 128),(R u121 Z2980 121),Z4472⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R Z5058 u22 22),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z7039,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u119 (R u101 Z2000 101) 119),Z3446⟩,⟨⟨Z484,(R (R Z5504 u22 22) u120 120),Z484,Z484⟩,⟨Z1351,Z7249,Z1351,Z1351⟩,(R (R u110 Z2381 110) u112 112),Z3694⟩,⟨⟨Z677,Z6200,Z677,Z677⟩,⟨Z1516,Z7640,Z1516,Z1516⟩,Z2764,(R Z4084 u100 100)⟩,⟨⟨(R Z825 u112 112),Z6504,(R Z825 u112 112),(R Z825 u112 112)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z3136 121),(R (R Z4576 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4761 u8 8) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z909 u22 22),Z6893,(R Z909 u22 22),(R Z909 u22 22)⟩,Z1817,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨Z300,(R Z5204 u120 120),Z300,Z300⟩,⟨Z1154,Z7074,Z1154,Z1154⟩,Z2117,Z3524⟩,⟨⟨(R u91 Z550 91),Z6040,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z7343,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2561,Z3830⟩,⟨⟨Z714,Z6295,Z714,Z714⟩,Z1552,(R (R (R Z2881 u52 52) u55 55) u64 64),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4803 u8 8) u22 22) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z6934,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1897 101),Z3322⟩,⟨⟨(R u68 Z385 68),(R (R Z5294 u112 112) u120 120),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R Z1224 u8 8) u22 22),Z7125,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u108 Z2198 108),Z3603⟩,⟨⟨(R u108 Z604 108),Z6090,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1421 91),Z7424,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2616 u52 52) u55 55),Z3873⟩,⟨⟨Z758,Z6340,Z758,Z758⟩,(R u91 Z1598 91),(R u57 Z2947 57),Z4372⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4849 u8 8) u100 100),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 Z1022 116),Z6982,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1958,Z3388⟩,⟨⟨(R u65 Z441 65),(R (R Z5457 u22 22) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7199,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u110 (R u101 Z2307 101) 110),Z3658⟩,⟨⟨(R Z644 u5 5),Z6137,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1496,Z7504,Z1496,Z1496⟩,(R u37 Z2708 37),(R Z4008 u8 8)⟩,⟨⟨(R Z799 u8 8),Z6458,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1646,(R u57 (R u27 Z3012 27) 57),Z4492⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),(R Z5066 u112 112),(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨Z1135,Z7044,Z1135,Z1135⟩,(R (R Z2033 u8 8) u38 38),Z3470⟩,⟨⟨Z499,Z5521,Z499,Z499⟩,⟨Z1357,Z7269,Z1357,Z1357⟩,(R u47 Z2395 47),Z3756⟩,⟨⟨Z685,Z6234,Z685,Z685⟩,⟨Z1527,Z7652,Z1527,Z1527⟩,(R (R Z2779 u22 22) u38 38),(R Z4112 u124 124)⟩,⟨⟨Z830,Z6540,Z830,Z830⟩,(R Z1734 u38 38),(R u121 Z3144 121),(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4770 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z6906,Z920,Z920⟩,(R u37 Z1879 37),(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨(R Z326 u5 5),(R (R Z5212 u22 22) u100 100),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u119 Z1181 119),Z7085,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u110 (R u108 Z2144 108) 110),Z3564⟩,⟨⟨(R u91 Z558 91),Z6048,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z7353,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u116 Z2571 116),Z3840⟩,⟨⟨Z718,Z6306,Z718,Z718⟩,(R u27 Z1559 27),(R u121 Z2931 121),(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4811 u8 8) u22 22),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z980 91),Z6938,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1902 101),Z3339⟩,⟨⟨(R u68 Z392 68),(R Z5420 u22 22),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1232,Z7137,Z1232,Z1232⟩,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z3619⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z6106,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1426 91),Z7434,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u119 (R u116 Z2627 116) 119),Z3879⟩,⟨⟨(R Z772 u111 111),Z6364,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1620,(R u57 Z2951 57),Z4428⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4862 u8 8) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1029 68),Z6992,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u47 (R u37 Z1969 37) 47),Z3415⟩,⟨⟨Z469,(R Z5480 u22 22),Z469,Z469⟩,⟨Z1324,Z7227,Z1324,Z1324⟩,(R u101 Z2322 101),Z3665⟩,⟨⟨Z668,Z6158,Z668,Z668⟩,⟨Z1501,Z7523,Z1501,Z1501⟩,(R u119 (R u101 Z2729 101) 119),(R (R Z4024 u8 8) u112 112)⟩,⟨⟨Z805,Z6463,Z805,Z805⟩,(R u128 Z1650 128),(R u121 (R u91 Z3041 91) 121),Z4520⟩⟩,⟨⟨⟨Z247,(R Z5094 u22 22),Z247,Z247⟩,⟨Z1139,Z7054,Z1139,Z1139⟩,(R (R Z2059 u100 100) u112 112),Z3489⟩,⟨⟨Z508,(R Z5601 u112 112),Z508,Z508⟩,⟨(R u27 Z1371 27),Z7297,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u47 Z2444 47),Z3776⟩,⟨⟨(R u110 Z701 110),Z6246,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1536,Z7689,Z1536,Z1536⟩,(R Z2802 u120 120),Z4144⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6590,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1761 u100 100),Z3167,(R (R Z4664 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4712 u120 120) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,Z6885,Z883,Z883⟩,Z1787,(R u128 Z3188 128)⟩,⟨⟨Z287,Z5127,Z287,Z287⟩,⟨(R Z1144 u85 85),Z7060,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u57 Z2067 57),Z3509⟩,⟨⟨(R u27 Z518 27),(R Z5736 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z7310,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2529 121),Z3811⟩,⟨⟨(R u110 Z706 110),Z6258,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1541,Z7733,Z1541,Z1541⟩,(R (R u119 Z2853 119) u120 120),Z4168⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4778 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z6917,Z930,Z930⟩,(R u101 Z1890 101),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z350,(R (R Z5219 u22 22) u124 124),Z350,Z350⟩,⟨(R Z1195 u85 85),Z7108,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u110 (R u108 Z2156 108) 110),Z3575⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z6064,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1397 27),Z7399,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2581 116),Z3860⟩,⟨⟨(R u47 Z734 47),Z6314,(R u47 Z734 47),(R u47 Z734 47)⟩,(R u91 Z1585 91),(R u121 Z2939 121),(R (R Z4344 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4826 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u52 52),Z6951,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1935 101),Z3376⟩,⟨⟨(R u68 Z398 68),(R (R Z5433 u22 22) u100 100),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R Z1249 u120 120),Z7180,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z3637⟩,⟨⟨Z628,Z6124,Z628,Z628⟩,⟨(R u21 Z1461 21),Z7445,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R Z3982 u8 8)⟩,⟨⟨Z777,Z6371,Z777,Z777⟩,(R u128 Z1636 128),(R u121 Z2977 121),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z4956 u22 22) u100 100),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z7013,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u101 Z1988 101),Z3441⟩,⟨⟨Z481,(R (R Z5495 u22 22) u120 120),Z481,Z481⟩,⟨Z1344,Z7239,Z1344,Z1344⟩,(R (R u110 Z2378 110) u112 112),Z3690⟩,⟨⟨Z673,Z6190,Z673,Z673⟩,⟨Z1510,Z7633,Z1510,Z1510⟩,Z2753,(R Z4044 u8 8)⟩,⟨⟨Z815,Z6501,Z815,Z815⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),(R Z4560 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4755 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z905 u22 22),Z6890,(R Z905 u22 22),(R Z905 u22 22)⟩,(R Z1813 u100 100),(R u128 Z3197 128)⟩,⟨⟨Z296,(R Z5193 u22 22),Z296,Z296⟩,⟨Z1148,Z7071,Z1148,Z1148⟩,(R u121 Z2100 121),Z3519⟩,⟨⟨(R u91 Z544 91),Z6032,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z7334,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2551,Z3823⟩,⟨⟨(R u110 Z710 110),Z6282,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1548,(R (R u119 Z2857 119) u120 120),(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4800 u8 8) u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z6924,Z934,Z934⟩,(R u101 Z1894 101),Z3317⟩,⟨⟨Z382,Z5235,Z382,Z382⟩,⟨Z1210,Z7118,Z1210,Z1210⟩,(R u110 Z2161 110),Z3599⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z6070,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1402 27),Z7403,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2587,Z3864⟩,⟨⟨Z752,Z6337,Z752,Z752⟩,(R u91 Z1592 91),(R u121 Z2944 121),(R (R Z4360 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4838 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1015 u4 4) u52 52),Z6973,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,(R u110 (R u101 Z1939 101) 110),Z3384⟩,⟨⟨Z429,(R (R Z5447 u22 22) u112 112),Z429,Z429⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7192,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u47 (R u37 Z2291 37) 47),Z3644⟩,⟨⟨(R Z640 u5 5),Z6133,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1483,Z7465,Z1483,Z1483⟩,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R Z3996 u8 8)⟩,⟨⟨Z789,Z6452,Z789,Z789⟩,Z1643,(R u121 Z2981 121),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z5059,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1132,Z7041,Z1132,Z1132⟩,Z2011,Z3447⟩,⟨⟨Z485,(R (R Z5505 u22 22) u120 120),Z485,Z485⟩,⟨Z1354,Z7254,Z1354,Z1354⟩,(R u47 Z2388 47),Z3696⟩,⟨⟨Z679,Z6202,Z679,Z679⟩,⟨Z1519,Z7643,Z1519,Z1519⟩,(R (R Z2776 u22 22) u38 38),(R Z4096 u112 112)⟩,⟨⟨(R Z826 u112 112),Z6534,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z3137 121),(R (R Z4580 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4764 u8 8) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,Z6898,Z910,Z910⟩,Z1819,(R u110 Z3201 110)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z5208 u22 22),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1156,Z7079,Z1156,Z1156⟩,Z2126,Z3525⟩,⟨⟨(R u91 Z554 91),Z6042,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z7344,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2563 u52 52),Z3831⟩,⟨⟨(R u110 Z715 110),Z6296,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1553,(R (R (R Z2884 u52 52) u55 55) u64 64),(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4806 u8 8) u22 22) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),Z6935,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1898 101),Z3326⟩,⟨⟨(R u68 Z386 68),(R (R Z5320 u22 22) u112 112),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1225 u8 8) u22 22),Z7128,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u108 Z2205 108),Z3613⟩,⟨⟨(R u68 Z605 68),Z6092,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1422 91),Z7425,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u119 (R u116 Z2621 116) 119),Z3874⟩,⟨⟨Z761,Z6354,Z761,Z761⟩,Z1606,(R u57 Z2948 57),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4856 u8 8) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z6983,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,(R u37 Z1959 37),Z3390⟩,⟨⟨(R u65 Z443 65),(R (R Z5460 u22 22) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7204,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u110 (R u101 Z2310 101) 110),Z3660⟩,⟨⟨Z647,Z6138,Z647,Z647⟩,⟨(R Z1498 u85 85),Z7512,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u37 (R u21 Z2710 21) 37),(R (R Z4012 u8 8) u100 100)⟩,⟨⟨(R Z801 u8 8),Z6460,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u128 Z1647 128),(R u57 (R u27 Z3014 27) 57),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5069 u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1136,Z7045,Z1136,Z1136⟩,(R (R Z2034 u8 8) u38 38),Z3472⟩,⟨⟨Z501,(R Z5532 u100 100),Z501,Z501⟩,⟨Z1358,Z7293,Z1358,Z1358⟩,(R u47 Z2401 47),Z3762⟩,⟨⟨Z688,Z6235,Z688,Z688⟩,⟨Z1528,Z7657,Z1528,Z1528⟩,Z2797,Z4116⟩,⟨⟨(R u1 Z833 1),Z6558,(R u1 Z833 1),(R u1 Z833 1)⟩,(R Z1735 u38 38),(R u121 Z3149 121),(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4771 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z6907,Z921,Z921⟩,(R u37 Z1880 37),(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨Z331,(R Z5213 u22 22),Z331,Z331⟩,⟨(R u119 Z1183 119),Z7086,(R u119 Z1183 119),(R u119 Z1183 119)⟩,(R u110 Z2148 110),Z3569⟩,⟨⟨Z565,Z6054,Z565,Z565⟩,⟨(R u91 Z1393 91),Z7354,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2574,Z3841⟩,⟨⟨Z724,Z6309,Z724,Z724⟩,(R u27 Z1565 27),(R u121 Z2933 121),(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4813 u8 8),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z982 91),Z6943,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1904 101),Z3341⟩,⟨⟨Z393,(R (R Z5421 u22 22) u100 100),Z393,Z393⟩,⟨Z1235,Z7142,Z1235,Z1235⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3620⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z6110,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1428 91),Z7435,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2630 116),Z3880⟩,⟨⟨(R Z773 u111 111),Z6366,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1623,(R u57 Z2952 57),(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4876 u8 8) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z6993,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,(R u37 Z1971 37),Z3417⟩,⟨⟨Z471,(R (R Z5484 u22 22) u120 120),Z471,Z471⟩,⟨Z1326,Z7228,Z1326,Z1326⟩,(R u110 Z2362 110),Z3666⟩,⟨⟨Z669,Z6160,Z669,Z669⟩,⟨Z1503,Z7528,Z1503,Z1503⟩,(R u101 Z2732 101),(R Z4028 u8 8)⟩,⟨⟨Z806,Z6464,Z806,Z806⟩,(R u128 Z1651 128),(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5095 u22 22) u112 112),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1140,Z7056,Z1140,Z1140⟩,(R (R Z2060 u100 100) u120 120),Z3491⟩,⟨⟨Z509,(R (R Z5634 u112 112) u120 120),Z509,Z509⟩,⟨(R u27 Z1372 27),Z7298,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3784⟩,⟨⟨Z702,Z6248,Z702,Z702⟩,⟨Z1537,Z7694,Z1537,Z1537⟩,(R Z2803 u120 120),Z4148⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6592,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1763,(R Z3180 u64 64),(R Z4668 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21616 ok21616)
