import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s20688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 806229005090111500) (lf 57349) (lf 57349)) (node (lf 3288719375) (lf 130849266335758) (lf 3288719375) (lf 3288719375)) (lf 14832853147) (lf 3162395)) (node (node (lf 11812348040) (lf 1112518862144634928) (lf 11812348040) (lf 11812348040)) (node (lf 12953526453) (lf 999889283538616356) (lf 12953526453) (lf 12953526453)) (lf 131407143526599) (lf 3211615)) (node (node (lf 14832345243) (lf 738665111048454152) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 8781713137456840015942) (lf 12953575611) (lf 12953575611)) (lf 663601) (lf 1144006673658003496)) (node (node (lf 1384489) (lf 8191147079233580695564) (lf 1384489) (lf 1384489)) (lf 1679499) (lf 9445872513899808129212) (lf 864790094165835828))) (node (node (node (lf 872488965) (lf 98416625664014) (lf 872488965) (lf 872488965)) (node (lf 97318390276241) (lf 6936768489915630878746) (lf 97318390276241) (lf 97318390276241)) (lf 1135028616763637916) (lf 3309867)) (node (node (lf 12080873624) (lf 999907980940656710) (lf 12080873624) (lf 12080873624)) (node (lf 138001528610971) (lf 9445579739234849751088) (lf 138001528610971) (lf 138001528610971)) (lf 8120770601) (lf 3252619)) (node (node (lf 52228882915343) (lf 8191201120230085984264) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115691421873) (lf 9445795936206219739228) (lf 106115691421873) (lf 106115691421873)) (lf 16980549861) (lf 1008916277022687304)) (node (node (lf 828759099802173604) (lf 9445624755439914237964) (lf 828759099802173604) (lf 828759099802173604)) (lf 6376005711) (lf 9445881521099733975230) (lf 8264852999531353325596))) (node (node (node (lf 891803995751907463) (lf 1112479278249050138) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1482805) (lf 8781541976481743814682) (lf 1482805) (lf 1482805)) (lf 9371950412022486253726) (lf 3309885)) (node (node (lf 12416393353) (lf 140754065293392) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 9445795912016963928112) (lf 35738221977629) (lf 35738221977629)) (lf 139104127639781) (lf 86871083409438)) (node (node (lf 6510092317) (lf 8781641045777941495816) (lf 6510092317) (lf 6510092317)) (lf 1671368) (lf 17114833147) (lf 963856091828633628)) (node (node (lf 4094042157) (lf 891797393312530446) (lf 4094042157) (lf 4094042157)) (lf 14430134419) (lf 141304359002305) (lf 8264952087519248678956))) (node (node (node (lf 147337511141389) (lf 98417297195044) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466535) (lf 8707655926492527198244) (lf 1466535) (lf 1466535)) (lf 140752589668572) (lf 3244369)) (node (node (lf 8043618172539944263818) (lf 74772159512584) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472861) (lf 9445732868219250393148) (lf 139101174472861) (lf 139101174472861)) (lf 909421) (lf 864776899690758172)) (node (node (lf 125906229436579) (lf 8117261023746805940236) (lf 125906229436579) (lf 125906229436579)) (lf 44535120453641) (lf 141304224768237) (lf 783718703803252776)) (node (node (lf 59927477723149) (lf 1071953475719790606) (lf 59927477723149) (lf 59927477723149)) (lf 14430052505) (lf 3326217) (lf 1112479277041090568)))) (node (node (node (node (lf 286727) (lf 806241099718197260) (lf 286727) (lf 286727)) (node (lf 4228243471) (lf 1071977664975962126) (lf 4228243471) (lf 4228243471)) (lf 14698569883) (lf 3326235)) (node (node (lf 5570256915) (lf 1153018270221000752) (lf 5570256915) (lf 5570256915)) (node (lf 12953526441) (lf 8191345250811324891172) (lf 12953526441) (lf 12953526441)) (lf 1108012517094375590) (lf 3514795)) (node (node (lf 12684861581) (lf 9445471630853560107016) (lf 12684861581) (lf 12684861581)) (node (lf 12819325087) (lf 1071977664975962192) (lf 12819325087) (lf 12819325087)) (lf 2007219) (lf 900818890849321012)) (node (node (lf 3288670245) (lf 7305757406889440149516) (lf 3288670245) (lf 3288670245)) (lf 1925339) (lf 70927023726687) (lf 1008908580776837178))) (node (node (node (lf 1006706695) (lf 108863664209934) (lf 1006706695) (lf 1006706695)) (node (lf 864788446912544936) (lf 8191147086930162090010) (lf 864788446912544936) (lf 864788446912544936)) (lf 69825364451415) (lf 3178801)) (node (node (lf 10671562903) (lf 135804450734160) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 8707755012281399296048) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 909419) (lf 3375485)) (node (node (lf 104464276209814) (lf 891787498379329544) (lf 104464276209814) (lf 104464276209814)) (lf 141300197728441) (lf 974951) (lf 1117010364661170262)) (node (node (lf 828759099802157192) (lf 1071933684510752780) (lf 828759099802157192) (lf 828759099802157192)) (lf 7449731143) (lf 8658083961) (lf 8264952078723155656732))) (node (node (node (lf 9740205152082650513412) (lf 98416626106394) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363716799950764785700) (lf 1071941381092147226) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 6510338141) (lf 3522881)) (node (node (lf 1269787) (lf 6493884492663606050824) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899919622172) (lf 8707755018878469062716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1067481769849749676) (lf 95667176431662)) (node (node (lf 1297089473536032792) (lf 9445804897225986129928) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 1630279) (lf 17114816699) (lf 756691608480841758)) (node (node (lf 3020201997) (lf 1062934181702746126) (lf 3020201997) (lf 3020201997)) (lf 1761367) (lf 141303956119745) (lf 9298023798844391161900))) (node (node (node (lf 918820095555379338) (lf 999897534573559844) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2023615) (lf 846766895268331556) (lf 2023615) (lf 2023615)) (lf 1053968771944571042) (lf 3391829)) (node (node (lf 1946378253) (lf 1152996279987585032) (lf 1946378253) (lf 1946378253)) (node (lf 139100905906333) (lf 990900775847329862) (lf 139100905906333) (lf 139100905906333)) (lf 1056879) (lf 783713205909569566)) (node (node (lf 810742502202319010) (lf 6936714439023520940044) (lf 810742502202319010) (lf 810742502202319010)) (lf 13490512009) (lf 141304224719085) (lf 1008898685172187176)) (node (node (lf 103915728511117) (lf 990895278289027086) (lf 103915728511117) (lf 103915728511117)) (lf 16711950489) (lf 3260685) (lf 891811141637423112)))) (node (node (node (node (lf 548899) (lf 76973800554508) (lf 548899) (lf 548899)) (node (lf 131404458762415) (lf 6493992588950267789338) (lf 131404458762415) (lf 131404458762415)) (lf 12839366271999406669852) (lf 3178789)) (node (node (lf 1728659) (lf 103362079621180) (lf 1728659) (lf 1728659)) (node (lf 16711622825) (lf 8707863092075386617892) (lf 16711622825) (lf 16711622825)) (lf 6912811049) (lf 3309933)) (node (node (lf 990895282651873420) (lf 8117360100739585015816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325151) (lf 1153043558988234832) (lf 17114325151) (lf 17114325151)) (lf 8389599349) (lf 1135006071473012788)) (node (node (lf 3288670217) (lf 8707709956493916209164) (lf 3288670217) (lf 3288670217)) (lf 1810637) (lf 115457138711701987074490430) (lf 1144019868133081152))) (node (node (node (lf 1543626759) (lf 16576544782) (lf 1543626759) (lf 1543626759)) (node (lf 434227) (lf 846761397710192666) (lf 434227) (lf 434227)) (lf 123710025162911) (lf 3424565)) (node (node (lf 14429708439) (lf 129749620490291) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026781) (lf 999895880608383024) (lf 35738222026781) (lf 35738222026781)) (lf 15906726115) (lf 3359103)) (node (node (lf 122058542669974) (lf 8781541966586139164680) (lf 122058542669974) (lf 122058542669974)) (lf 9445602264933595545776) (lf 2023655) (lf 1117018061242564708)) (node (node (lf 7181131821) (lf 8781641047976964751372) (lf 7181131821) (lf 7181131821)) (lf 7449731087) (lf 8658067577) (lf 8265006121918684200988))) (node (node (node (lf 900812294115631238) (lf 999897533902471194) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 9002857885867424759972) (lf 8781641055673546145818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 70925010313297) (lf 3227975)) (node (node (lf 10404368998033204142098) (lf 8117197971152999383048) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187741) (lf 1062952873400860732) (lf 106115557187741) (lf 106115557187741)) (lf 8523735147) (lf 9664815188)) (node (node (lf 11208532131) (lf 891789696731037708) (lf 11208532131) (lf 11208532131)) (lf 98531217821735768159698950) (lf 70926889558109) (lf 837756401773658142)) (node (node (lf 7315234829) (lf 990882084149297166) (lf 7315234829) (lf 7315234829)) (lf 14967038163) (lf 3162371) (lf 8265006138411358617658))) (node (node (node (lf 1215997190170861574) (lf 891811144321777712) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9076653869361316282518) (lf 9445579732637779984420) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789605) (lf 3424599)) (node (node (lf 51129237069837) (lf 693629114774667272) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592315) (lf 1153030364848586822) (lf 4362592315) (lf 4362592315)) (lf 1056877) (lf 1008893187278503966)) (node (node (lf 3154452519) (lf 8191093036038052151308) (lf 3154452519) (lf 3154452519)) (lf 876623) (lf 141304224653501) (lf 810742500590780460)) (node (node (lf 130304812884133) (lf 108857020432398) (lf 130304812884133) (lf 130304812884133)) (lf 6376104027) (lf 3211535) (lf 990890333439754248)))) (node (node (node (node (lf 1204363) (lf 1062947927746248716) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 8117306067439661121562) (lf 130854635823270) (lf 130854635823270)) (lf 1135030266232520908) (lf 3326245)) (node (node (lf 98966516727954) (lf 1112518862949941308) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228341787) (lf 8117414165925346115632) (lf 4228341787) (lf 4228341787)) (lf 6778593321) (lf 3482023)) (node (node (lf 6375596059) (lf 9445525674049088651272) (lf 6375596059) (lf 6375596059)) (node (lf 8657575997) (lf 8707863122861712195676) (lf 8657575997) (lf 8657575997)) (lf 7852433461) (lf 1026926277485690944)) (node (node (lf 101716705222821) (lf 8117459182130410602508) (lf 101716705222821) (lf 101716705222821)) (lf 14832738445) (lf 140204578824415) (lf 1135030261064368224))) (node (node (node (lf 11208302727) (lf 129754385448974) (lf 11208302727) (lf 11208302727)) (node (lf 1482931) (lf 9445579727140221845530) (lf 1482931) (lf 1482931)) (lf 8265145767599913156766) (lf 3424567)) (node (node (lf 3825410057) (lf 130853897093200) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860085) (lf 8707854091473201627184) (lf 68723570860085) (lf 68723570860085)) (lf 1941613) (lf 3506559)) (node (node (lf 4362330137) (lf 1062924286098538504) (lf 4362330137) (lf 4362330137)) (lf 1153027620096901296) (lf 8523849851) (lf 711654512695427100)) (node (node (lf 1342130966965354530) (lf 9445795892225754628108) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6510223433) (lf 8658034785) (lf 8264916051025648255006))) (node (node (node (lf 1269899) (lf 1112485875990003748) (lf 1269899) (lf 1269899)) (node (lf 1515687) (lf 7305703376888051138596) (lf 1515687) (lf 1515687)) (lf 15101321437) (lf 3293515)) (node (node (lf 102815008792731) (lf 9445363544462503018504) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138589) (lf 8707854098070271393852) (lf 106115557138589) (lf 106115557138589)) (lf 1076488969238724782) (lf 138548129915004)) (node (node (lf 88255274378863047984037892) (lf 1062926485121253388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1035945575462789254) (lf 68727329366109) (lf 963857191340261406)) (node (node (lf 59926672416781) (lf 891809487940616206) (lf 59926672416781) (lf 59926672416781)) (lf 122609976631495) (lf 3178761) (lf 98415417606152))) (node (node (node (lf 97316510998665) (lf 990890336124108848) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543129) (lf 8707755005684329529380) (lf 4362543129) (lf 4362543129)) (lf 1099008066820260004) (lf 3195229)) (node (node (lf 6241624093) (lf 8781343808202534502408) (lf 6241624093) (lf 6241624093)) (node (lf 8523341883) (lf 9445723866517553774662) (lf 8523341883) (lf 8523341883)) (lf 8657936433) (lf 864783496760524840)) (node (node (lf 11342766215) (lf 6936768482219049484300) (lf 11342766215) (lf 11342766215)) (lf 1486246157188972610) (lf 139104127525053) (lf 1135001673762045996)) (node (node (lf 1062946280693858444) (lf 1071965570347876366) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6376087579) (lf 3326223) (lf 76969236611084))))) (node (node (node (node (node (lf 155653) (lf 1112473779751305228) (lf 155653) (lf 155653)) (node (lf 7449485359) (lf 140746078945294) (lf 7449485359) (lf 7449485359)) (lf 14967070931) (lf 3195163)) (node (node (lf 96766755176584) (lf 1071955129416925232) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622761) (lf 1062939679261327396) (lf 12416622761) (lf 12416622761)) (lf 131407143297191) (lf 3277151)) (node (node (lf 103914386186381) (lf 8117306057544056471560) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 9445795924111591833670) (lf 12953575583) (lf 12953575583)) (lf 8657707057) (lf 1144008872681259052)) (node (node (lf 2751782949) (lf 8707655913298387664908) (lf 2751782949) (lf 2751782949)) (lf 1794255) (lf 9335178535360133824700) (lf 1008905282241953844))) (node (node (node (lf 2483101701) (lf 98417296834574) (lf 2483101701) (lf 2483101701)) (node (lf 106114751766673) (lf 7305703371390492999706) (lf 106114751766673) (lf 106114751766673)) (lf 1135030266232406172) (lf 3326251)) (node (node (lf 2080579607) (lf 1112518863621029958) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 891809488611885104) (lf 855787295844221082) (lf 855787295844221082)) (lf 1925227) (lf 3449251)) (node (node (lf 52231030431771) (lf 8707709954294892953608) (lf 52231030431771) (lf 52231030431771)) (node (lf 141300197744829) (lf 8781713150650979549278) (lf 141300197744829) (lf 141300197744829)) (lf 16980549813) (lf 1117002668079775816)) (node (node (lf 792726454291169416) (lf 990868890010124300) (lf 792726454291169416) (lf 792726454291169416)) (lf 7449747535) (lf 9408965512754617893054) (lf 6862945485923151052828))) (node (node (node (lf 1122313) (lf 806241100657721370) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 990876586591518746) (lf 33538930286629) (lf 33538930286629)) (lf 1843297) (lf 3350935)) (node (node (lf 1253513) (lf 999920075568562268) (lf 1253513) (lf 1253513)) (node (lf 68723839311925) (lf 9445804919216218685488) (lf 68723839311925) (lf 68723839311925)) (lf 139104127590573) (lf 86871082819614)) (node (node (lf 6510092313) (lf 8707863076682223829000) (lf 6510092313) (lf 6510092313)) (lf 15302492360) (lf 16980599019) (lf 1008892088102420508)) (node (node (lf 3288702989) (lf 84667764260878) (lf 3288702989) (lf 3288702989)) (lf 119861130453138) (lf 141304358772929) (lf 8264979109117012951084))) (node (node (node (lf 1206988891270258692) (lf 135800692539428) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466519) (lf 8781442902787499622436) (lf 1466519) (lf 1466519)) (lf 106993846205060452603936802) (lf 3293521)) (node (node (lf 8043618171440365453450) (lf 990866690986328072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996946589) (lf 8781713131959281877052) (lf 103915996946589) (lf 103915996946589)) (lf 8657952877) (lf 1116978478823964700)) (node (node (lf 99517413531813) (lf 8707556834106585333772) (lf 99517413531813) (lf 99517413531813)) (lf 4899528713) (lf 141304224768221) (lf 837761899331797032)) (node (node (lf 103915728511141) (lf 1153018270220419086) (lf 103915728511141) (lf 103915728511141)) (lf 16711868569) (lf 3178765) (lf 806241099449761800)))) (node (node (node (node (lf 548871) (lf 846775145632071692) (lf 548871) (lf 548871)) (node (lf 7449468943) (lf 1062971565098647566) (lf 7449468943) (lf 7449468943)) (lf 16846119067) (lf 3178785)) (node (node (lf 10109185075051814371347) (lf 891816092325429308) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12953526425) (lf 8707854084876131860516) (lf 12953526425) (lf 12953526425)) (lf 843877) (lf 3309923)) (node (node (lf 14832345229) (lf 6936768480020026228744) (lf 14832345229) (lf 14832345229)) (node (lf 17114325179) (lf 1153042459476590672) (lf 17114325179) (lf 17114325179)) (lf 2056419) (lf 1008905281906409524)) (node (node (lf 31338833158153) (lf 846753701128798220) (lf 31338833158153) (lf 31338833158153)) (lf 1794187) (lf 115457138711704186634747998) (lf 1135009370343440442))) (node (node (node (lf 1543577607) (lf 5369126926) (lf 1543577607) (lf 1543577607)) (node (lf 797232803100295312) (lf 8707655920994969059354) (lf 797232803100295312) (lf 797232803100295312)) (lf 105784551419033653416149022) (lf 3309873)) (node (node (lf 10671546515) (lf 122057803939920) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 8781541988576371720240) (lf 1548349) (lf 1548349)) (lf 876643) (lf 3416479)) (node (node (lf 122056462254230) (lf 8117459179931387346952) (lf 122056462254230) (lf 122056462254230)) (lf 141300197728433) (lf 974935) (lf 1135024763170685014)) (node (node (lf 3154485283) (lf 1152998479011381260) (lf 3154485283) (lf 3154485283)) (lf 5302181903) (lf 8658083937) (lf 7084387479601361141788))) (node (node (node (lf 92919001391241) (lf 135800021450778) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622757) (lf 1153006175592775706) (lf 12416622757) (lf 12416622757)) (lf 70925010329681) (lf 3547567)) (node (node (lf 32437673631771) (lf 6936606350433440595976) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899516968988) (lf 9445624781828193304636) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1135037413930401964) (lf 98965711314996)) (node (node (lf 1335331) (lf 693631310173945868) (lf 1335331) (lf 1335331)) (lf 98531217821735768226848834) (lf 16846250171) (lf 774706006990356510)) (node (node (lf 7315234853) (lf 1071941381091704846) (lf 7315234853) (lf 7315234853)) (lf 12618104422856248672278) (lf 9482770506747171569856) (lf 8264979113515059462196))) (node (node (node (lf 918828891648401546) (lf 1062947929356861476) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1368215) (lf 8117414159328276348964) (lf 1368215) (lf 1368215)) (lf 1876069) (lf 3490133)) (node (node (lf 4093878299) (lf 6493947543058389352456) (lf 4093878299) (lf 4093878299)) (node (lf 7084401006900703232156) (lf 999907975236288582) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 909393) (lf 837756401438113822)) (node (node (lf 1026919682362613922) (lf 7305649320498383061004) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13490512009) (lf 141304224719069) (lf 1035920282936459304)) (node (node (lf 130304812916909) (lf 999902477677985806) (lf 130304812916909) (lf 130304812916909)) (lf 136353804779672) (lf 3293453) (lf 1112497968739041288)))) (node (node (node (node (lf 9518817198302440767492) (lf 135799081926668) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 104465417232550) (lf 6936714446720102334490) (lf 104465417232550) (lf 104465417232550)) (lf 12839492374438441861148) (lf 3195173)) (node (node (lf 10403111059) (lf 135802303152188) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 8781713118765142343716) (lf 16711622809) (lf 16711622809)) (lf 991333) (lf 3342701)) (node (node (lf 1302559) (lf 8191147077034557440008) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 1071986461069115472) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8121131093) (lf 1144016569262653498)) (node (node (lf 97318121824421) (lf 8781496932788888633356) (lf 97318121824421) (lf 97318121824421)) (lf 1941709) (lf 141304358887647) (lf 109960827142216))) (node (node (node (lf 2617368583) (lf 120958292295694) (lf 2617368583) (lf 2617368583)) (node (lf 483379) (lf 8117414153830718210074) (lf 483379) (lf 483379)) (lf 140202833862815) (lf 3506485)) (node (node (lf 14429642887) (lf 129754385449040) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 1062946276331094064) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 3383707)) (node (node (lf 2080612377) (lf 9445624753240890982408) (lf 2080612377) (lf 2080612377)) (lf 1153027620231151800) (lf 2023639) (lf 1117019160754192486)) (node (node (lf 1342104577880981538) (lf 8707863078881247084556) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14966972615) (lf 70926889590849) (lf 9298023790048298139676))) (node (node (node (lf 900812294652502150) (lf 1062947928685772826) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93696104730989123072213014) (lf 8707863086577828479002) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510321745) (lf 3162443)) (node (node (lf 10404369013426501156891) (lf 8190984947447971807240) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399665325) (lf 1071960072789819452) (lf 103916399665325) (lf 103916399665325)) (lf 8523735087) (lf 117657408987222)) (node (node (lf 1351717) (lf 76971182768140) (lf 1351717) (lf 1351717)) (lf 1035945575865450695) (lf 70926889492573) (lf 864777999537930270)) (node (node (lf 33538393350181) (lf 999889283538255886) (lf 33538393350181) (lf 33538393350181)) (lf 14967038151) (lf 3318163) (lf 9298167921729048674362))) (node (node (node (lf 1216014782356905990) (lf 1112497971423395888) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362543157) (lf 891802891542118436) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 3490135)) (node (node (lf 51131384569883) (lf 8117261021547782684680) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592287) (lf 8191345269503022563398) (lf 4362592287) (lf 4362592287)) (lf 893009) (lf 1116979578335592478)) (node (node (lf 6912598055) (lf 8707601870102859120652) (lf 6912598055) (lf 6912598055)) (lf 745539) (lf 141304224522429) (lf 837764098355052588)) (node (node (lf 130303739076749) (lf 990900775847247886) (lf 130303739076749) (lf 130303739076749)) (lf 6241869907) (lf 3244303) (lf 999897532694511624)))) (node (node (node (node (lf 1335435) (lf 1112518859728715788) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 8191093043734633545754) (lf 1450033) (lf 1450033)) (lf 1008927827197264028) (lf 3162411)) (node (node (lf 10470228114) (lf 108863664291910) (lf 10470228114) (lf 10470228114)) (node (lf 8254873627) (lf 8191201142220318539824) (lf 8254873627) (lf 8254873627)) (lf 991305) (lf 3359091)) (node (node (lf 2080563215) (lf 7305757404690416893960) (lf 2080563215) (lf 2080563215)) (node (lf 8657575993) (lf 8781650099156684619868) (lf 8657575993) (lf 8657575993)) (lf 16980582645) (lf 1116998270033264704)) (node (node (lf 97318121808009) (lf 8191246158425383026700) (lf 97318121808009) (lf 97318121808009)) (lf 15906480269) (lf 140203773386943) (lf 9298023787849274884120))) (node (node (node (lf 13355786375) (lf 129750358917134) (lf 13355786375) (lf 13355786375)) (node (lf 1532083) (lf 891797393983979546) (lf 1532083) (lf 1532083)) (lf 9371954918371161194654) (lf 3522871)) (node (node (lf 1261038683667218440) (lf 135805658841168) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860077) (lf 9445723854422925869104) (lf 68723570860077) (lf 68723570860077)) (lf 8389501035) (lf 83572548526104)) (node (node (lf 6509813785) (lf 1071931485487497224) (lf 6509813785) (lf 6509813785)) (lf 581699) (lf 8389615675) (lf 774704907478728732)) (node (node (lf 1342130966965370914) (lf 9445804899425009385484) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1513262256791076936) (lf 8658034753) (lf 6862963506918730334248))) (node (node (node (lf 1155085) (lf 846775147242684452) (lf 1155085) (lf 1155085)) (node (lf 1515671) (lf 792723699739787300) (lf 1515671) (lf 1515671)) (lf 141302345490653) (lf 3342667)) (node (node (lf 120407194837147) (lf 792708304429236232) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472885) (lf 9445723861019995635772) (lf 139101174472885) (lf 139101174472885)) (lf 1144045712696787118) (lf 139647641542782)) (node (node (lf 88255274414891845003001860) (lf 1152998479010840588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1035945575865442438) (lf 68726792364093) (lf 1008893187614048286)) (node (node (lf 33538124849165) (lf 96762392346638) (lf 33538124849165) (lf 33538124849165)) (lf 9076798001593970114710) (lf 3211529) (lf 135798812950536))) (node (node (node (lf 9731932296) (lf 999897535378866224) (lf 9731932296) (lf 9731932296)) (node (lf 8120705081) (lf 8781541981979301953572) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3277149)) (node (node (lf 51131384569869) (lf 6493992579054663139336) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228243487) (lf 8707863110767084290118) (lf 4228243487) (lf 4228243487)) (lf 7315529777) (lf 1008898684836642856)) (node (node (lf 15503532199) (lf 7305703363693911605260) (lf 15503532199) (lf 15503532199)) (lf 1695949) (lf 9445872513900345131228) (lf 864786795630952494)) (node (node (lf 1062952877965025420) (lf 120952453726222) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14967087323) (lf 3391763) (lf 98415686041612))))) (node (node (node (node (node (lf 286725) (lf 806234502648332300) (lf 286725) (lf 286725)) (node (lf 61026184060943) (lf 999920069864292366) (lf 61026184060943) (lf 61026184060943)) (lf 16846151899) (lf 3277083)) (node (node (lf 1204243) (lf 1153018270220443696) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1071946878650286116) (lf 12416622745) (lf 12416622745)) (lf 1108016365720846534) (lf 3318163)) (node (node (lf 121506572230797) (lf 8707601867903835865096) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 999920069864292432) (lf 17114341567) (lf 17114341567)) (lf 111830139851395718072385586) (lf 1144009972192886830)) (node (node (lf 2751782921) (lf 8781442889593360089100) (lf 2751782921) (lf 2751782921)) (lf 1925327) (lf 9445872510601273245884) (lf 1135006071808557108))) (node (node (node (lf 2483134469) (lf 98418102239246) (lf 2483134469) (lf 2483134469)) (node (lf 106114751733905) (lf 792718202181648410) (lf 106114751733905) (lf 106114751733905)) (lf 1826911) (lf 3440943)) (node (node (lf 5838675991) (lf 1112519963132674118) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 8117459201921619902512) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 7449976939) (lf 3187075)) (node (node (lf 122606218076311) (lf 8781496930589865377800) (lf 122606218076311) (lf 122606218076311)) (lf 141300197744817) (lf 16443547829) (lf 136348770959444)) (node (node (lf 828755251310133384) (lf 999876089399083020) (lf 828755251310133384) (lf 828755251310133384)) (lf 5436465167) (lf 2105473) (lf 6862963500321660567580))) (node (node (node (lf 9740061028098481635332) (lf 846775146571595802) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136882) (lf 999883785980477466) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 53332690051153) (lf 3375425)) (node (node (lf 1515673) (lf 1062971569863491678) (lf 1515673) (lf 1515673)) (node (lf 68723839311917) (lf 891816085681651772) (lf 68723839311917) (lf 68723839311917)) (lf 1135037413930598604) (lf 92368641548328)) (node (node (lf 1297089471254331416) (lf 8781713103371979554824) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 1867976) (lf 16980599003) (lf 1134992877669023772)) (node (node (lf 7315267629) (lf 990876586591076366) (lf 7315267629) (lf 7315267629)) (lf 1531287651155091538) (lf 141304224751841) (lf 9297996777246626889772))) (node (node (node (lf 95118293082253) (lf 990890335318802468) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564839) (lf 9445525689442251440164) (lf 1564839) (lf 1564839)) (lf 15504023779) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 1062924286097997832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971885) (lf 9445795918614033694780) (lf 139100905971885) (lf 139100905971885)) (lf 7449976913) (lf 1134992877333479452)) (node (node (lf 125906229469349) (lf 9445426597056309575692) (lf 125906229469349) (lf 125906229469349)) (lf 5436416009) (lf 141304224768189) (lf 864783497096069160)) (node (node (lf 97318390243469) (lf 891816085010481166) (lf 97318390243469) (lf 97318390243469)) (lf 16711950537) (lf 3195149) (lf 1112485874110955528)))) (node (node (node (node (lf 286739) (lf 76971183071244) (lf 286739) (lf 286739)) (node (lf 91277957943850287122137102) (lf 1071986461069115406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1810525) (lf 3211553)) (node (node (lf 1237139) (lf 103359462211635) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 8781641061171104284708) (lf 16711688377) (lf 16711688377)) (lf 843849) (lf 3178861)) (node (node (lf 14832607389) (lf 7305703361494888349704) (lf 14832607389) (lf 14832607389)) (node (lf 12819226783) (lf 1062971565098647632) (lf 12819226783) (lf 12819226783)) (lf 2056371) (lf 1026919680415924276)) (node (node (lf 3825541157) (lf 8117414146134136815628) (lf 3825541157) (lf 3825541157)) (lf 1925259) (lf 115457138711704186634747966) (lf 1008911879311720512))) (node (node (node (lf 2617319431) (lf 12013142030) (lf 2617319431) (lf 2617319431)) (node (lf 864788446912544912) (lf 9445525683944693301274) (lf 864788446912544912) (lf 864788446912544912)) (lf 105785658228184424664121374) (lf 3375413)) (node (node (lf 14429642899) (lf 122053777408080) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 9445624775231123537968) (lf 35738222026805) (lf 35738222026805)) (lf 1007723) (lf 3441021)) (node (node (lf 999903581552459926) (lf 8191246156226359771144) (lf 999903581552459926) (lf 999903581552459926)) (lf 141300197695665) (lf 2040055) (lf 1117015862219309152)) (node (node (lf 3959808045) (lf 8191345237617185357836) (lf 3959808045) (lf 3959808045)) (lf 7449862223) (lf 8658083905) (lf 8264979100320919928860))) (node (node (node (lf 110511187435657) (lf 990890334647713818) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058213) (lf 8191345245313766752282) (lf 12685058213) (lf 12685058213)) (lf 6510338129) (lf 3162439)) (node (node (lf 50029859676187) (lf 7305541231908302716936) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557187765) (lf 990895278289190972) (lf 106115557187765) (lf 106115557187765)) (lf 1135037413527748780) (lf 102264246198330)) (node (node (lf 303139) (lf 738667307118739468) (lf 303139) (lf 303139)) (lf 98530627489893313900199942) (lf 9372081034554964132026) (lf 783713206245113886)) (node (node (lf 4094009357) (lf 891802890870751246) (lf 4094009357) (lf 4094009357)) (lf 12618104419007622332438) (lf 1157564759124213952) (lf 8265006135112823734324))) (node (node (node (lf 918828892453707914) (lf 1112519960850972708) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2023591) (lf 8191201135623248773156) (lf 2023591) (lf 2023591)) (lf 7315693605) (lf 3359063)) (node (node (lf 6241361947) (lf 6936669400828223897608) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697964) (lf 1062958370958999622) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 909361) (lf 864777999202385950)) (node (node (lf 1026919682631049378) (lf 738667310071709708) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1646729) (lf 141304224719037) (lf 1134999474738790440)) (node (node (lf 130304007577741) (lf 1062952873400696846) (lf 130304007577741) (lf 130304007577741)) (lf 136354475868312) (lf 3326221) (lf 98415418146824)))) (node (node (node (node (lf 1138823) (lf 990890333708189708) (lf 1138823) (lf 1138823)) (node (lf 130853696299174) (lf 7305649328194964455450) (lf 130853696299174) (lf 130853696299174)) (lf 12839492372788973043740) (lf 3227941)) (node (node (lf 14161240211) (lf 999902483382517820) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9445795905419894161444) (lf 1531963) (lf 1531963)) (lf 827465) (lf 3285391)) (node (node (lf 2080595991) (lf 8707655911099364409352) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1153051255569743952) (lf 1581121) (lf 1581121)) (lf 8389566549) (lf 900825487919087680)) (node (node (lf 92919941079177) (lf 9445579719443640451084) (lf 92919941079177) (lf 92919941079177)) (lf 1679501) (lf 141304358887615) (lf 1008916277358231624))) (node (node (node (lf 4764852231) (lf 135804450734094) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 8191201130125690634266) (lf 417827) (lf 417827)) (lf 140202699579551) (lf 3359031)) (node (node (lf 1253401) (lf 129750358917200) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 1071953475720052784) (lf 33539064504365) (lf 33539064504365)) (lf 16040943843) (lf 3408255)) (node (node (lf 4362330141) (lf 990866690986868744) (lf 4362330141) (lf 4362330141)) (lf 1153027620231151792) (lf 17249018041) (lf 1135043454868357240)) (node (node (lf 1342130966160048162) (lf 8781650055176219508748) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16040714439) (lf 8658067553) (lf 6420241643651337650206))) (node (node (node (lf 900812294652559497) (lf 1112518860668239898) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1515699) (lf 8781713113267584204826) (lf 1515699) (lf 1515699)) (lf 8657838173) (lf 3195211)) (node (node (lf 10404369013426366930962) (lf 8707493781512778776584) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021045) (lf 1153024867290447932) (lf 139100906021045) (lf 139100906021045)) (lf 110621361574202983892762670) (lf 123154967126112)) (node (node (lf 88253503491431971867082756) (lf 990868890009583628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 963883583378350214) (lf 70926889492541) (lf 900806796556959774)) (node (node (lf 26941055082509) (lf 1062939679260966926) (lf 26941055082509) (lf 26941055082509)) (lf 14967038103) (lf 3416479) (lf 9298167925027583557696))) (node (node (node (lf 1216014783430647814) (lf 98418102501424) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639465) (lf 8117459195324550135844) (lf 3825639465) (lf 3825639465)) (lf 15906676901) (lf 3539287)) (node (node (lf 4093878285) (lf 8191047997842755108872) (lf 4093878285) (lf 4093878285)) (node (lf 8523358271) (lf 8707854103567829532742) (lf 8523358271) (lf 8523358271)) (lf 892977) (lf 1134993976845107230)) (node (node (lf 11342766243) (lf 8781388846397831544844) (lf 11342766243) (lf 11342766243)) (lf 876611) (lf 139104664527069) (lf 864785696119324716)) (node (node (lf 130304812884109) (lf 999907975236206606) (lf 130304812884109) (lf 130304812884109)) (lf 8255152219) (lf 3260687) (lf 1062947927477813256)))) (node (node (node (node (lf 1335443) (lf 1112519959240359948) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681343016) (lf 8707601877799440515098) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1135030266232520860) (lf 3195179)) (node (node (lf 12080840850) (lf 135802974240838) (lf 12080840850) (lf 12080840850)) (node (lf 94905178124558541550665754) (lf 8707709976285125509168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 991273) (lf 3391859)) (node (node (lf 4228112399) (lf 846751502105542664) (lf 4228112399) (lf 4228112399)) (node (lf 8657575985) (lf 9445732885811436437596) (lf 8657575985) (lf 8657575985)) (lf 16712114405) (lf 1135012668542779456)) (node (node (lf 101716168319113) (lf 8707754992490189996044) (lf 101716168319113) (lf 101716168319113)) (lf 1695823) (lf 9445881521099734106334) (lf 6420178592157042720796))) (node (node (node (lf 13355901063) (lf 130853897093134) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 8117459189826991996954) (lf 1466531) (lf 1466531)) (lf 9371954918371161129118) (lf 3391803)) (node (node (lf 10268893321) (lf 140749501890640) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 8707863098672456384560) (lf 68723570860061) (lf 68723570860061)) (lf 8389500973) (lf 85771571781660)) (node (node (lf 6510092319) (lf 1152996279988125704) (lf 6510092319) (lf 6510092319)) (lf 811075) (lf 8523833403) (lf 837755302262030364)) (node (node (lf 1417261) (lf 738675003700232206) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 8657838145) (lf 9298023796645367906344))) (node (node (node (lf 147336437276676) (lf 891811143516471332) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023609) (lf 8117360116132747804708) (lf 2023609) (lf 2023609)) (lf 17248821471) (lf 3178833)) (node (node (lf 6862900449933387776138) (lf 846751500762988552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 8707863105269526151228) (lf 106115557073053) (lf 106115557073053)) (lf 1144045712428351662) (lf 864774700667502616)) (node (node (lf 88255274414894044026257412) (lf 6493947545257412608012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1646665) (lf 114852675792889672658419772) (lf 1144001176435408926)) (node (node (lf 59927477723173) (lf 999895880608120846) (lf 59927477723173) (lf 59927477723173)) (lf 15101255881) (lf 3227913) (lf 806229004821676040))) (node (node (node (lf 96766755176584) (lf 1062947930162167856) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825541145) (lf 9445624768634053771300) (lf 3825541145) (lf 3825541145)) (lf 6913024071) (lf 3342685)) (node (node (lf 10537361549) (lf 6936714436824497684488) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 8781650087062056714310) (lf 8523341871) (lf 8523341871)) (lf 1056849) (lf 1116985075893731368)) (node (node (lf 15503515811) (lf 792710505600253964) (lf 15503515811) (lf 15503515811)) (lf 1794253) (lf 9445872513900345131196) (lf 1135002773273673774)) (node (node (lf 1062952877763625100) (lf 122052099571726) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14832853203) (lf 3375385) (lf 76973800013836))))) (node (node (node (node (node (lf 155655) (lf 1112479277309526028) (lf 155655) (lf 155655)) (node (lf 3154436111) (lf 1062970465587003406) (lf 3154436111) (lf 3154436111)) (lf 14967070875) (lf 3293467)) (node (node (lf 1812127763) (lf 1153019922709741616) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 1153011673150914596) (lf 16711622837) (lf 16711622837)) (lf 1108016365720846502) (lf 3342687)) (node (node (lf 121508719730843) (lf 8781388844198808289288) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 1062970465587003472) (lf 12819325103) (lf 12819325103)) (lf 2056437) (lf 864790093830291508)) (node (node (lf 26940786647049) (lf 9445525676248111906828) (lf 26940786647049) (lf 26940786647049)) (lf 1695883) (lf 2089087) (lf 864793392700719162))) (node (node (node (lf 1105927) (lf 103358119960590) (lf 1105927) (lf 1105927)) (node (lf 7084346957107568115856) (lf 8117360110635189665818) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53332690001951) (lf 3457327)) (node (node (lf 10268893331) (lf 120958292295760) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450842) (lf 8191246178216592326704) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 893035) (lf 3219847)) (node (node (lf 122608365592731) (lf 9445579717244617195528) (lf 122608365592731) (lf 122608365592731)) (lf 106115557171377) (lf 1040503) (lf 1008923973604081750)) (node (node (lf 828759099802173576) (lf 1062926485121794060) (lf 828759099802173576) (lf 828759099802173576)) (lf 6375989319) (lf 70927023841345) (lf 7084333436405832597532))) (node (node (node (lf 9740205143286557491204) (lf 891811142845382682) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11363716797751741530148) (lf 1062934181703188506) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 70925010329693) (lf 3408193)) (node (node (lf 12416393353) (lf 630578715562180616) (lf 12416393353) (lf 12416393353)) (node (lf 95509714830349899919687708) (lf 8117459208518689669180) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1135037413930598572) (lf 94567664803884)) (node (node (lf 1297089473536049180) (lf 9445795890026731372552) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 1867980) (lf 16980598971) (lf 1144000076923781148)) (node (node (lf 4094009381) (lf 999883785980035086) (lf 4094009381) (lf 4094009381)) (lf 186924762046546) (lf 141304224555201) (lf 8265006130714777223212))) (node (node (node (lf 774704907479523466) (lf 1112510065246175268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564823) (lf 7305757420083579682852) (lf 1564823) (lf 1564823)) (lf 15504007331) (lf 3375445)) (node (node (lf 1286173) (lf 1071931485486956552) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 9445804925813288452156) (lf 139100905971869) (lf 139100905971869)) (lf 7449976881) (lf 774706006654812190)) (node (node (lf 125906229502117) (lf 6493992581253686394892) (lf 125906229502117) (lf 125906229502117)) (lf 1646791) (lf 139105067180253) (lf 900812294115098664)) (node (node (lf 130304007577765) (lf 103359462211598) (lf 130304007577765) (lf 130304007577765)) (lf 15101141145) (lf 3244301) (lf 846775145363636232)))) (node (node (node (node (lf 548883) (lf 98415686582284) (lf 548883) (lf 548883)) (node (lf 131403519221927) (lf 1153051255569743886) (lf 131403519221927) (lf 131403519221927)) (lf 53332555767837) (lf 3277089)) (node (node (lf 1269907) (lf 103366106153020) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 9445723847825856102436) (lf 12416524441) (lf 12416524441)) (lf 843817) (lf 3195245)) (node (node (lf 121508719730829) (lf 792708306576998408) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 1071978764487606352) (lf 17114325167) (lf 17114325167)) (lf 9224480056518695862450) (lf 1035926879670681652)) (node (node (lf 2751766537) (lf 8191201122429109239820) (lf 2751766537) (lf 2751766537)) (lf 1053962173398220938) (lf 115457138711704186634616894) (lf 1135012668878323776))) (node (node (node (lf 4764803079) (lf 7986610190) (lf 4764803079) (lf 4764803079)) (node (lf 864788446778294416) (lf 7305757414586021543962) (lf 864788446778294416) (lf 864788446778294416)) (lf 140202833862871) (lf 3391797)) (node (node (lf 10671546503) (lf 135804584968272) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026797) (lf 990888681219424304) (lf 35738222026797) (lf 35738222026797)) (lf 16040960235) (lf 3539325)) (node (node (lf 122058542669978) (lf 8707754990291166740488) (lf 122058542669978) (lf 122058542669978)) (lf 869299194305118384) (lf 2089207) (lf 1144037459983581280)) (node (node (lf 7181033517) (lf 8707854071681992327180) (lf 7181033517) (lf 7181033517)) (lf 6375989263) (lf 70927023611969) (lf 9297996768450533867548))) (node (node (node (lf 900803498022609030) (lf 1112510064575086618) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443154597) (lf 8707854079378573721626) (lf 16443154597) (lf 16443154597)) (lf 8657838175) (lf 3211591)) (node (node (lf 10404224882845128286226) (lf 630578719991365640) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187757) (lf 999902477678149692) (lf 106115557187757) (lf 106115557187757)) (lf 1957999) (lf 105562781081664)) (node (node (lf 811043) (lf 846753699786244108) (lf 811043) (lf 811043)) (lf 98531217785703672605851654) (lf 2072701) (lf 810734804009386014)) (node (node (lf 7315365933) (lf 90165322481678) (lf 7315365933) (lf 7315365933)) (lf 12618104422856248573974) (lf 1157564758855778496) (lf 9298167918430513791028))) (node (node (node (lf 25840603750407) (lf 846775148047990832) (lf 25840603750407) (lf 25840603750407)) (node (lf 2023575) (lf 8707709969688055742500) (lf 2023575) (lf 2023575)) (lf 15906676963) (lf 3408215)) (node (node (lf 33537051025421) (lf 7305604282303086018568) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 1071965570347958342) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8657952817) (lf 900806796221415454)) (node (node (lf 1026919682631073957) (lf 8117306059743079727116) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 745551) (lf 141304224653533) (lf 783720902826508332)) (node (node (lf 103915460010125) (lf 1153024867290284046) (lf 103915460010125) (lf 103915460010125)) (lf 1794139) (lf 3162383) (lf 135798813491208)))) (node (node (node (node (lf 1204359) (lf 999897532962947084) (lf 1204359) (lf 1204359)) (node (lf 130854635831471) (lf 738675006653104154) (lf 130854635831471) (lf 130854635831471)) (lf 139103322218653) (lf 3309861)) (node (node (lf 12147990681) (lf 1062952878165819452) (lf 12147990681) (lf 12147990681)) (node (lf 4094124059) (lf 7305757426680649449520) (lf 4094124059) (lf 4094124059)) (lf 827433) (lf 3309935)) (node (node (lf 2080595983) (lf 8781442887394336833544) (lf 2080595983) (lf 2080595983)) (node (lf 4362575921) (lf 1153052355081388112) (lf 4362575921) (lf 4362575921)) (lf 8389566517) (lf 1008911878976176192)) (node (node (lf 97318121824393) (lf 891789697402585100) (lf 97318121824393) (lf 97318121824393)) (lf 15906611405) (lf 141304358756543) (lf 1117015862554853472))) (node (node (node (lf 10134560903) (lf 122057803939854) (lf 10134560903) (lf 10134560903)) (node (lf 417811) (lf 8707709964190497603610) (lf 417811) (lf 417811)) (lf 9371954918371161194702) (lf 3408183)) (node (node (lf 1677910025) (lf 135805524607056) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504349) (lf 1153018270220681264) (lf 33539064504349) (lf 33539064504349)) (lf 16846282987) (lf 3441023)) (node (node (lf 6509813789) (lf 999873890375827464) (lf 6509813789) (lf 6509813789)) (lf 1153027620231119024) (lf 1153058410315284664) (lf 1144050654123114616)) (node (node (lf 1342130966965370924) (lf 8781713105571002810380) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 16040845519) (lf 70926889394241) (lf 6862963501421172195358))) (node (node (node (lf 1155211) (lf 1071955127940530202) (lf 1155211) (lf 1155211)) (node (lf 1564857) (lf 6936768495413189017636) (lf 1564857) (lf 1564857)) (lf 8657838161) (lf 3260747)) (node (node (lf 10404369013426501148690) (lf 8781280757807751200776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021021) (lf 8191345264005464424508) (lf 139100906021021) (lf 139100906021021)) (lf 1144045712696983758) (lf 136349106659448)) (node (node (lf 88255274414894044227608610) (lf 999876089398542348) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1035941177416278150) (lf 70926889361469) (lf 86871082958878)) (node (node (lf 59927477755949) (lf 846773490995822606) (lf 59927477755949) (lf 59927477755949)) (lf 14430036119) (lf 3383707) (lf 806221308240166920))) (node (node (node (lf 1216014783430770703) (lf 135801497845808) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 8191246171619522560036) (lf 3825639449) (lf 3825639449)) (lf 16443547813) (lf 3178845)) (node (node (lf 6241361933) (lf 8707556831907562078216) (lf 6241361933) (lf 6241361933)) (node (lf 4228341807) (lf 8781641079862801956934) (lf 4228341807) (lf 4228341807)) (lf 8657936465) (lf 1144001176099864606)) (node (node (lf 11745435815) (lf 9445471633052583362572) (lf 11745435815) (lf 11745435815)) (lf 876635) (lf 139104664395965) (lf 1008900884195442732)) (node (node (lf 1062952877965025444) (lf 1062958370958917646) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 6241869851) (lf 3293455) (lf 1112518859460280328)))) (node (node (node (node (lf 89070240874630) (lf 84665818103822) (lf 89070240874630) (lf 89070240874630)) (node (lf 106114751783081) (lf 8781388854094412939290) (lf 106114751783081) (lf 106114751783081)) (lf 9298167940976811278492) (lf 3260715)) (node (node (lf 12080873618) (lf 990900781685899334) (lf 12080873618) (lf 12080873618)) (node (lf 138001394393243) (lf 8781496952580097933360) (lf 138001394393243) (lf 138001394393243)) (lf 598057) (lf 3473779)) (node (node (lf 6375596047) (lf 8117414143935113560072) (lf 6375596047) (lf 6375596047)) (node (lf 96718788228421268288241712) (lf 8781713149551467921500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16712114357) (lf 1144019867797536832)) (node (node (lf 101716705222793) (lf 8781541968785162420236) (lf 101716705222793) (lf 101716705222793)) (lf 5436465223) (lf 9445881521099734106302) (lf 6862900449926877265948))) (node (node (node (lf 13356032135) (lf 806234503587856410) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 8707755000186771390490) (lf 1466515) (lf 1466515)) (lf 9371954918370892693662) (lf 3178813)) (node (node (lf 1253527) (lf 140746079264848) (lf 1253527) (lf 1253527)) (node (lf 35738221977645) (lf 9445732861622180626480) (lf 35738221977645) (lf 35738221977645)) (lf 13429788191944845590572) (lf 85771571191836)) (node (node (lf 6509797401) (lf 8707854069482969071624) (lf 6509797401) (lf 6509797401)) (lf 15302492360) (lf 8255266875) (lf 864776900026302492)) (node (node (lf 3288703013) (lf 792718200033984526) (lf 3288703013) (lf 3288703013)) (lf 6107619411) (lf 141304359002337) (lf 7084333445201925619756))) (node (node (node (lf 147337511018500) (lf 1112497970618089508) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564851) (lf 8191147092427720228900) (lf 1564851) (lf 1564851)) (lf 17248821469) (lf 3211601)) (node (node (lf 8043492070650799079562) (lf 891787497707782152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472877) (lf 8781650081564498575420) (lf 139101174472877) (lf 139101174472877)) (lf 9372022478413690945710) (lf 1116976279800709144)) (node (node (lf 88255274414894044227608580) (lf 693631313797922828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 5436416071) (lf 114852675792889672658288700) (lf 774711504548495400)) (node (node (lf 59926403915789) (lf 1062946276330831886) (lf 59926403915789) (lf 59926403915789)) (lf 15101255833) (lf 3260681) (lf 1112473779482869768))) (node (node (node (lf 11812348044) (lf 1062946277069520944) (lf 11812348044) (lf 11812348044)) (node (lf 8120639513) (lf 990882084149657636) (lf 8120639513) (lf 8120639513)) (lf 7449927751) (lf 3162463)) (node (node (lf 12684861595) (lf 7305649318299359805448) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 9445732873716808532038) (lf 8523341855) (lf 8523341855)) (lf 1056817) (lf 1134999474403246120)) (node (node (lf 15503581351) (lf 8117360102938608271372) (lf 15503581351) (lf 15503581351)) (lf 1925325) (lf 9445872513900345000124) (lf 837768496401563700)) (node (node (lf 1433647) (lf 129749620490254) (lf 1433647) (lf 1433647)) (lf 16846135515) (lf 3408153) (lf 135799081385996))))))
set_option maxRecDepth 524288 in
private def p20688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8940958435062204a405386d502861aea112c6c1027a1b5210fc6c102721aea0f8c0150327030c02741778d4618c209ac6bd026a1b020b1c14102f60a240bb849d0032058c182833305b6027a0b1c14102f60a240bb849d071a0e1c1c08059003200542d882250472148c16d81f116b2094404d816307ce0f7c2648355066a0ccc2be821f032609a428584890e0616a416f4225893a0a8a0f8c521051208e416d816504a105ee0bd8177028216c438d85a90e3e07c429084930e3107c62a0852f03e2095c14782e70b4107c62d8871b03e2126c38a41f187ce0b9c00c838b07ba0f0c1f385410a5e0e341c085a10526097c132850f08ca07c420b85b482f705dc0a085bb044a14bc2a0859d02f60f9c36f82e70b420c441f242e788b20b9a0f8c5410afe07c42bd417b8a5e167416f817b066107c626481f116c60682198c2df0e4614bc1c3801508661bcc198835507be04e436f43318c5a125439842df8e46123439942938a8214bc1c683870a6d08962d685bb028216c439b4177828205dc2d884a082ef050414482250a420f841988177081e16aa0bbc2db05c20e341c380190a5e150418285a1042e05dc26c817b0c5a0f4c1f4809882ef05dc10f8212844b0cc4112814084db140c27c84ef1625089616f82db003605b4144826d03420894149852d0e250a4e14986d684db0e341c3826504da05dc0bd84d9042e103c38985ab8e6e16ac39645b987a610e2198c141066216c6296859d85221c4a29bc5a10b3a0c3e18784d889432d842dd85b90e2d0cc60a084a10e5a16ac19887368943050420785bb0b721c5c144830506650cc65b08289060a0cc411286d6892314b4148853687c314b429b42938b721b520a0c1410b7216c42ff849102821bec2ea829307d20f8425087208bab05042ff85d48d370e041f083408bff12441f383810681091611882448b3b14bc2a0859c826b04d4367449d882e17fa248c49d092117fe02c805716e1124624881410b521c022dec5310c590b9e02c80570032026c04e82e7022116d602c812b0dc21b7409986ec892312440a0852f0b6215042da8459082e10cc5ab85ff0b761b8409986dc8b6b05042d885bb093a1be42de85b48bff16ec37643c5877a0f12219c059086604aa2d8c141093a16c437f449d893a05022eac5bb0e2d124624881408b7b0b8416d8019013112462dc84908b6b00642a0857f0a46027224cc5210afd124624e86fa881f16e4149c5a90e5d096602c823b052505060a0872704b2015c0618b68825f0c0c094412b8256099c09743e98a5e1c12151c019013d0a360a285e50d4e18320a0c25902821b8c15187230e4a1bf402b80970dbe09f41f4840d021a0a341ee84170e521cd41de80a50a2a0f1433485d50bfe02ec0218b68851b1cb414681430e350a36396828106660c0c14643e984b2050437180970dbe016402b811105ce0b6439a871b0b4e16dc39b872d08c210cc1f2c1390de5050612c82a30e461c9437e838b0702016402b801901ce026c06183e707c21cb420d840f07ca2584479844f028203d40c88a4d0e3628cc513832116d50f9607488d101d6063c4c6824d12dd0a8e24f86fc85270c04151428d82761bca12cc29307d21bf412c862f0e1614b41f28537051a16f438343e58a3616d438842598c5e0f241c3801507ca0d5438484910e1e096424c870c84b314b428e862d04b214da317c52d0a3e0a1c29b42938a5a0a4c29b851d0c5d191e35585fe8c5f0e041a345d78bae1a6c282462d88ca1222149c29304821c9a13ac6470d5618ba123c25b04ae0164094418584ea08c40c781850c5a091a31ac5d70c6a094a1f4c52d07d22db429b4727803202721f4c51f00320fa41f1809c87d3146c39583e90b6a1c9a1f4c51f00320fa404e4b6d80320a1c149809c8dfb2db437e466f8cde2cb25b6c01516e61bec1f483e50d8a014c5b64b738a5a16f42da86f90dfe0a34389c51b0a6d1c16182854116d61682381c7050e0606b43894b7185c204425b7c29712392db602b807a96d70e2c1c380590036005421c80a702512da603d86d696cf006416c809c96cb0fa436b4b638a8215ec0f5857e96c31c6c2de872c96bf08ec29785490a1d2d7611c825096b7030c029466d80ae01fa2cfc6b30cd9085e2a0859e842b085413282168b0b100406f45818b0a141c2c04b598476151c15344798a42160c233c50b08f10ce611d82a282fb14c40be8467090d0cd619c825706692d5e2e183050b4101a602b8068865b0cb4192827096ab0f4c1aa4b5380ae07cc1cd806a879f14ac1e74b518732042c0344b4f841a094c31286a30c711a6602b839500d5189e0f2806a83531a6431341a3834609640d440a78152029c21c838b003d2d161b18b448c371a9430d4b4d8bd219ee34a867a8c43008c0c780488ba7174c31046178d0a185a30ec6a70c392d2e1028074969301d4598cb310c392d1e203838e8c2b009430a805e968b00bc0244b438952080c0da466f8a0a19bc34ec6ab0d391936352864c9683184c35385da8c5b094c31686b30c692cfe30d86a50bc52cf601a8074967701d41b881b49673178c59bc6a50bdd2cd635286009667180c598c6a70be12cbe34886850bd518560ac85e70d421852596c3bd079513761db84dc96570e541a14b2982f6121a593c03d06b52c9613982ad063d) (ReplayFast.packedGroup 6 0x14c459444878a62121a035c05700d50f6e29983da828316940a0463b80ae2d4231cc6950d0518c61c8862f88ee0d1a316c3b5071d17261ff85c88c570d9c144461f8722106a2dcc3b30b71183e1bd83830835181634286968c070e441a34601872217fe1b68340806f00dc01c82708bdf074403145e18c8617822f6c65f0b6a01722f2c5430afb14842be45dd8ab6104a2eac02f07bd173e22e85ce8b97094c282869d0c6d17261fe850e8b8f13d4586457f81ea15fa2e2c5d30c0d170e129864b0c7516fe14b87888a37173428d85ce8b771a9c30144fb89f213ec57845b78bb616d635385e48b4f00842d345b1804216ae2d5805c886b016421a43e580420f922d7c455082516ae2f286a70bb6169a2d4c4590835169e0c88b44886710cc3d945a181aa00340dc459d81fa023c04f459181d603e4521458b852e23c22bfc0eb12bd15963518670854b08ec15244938b26124a25ac4b7096a143a2a3c317028d150630f831f01a514e61b683428a6f191c334452d80b20e3a291c59309b5146e28d85828a27151c152451184960272285c61b0d19140e32185ec89df03bc03044bd86de03a413f44a18d2a183a24ec6a70cf1126e14b878a8927117421e448987f6164c22d843c887f01640478584887703d40304435811e101c06f44338f9201943c744318042017a20fc5330a5e110220bc5330a5e10da1f2c05d0bc6179435286a70c02176c068800700910f8e22b8b1c87bf0084024438583a2018218fc6950c090bfe086841c85e70f4c21b42d78aca15b428742d180760da41ab427f8d1a1a4435286850c0217ac13f42cf965e018215ec23f047a007a14ec6850c550a261c8834084f71a143484275872a01b2135c43f070610ea12dc385071210e212cc52f0b41091e1b68344844b053430a421f8bde1a942ec42098cb60de20a1c05f077604d62f686430cc904be0a186e881971a842ee40a7819619b436c8135014e0b840978334826b04d433680a7044a0824097c21f014e1704097829c844b087c065838b07020894372421f8cda032c36c81350cda029c2e3820987ca1b020a1c6e7035a1baa09ac66d086a050c09a813704b2116436a4143886a19b405380cb028604bc36c82e10b820cd20a1c66d014e032c24e86d8826b19b435e40a7814e19b436740a78cda016409a812b0716029c1c38209086e050c34d86ba8287050c36a42138d4e1a3a0b1c5a502c5082602b807f00b204d409580cb0db211740b182da826b029c065813505b6084c10482db01960e2c1c38247086a110402b807f07be087a123c1630de9084e09a82db014e0e2c1c3843d086a1bc437685af0ded04d6053838b070e04d421e829c826b015c12d8057026a01fc10f41358b4a032c02c805700fe0a7420b81350db2116c179811105ae171404b82ab0d9a1b5c36886cb04f6144c592817b84ea0912053c0cb00ae029c03f86d90b7e05ec16d40a780ae01fc053420982c61c72053c0a70d9d04be1c58059070e10f421b83d5025d032e065805900ae01fc36a820905120af435d813b082e091c181832f02520b74168826b0d8e1b3410981ad0d910af614e820901961a6c1c5838716d60c1421b429d80b204ac244428980ae01fc065854f07160e0435e8225883e0962104c0cb00ae01fc36a854f071601641c386cf0b6e029c11281430412172c09586bb07c610da065c057063e096c14e80cb05120af419a805700fe2d9c35e42bd80ae04cc03f86ba851310cc1c5829d086a0e1c0658289066e0c141ef84408513032c16d828902810a76219841681970c7c02b80cb04b5096602c80570926257407b8a26819717242e185a50866016402b807f082e1b6c36b8431086a149c17f85390a22116c2c786b10d6a1acc35586a90c7a0b3c08882590d7a1b3415e823301960a72167c2ab0abe157425e86c705ba0b3c35e86cd01da08cc14e443380b204ac22e831f00ae0f9412dc07f0d9d095e12d825702510f9602c83e4863f015c24d82db0b4e0c7c219807f0db50c7e18f841689370c7c02c841708ba04aa249c0e901da25fa198c6b30d610c7e198831500b2015c08982f30926169403f821f026a044415580970d961b441398519048a09d418f449385b616cc089805700fe2d9410f433188b20cc4244c435082f015c20b443580b210c4514811713b910c602c8119023e26fa198c05900ae10cc095845b00fe0b6c2d386da85eb0fe409080d085b7015c03f820884ff017413bc00301a108264f18889110a016416d86c105ea0cc43648209040e082c21a86bd086604ac36d84250862164436986b10d6e1acc35186450c72122435d80a504a609fc13b86d70c5e1b2a244c0590152025c09486cb06120c0c3668b250d9d10d602c8a2d00ae03a44c3433185b61b0402c833085b7016416d441780fe1b0217ac0590cda0bd436783e586060cdc12d812885eb19b41f289e30d7a01640958425111228b41c58387014e1b6c21b82f5016204a4184830d0d9a1b2414d8297041606b42c58aa10d8e1ac417186b30d961914592440f8bc601721f4cb350bc50f9602c8a2d00ae261c1c5838101ce03c420d8aba86630c34109826b02510b9e19d83ab006a0d3c03982df8ca21a842f942db945a045c4f142a383a20a4e1d5803500c20a3e59c807284a3192432586ae814f016400d8015070e)) (q (ReplayFast.packedGroup 6 0x1f241d58645069a01cc0b8811d02760a6e2e18675079616341f984108067262c2968acd01ee123456283670066017434180250076030c59d4033931614b456680f7091a2b141b3888d1122178c2f48b370c8e128433d829b0076189c56783af023e11241f887c9085610b403b8145028e1044019803105fa09e41de85c30cea0f3214dc5e305362cdc2468ac506ce223c449891d00521f2456783b307a6189c1a98017007e00f41a284650616049c13880c5013a0a1c1f5430b880e1cd4072844106162d7c1388525018a027214dcb35166e262c2968acd01ee12345628367111a2244518811107ee045c06980d1000e021c03987c900e20ec456782f715a60f4c313803b007a01ec3a08739040e0a6c1e781290cea19442cd83030b861ae43a3873f0636149a3c9c3f7022e1b1c068468d818200da246cad1165200d41d5833b131614b456680f7111e224c24680050042009448e8a69018617fc468837d002e026c04e8111049600dc59780e50226049c0398acf094e1a342f8448d965200d41d5898b0a5a2b3407b873300ba28c42f18b370c9a01cc3e48113159e101c3c9808f01ca030c44788930bfe0dec1a2809d167e0f241a6848d069d2cfe292843907d6110422e8491050e0c2c59ec03700a52cee4688a688f27262c2968acd006a03dc02e85e3166e1f241d58073023a046c3228b29123a01ec02e85e70196178c326888d11220d8c3c94b2d818a02fc1384793869a09240238b2d0f252ca64c5852d159a03dc5944b2f852a129c0e881b9167e0182596c58d02e602e42e1867496530d7401a83ab06da24743418b258042178c2f3864d019609242478b44963b2cc403b4a29826202fc04d4a278f9227760a289bf894217d24b0cb370f9119ae080866a91a3013c029819b00fd222605e8270910b00fc13847c9875e047c03947b3811e1cde061809a8e6b0f441e1452d8a5a0a22399c0350756045c074873180e62ce402e452d86ce14b2397c3970aea1082394c4af0d5f016435746ff8842038c289c3090a2514b62968ac513161ca4568835d006a0eac1cb888f1126180c37f846f08e617cc2e4864908420d342b383c90dfb1c3c28746f388ea1bf2296c98b0e522b44562852d0bc61bca388c18f16891bce073805d0da61bca296c03507560e5c59b864500e61c441058117023e2b4c5188acf095e0edc29647298e521cb61b38ac48e5700a402347298e520eac19d84a703a20e4439585f1042618dc1f78603084211ac35d472b806a0eac37fc71100e6044c08b86fe8e53039c01a83ab03a201842f18b3700e6045c0808a308b9708040a68b3a85330a6414d85ca8e4f0e6c0f9806c8c5b12bc316472583aa017a391c3af024201da390c1d50312089238fc28316b91c762da805e8e3709240ff847b09b11c660e486958952053434a47178a06082238ac6370d011c4e1c9838e8dcb0e4c372471187f610045678a310def0ebc37b470f81220f0a386c3ab08fe082c385c24905be1912384c4310b6e0f7a383c0090c2913061c9846f08e6172421084c1071d1c16204850e8e070754380c6fb0b4d1bfe3428a308df31be402e46fd895e079c26446fb8b6e10c237cc5e70196011a37bc12100e51bd623a860285230a440d046f3804a29a2376c56f0989195e2f585e30ba62cdc32b46eb801201d2374c39306d21b9623a83428dc7084426d46e18caa1b7e2f886898b6a01822d1c5e300c5152618585490b45121e23284868ce30ec433843a987521a2236ecb3f03691b6e25784c88d2f0ec434b46d987ee035236bc3f108211b56281805c8da70e4c368c475068d1b3e0f280668d9b0da401d804e8d97164c21b40af815602bc00f46c9966e01ca363c31f0bea01ca35dc54f097d1ad61cc83468d67005c02746b1829a06d2357c3b7168d1aae0ff80748d4f00ec00f46a3838a1a8a352c3d306a51a8e10086a30be201d2351c61d094e080431b801103691a8625386368d3f026c2928167050a2d7234ec1b50c46082234dc39500d11a5e0148b4a892f125424b80488d2b082c0da469187ee034a347c377082511de23884770a1d1a2e59a83f70d160342346c3f10c6d1a2e00785d08d1311fc1244685811e037a341c91d0cff008402e4679805201ca339c3b506a919c6014820b00e919b6014807484a309442af466b811e026a334c4a7040206da32dc54906160a9232cc12105ea067e0038072832f065c0cf82708caf01d400481b48cab08043224653840201d2313c3b316a9163e02b8626879714ac1e5458d8a562cb21e6c52b0799149e293858e86a3149c2c6434f86760d421a5c33b0695092619d834e846308c4124434d86760d32321c2f11649144e11d851289130edc24446238c86188a30cc6430c31182632186088bf3190c2fc46378d4e18da309c6a70c25194634486728c971a24335408b8d56022a231c68508c5190634286408c931a8432845d18d4a1742009c6a50025191e352867e8a0b1a7c28244638d16118a1bcc65706f118de32a83788bf719641bc45d18ca60de2129c63704a5022e2fd808a80271744009464587562cf213ac05704e9085e29782168b0b01642c240e180b2038206ec05901b9038e02c80e281cb016407242a984760aa2153c23b054d168e29785a281bf016406f406d80ae01b2033c05700cd121629884848c7b) (ReplayFast.packedGroup 6 0x2f361ca834096eb04145ba4bcb81de19621f6c0c307d92f2600e809c85170a2c199433f86ce0cfa5e3c61b03652f161d58b9097870e941dd4bc1824219e25dfc10d0141043e1cc810f00d92ef6014859f00912eee1d28074977300a40178828976f08e411f809e976b15cc20e4659966a2cdc1d78658976700a401a88cc815b02b400f4bb1863e17a40314baf805201c25d6c3a500ed2c9e2408b2697570e241c18ba98a6214bc26b4ba7805201225d2c72305eb2ccc17a44bb89761742147c029051d2e8e1ae8ba188d60d125cfc11308712e760cf80d097330df422e8b9897370fc41d08636884700d4124441d883a0df42114b9987a61b225cbc0e903b201825cac0f7028a18343058b8d8b6a2cdc5c6805c972716242164b91806a0d325c7c39b00d12e3600080729653129c0dc4545805e0d32266c39b1651131e263837f0999038620380e08a87150c2a2838e97170d9c17e42d985b20cca5c4c4af09952e1e1fd83b7071d2e1601281df00bd2e0e000805c9703077c236861489bb164c26e4b7d83ca01b22f6c0f70bda25a25bdc45f16f52dde251854f09952cbe597868496eb100420d4a5788b61b22519c10b00d928be2038a1381fa1a1246ec827026b04d44b4482780421b2e07b805c8d930edc365459f8d9217622c6c11309110f2e59c8670816f0d742c68033016e246c485839f11ba00d41e5827503da13cc49143cb821603f448f88ed12d2045c364865c816f2d9401980b7152e13cc56481ed00da042c07e8ac7145e27940adc453022e0e944c983ba822b17e433240b788d60e7c01780b70046063c0a687110bb617640658613166e19840ac815b12d206f4120806d0b3a042c51940b7816e295c23a84f3153902de01780b7000613cc2cf839f0676039c08580fd16ee114c4b4865f0cba2cdc3268249069a14a423e8a130b760fdc1e5811501a102de27980b70b3f09d40f681e514dd02de017839f0676039c08580fd16ee114c4b4865f0cba198459b864d019609241a680470a5211f405b83cb07ee284a1e5c49d0c6e104420984ad0a2a0ef41e386670b3e175c1e587c9104d28ce519898d13d1264e32e8b370cf1263608b807292d3114c1dd46198046063c0a6802f073e122c38845e18c321a4a129c5e10cc9022e04582529197164c13545d5873e2dd22c6c34708d62dcc1ae80330b1a26244658991005e11d44b48023031e1c442ed85d90196184c326866115a20ea40de8993095e132c1cf83bb09fa114c4ca856f131916361a380330baa246c491839f08ea23f401281c900be16d432f83bb09fa110c2268453124e24842c6891e8bab0d1c23585d516f92dfe0e482248bab00841a3839f0e3a13f42ea85e70be6198402e83bb01ce03dc22181370cf227b40e4847516ee29c42b78422942728dc23a8a1296fb2b2423a8a67029a063c0e4861496f715bc20c45d5873e1752245c5db0bb2184c3268159091609225bcc5eb0bc6185c3268249091e122c0ac471d873e008438e8b788bab00bc06586490ba92de601785db0c9e17525bbcad908ea29aa5bac02f164a01722eac249091e17525b9c4f300652dc61fb86368c532cdc314491d875e047c03b45e5880e04c2019c0330bca2b4c48e4b6d80f21b3a0b3c1670141179601983950bc92dae0e280290cd208042e985f700e12da625784da94d30ebc1fc87c90bf208222f2c04300661794073869b14d202025b3c0230e22176c3098ad1829a0562562c3e70c3d29a63798ac500661794073827503ca29a40a681ed15a206f45b1c18f16c52d961ca83468e2b1c542154b63804611b43888b4196820562569c3950bfd2b3e232850e959b10142018890946300d41d580728bcb00cc1ca85e493cf0f5c1aa4893830208aa447c3fb021616a22f2c9e70bca2b3c44785ff1239223e0198347111e28c407e869f811e167434f8274911f1bcc562833b075e047c33c85f3019617c42dd82f507f2000c3888a69068e11d43508ad08bcb17fc4f3888f0066020403480fd0bc9223e0198057111e03f404784070d3609d434280e300f206f40f281ed0226049c14a891d14d22b4415284a7029a152c0dc838f0ba60e742fb8678911f17fc2f2ca310de6247401481170066015c4478893158a0cec1b183ab0cf217c42f980cb0c920ea456983b70bca2b341fb87930c6e000c2518711071e29a420284030171179602b83fb021617925b0c42b07920d525afc20500ed2d5e25381c503692d5625381b496a3038c28980de969700ec1b58626968f0ec45a54b3f8be619241d44b3b84161912597c30901c52ca603c898b83da01aa204c40b0812224623784730a1d22362ec864d0751222633a87c90e7f17e433e45e5871e187c1a3842108be13042f2472d822e19e2379c36706811b5e301809b013e14940608b5c8d73116420c40c7818e2222341c34500a60594050467588921b5a328c1010b87023c071459b871e038c2a582a48b1b15bc1fd84188a5b176c2da867e87b302441ec83c28a230214006809f048205720b0c161003d123608c83f901a10f3e22f8418806700cc4f340c5818a144218dc3930de502e623b8346806700cc05c830b86da0bf205cc98b0a5a2b34019891d01ee1a0c2f18b370c9a179c06585e90cf602e417ec393068102e6014802101ee2234448835d008e012405b80b90e5a))) (q (q (ReplayFast.packedGroup 6 0x19342f14c7983c62f7a63bc08f018931d614b8b29001a033a114c32b045131ce1d2865f0cba19842da8b37019619fc33c81330e550de61fc80ef06f1167e014859e98e3007404f4c6f83c600ca2dbc4310b6e1caa0b7c1e302dd31b614b869098d7082c32bc65700bd31a623584be8e0b1c1407246eb80be17ac2f185d3166e1bac5aa4c6781e214b258ec29701de2c742d14c6581ee16be2a985ae985b0934616414f829e0cf261bc101186d31860748144982311246084bb5821a2ed25e8c0e917a23182465c45d1195318e20080e498c303a424644bb8976104a62fc3ad0ba1093e127809c8a5f14cc297826a842f170410b4c5d831e2b4262bc0eb0bc218342dd8c5698b7139448b454b8a960a9a62cc0eb18af0a5c5f24c55911e2af2629c0910e693146085841a989f06f45194c4d87a21b223d5c29701d61eaa625c88f128515362cc854c8b870e640858420849703f42e140c18182092a624c61d16a9311e11c823d02d5311611f82390139310e0018bd68b9f164c2e74c418a022aa205ec1ef00cf0424033408d817a023404d419d8a02260a0cac19d032a09c261fc0ff01c5092e12580988bc304642f04c3d87ee30c261dc4f3130530d60ce8c34977f09345df45e181d6151a208c3f7082116762538ad10bc212fa288c5bb0c26144424642e58b3a03f41cc840114660b9437f42ef83de093408482ee882303b42084c39947219dc5cf4c378802108261ac24b02d130ce08c83f9085530c60758378985f023c07e809a985b023c07f80988e2b0fc4224871497f7101c5fd4c2b86060cba614c0fd17e9309e20e841b0aee17222b5c41d0ad61722328c4010ca1309622a8c238632051a610cbfb0221307e1fb80f10825112e499844b125930761be83890995306e1cf83a112593066298835a8ceb03dc33a4c17872e13141c48418981f0e842e8c3f90ba1302e1d1839f15ed2f961fc811901a52f6611c823b05dd02ae11f823b01c502a605580a901310f8e22683e2972b112c1dd4b3f811e03fc599c24d013d1c1620587048c4f0d743134b278a4a2d723c9c0ed0f25172e0df85ca8a7b082c29e43e981e20fa238ec3af17b1175601085d48d3f1a7c5b2466981da2f921b9c01106e513be0f084ee88c70d8c38e42d985020b6219ec33d08c5149e0e2866888470eac21142f985f2149a573c3b5164d1cd6201873494670e645194ae18af20e5c0f584ca82df09340b74adb895206e256ac7231666035a565c397167d2a86105811f0a791ece08087b294e302a409846d987e210aa223c447172518f611b82330db10c3e18784d688cb119431e49ef86d62d6a4cac079072a163a21fc101087d249e1ff889091a30e7c1b08bd48d730fec35c488d8802041c21044d389a62b52063c0c700a5134e550899513de0e94573835d111a249c3008adb08a603dc6058acb00762d2c570811f07e22e5405a84d311a2178c538802500b9302e1af8ae7954226545738adb181e197c2da8c1718162fba607cae715b6303c4b44c179542265407b85b500ba00943698a7095cf2234300892695cb14040194aa195aa223449385011542133457244d3966e191c0398077085610b401380350792134c5658355076a2b9a60ac3a1088a0eea5fec3a117f9304e01487c898230fc420946ff8732042c04784010dfe284a607c3a513dd3036235860292c325842f1488d80662234572c4f315c9302e0e88ae4912707fc4494c0986c2074438e4b81831e2e0251cc33b07e20e9c2e8488d97162b2c4468c0708ea28e2603c393068d28e63888a70911b2e2c565802f180e00cc2ec8b37073e0e4c4468ae7095e302451c898d13dd30263578ae10f9227ba603cb8b06c62b2a602c9610cb9300e1b283ba98030ebc5b04bff86d20d024c9c3a5132625a25bac39916e901260c381bf0052008c2e5804897fb11341dd4be9823e0ebc22483f117d12fee04780e497f30e944b445cb8bb22cdc2ed861d0b950ea61af83a897ef0d8c1d44b81829a2e02513c11f144d01b61cd806c97eb023c06e42cf859e12fa183c30709b52f761d2828f851e19fa58ec61b166a06dc0d98377001a035229ec3b1163a1a521f4c3f717ba0fa403045278a7a149a296c021005214b4024451f86c61c6a143c2870a3e2d722fdc3ab0bf50b96172842097e715bc0fd4bf18ae2132a59fc57909951b860e186e08a3b00d459f44918a3a12425f4cbe908552fbe07b8060968705345a14725804a1c92122c2450a32145c20a4bed81fa01a25e0c3af178101ae0f7806a97d707bc036488f8732223a352c3b30d492f861fb8be0806300c408d80728b3f167c023471180461c42242c46509092fa634385f900e52f9e2f585d30e312f961fb811701a52f8e0e4805e86eb00bc1b1888d16890dce1b9800f06ea2f8414b86070ba606e25f0c29701e603525efc24d02d105460ca815102d12f7607880d097b72d340304bd9823e2ef25c8c11d0cf11c6e1d58b908bf700d459b864d0e3601d21bcc4a7039e0a5c1bc85fb063e174c06a800d16512f5e1fb80ed01a12e7e07c844907e217725b0c3f10c8e2cdc22487c9023e009c5b04b918c9a2cdc01a8b9100e60f245cf4bd5805e09222d5c02101ee16aa36ac4130daa19f25e9c3670c4d2f461f4805c979f15c42634327864e06641174b7b872e2dea442c03d1109) (ReplayFast.packedGroup 6 0x3a4399805d0bc62cdc59a8659033e230c5a5889e829303244198bb7022207ac0a482510fb1052622980e9047608e441385e9094219ec60f854f05da0c540a483cd816a3112174c2f905d20262055c25f04c608ec11f80dd0bca02aa1a8c1e702d10ba6130825f04aa098c11d82e90ca2200c41083730da6311441f80b5004a07242db835086e70d74144435184a21f72174ccb305d20d443ec882110661fec02c825910520e7c4b4865f0b6a2fbc0de81c902d2208a1a8c35106e60c2c3f84373874a2fe407b865f0cba16d459b805d00c2000401281bd0f9201cc089837302db08f411c847502d90dce11d883f17f621a21a8c3a50476200440a805917f20af432e8027166e1f240398817066f044c5fd4331839205345bc805e85d30cdc014833105d22052198c3a50476264c46e8330866f208441987fb072623741d183a1107a1ca441b43319002044c08f8bfb102d0be604c826104c6133402b82bd05f2010217fc23b047e213415b88c285f30e6c37942f180420e942f185e7166e032c4494169833605a2174c239047e008404e809f016a039c37c42e18af22f62160c3970c590ad6279881884e70fe408c844d074200842688bd101d2003c04480870cfe178c2f485b5166a191c2e884a10cbe2f94619842d0a7e051c5fe82f10b5a0d441b086b70aca0f32096c1cf06e5026605382bd014e04b412c87e304e621ec04c8443004e20943e48b370cba0d945e14259847a08fc353412d90e204b41b08258825b04b412cc2510fc504b6139887b0132143412f825504c608ec02182b510f21944421812d0232117c19b888704b20ac404187530b5a1d7215ac2c1104909ce13987e3056a21e4412836505830e9411d88dd1326202408981171852210a139c5bf06be0e7c15a8879104a25a4332823b047e0b020bdc273055a05ec32142c18bf218240cf8a311086044c15bc40701c90ad622c80988563042c5db42518186311204cc25f04aa02641588251065e0cdc15a8453089a0be443c42b584be095419b85a5065e0aac404823b04721e243c182b50f3214ec28b82b705ba1ddc16084b90aba1ab40bb81c904610ade3a180f701d221e415b8842858321f40e88776856b15cc170887901ee1d0a128c2b11012026415a886f0582094443c845301ee1d0c17f879905d21ddc27e88870ae2074443e42ff84721e0c139823b0f12142412a82ff07c2190a17fc51702f5094604c82b5058221bc11d8239081a0bfc3c48783066214ec28b855f04a2190a2afc50904aa0f862d285b307c21e5a198c7990ae615e444384f710f90bfe4378457089a221c17cc87b0ae60fec17f42c190de08ec11c87870f021e3422b8453089a221c43c887b0ae61e3c29d85170abe1aa419882f90f22164c2758882856b0ac404c823b04720aac16087870f021e3415a82b908ae114c3ba878f110e2fcc43c45bf969621c2160c09905622024160845310f2113443d83fb0632221c155823b16f621f40f085bf03f61dca2dfc87d056220240f08099055608e415681fb0ee10b0611d82390f120ab43c142b181321434284825f04aa08ec160832f10de18ec43c84530562160c5c780fd0b7e210a160c099055f042434d4099855e01fc04c8080857f07d40364099847208fc0848098856f100405542af855e114c43c844d10f6223c03f42b1847608e415882b70fa60ab43e742b7847608e415982c30f950ac611d82390f9a1f4415c87d4855f21bc12f8255065e08ec11c82af0f9a1f4415b82b50f6232dc3e342af847608e415787cb05820afc3d68cb70f850abe11c82ad05620abc3e087a9196f019403f428581360a1404f4c5f81d228f2246c0e909191aee23586bb083130fe3058144891b2cd462f800f09190a7e047829f187d199e0f084be8baf175c33383c6996b051436c86470c152c465858449162132ce1ae82fc99630e4c08685790c0613041e1c3830841025604a83c298f72fdc63d8826982f025439a492788be15bc5bd8c1707fa249a5fbc02f17ed32be14a80e495b7071c56d498b8736262a656c08f187d2b6e14b8ada99570fdc07685ae86eb008c0c78374992f155464b41bb801a06ea618c05f0bce032c3884c0f81fa1a6a1b9c3f706e630c2268c3f9023203a41d68bd100ba003c2f18647181e13442164ca986da064a653c495093e2b4256dc14d15b5019e0f48066994b072c5684c75839e31d2651c5c5019d200e401880104e126260e389889943071c019497589d625d264fc4fd1375323607b8c8c993b072443543e388a60f8a64dc4551609326607b80e911e5034e06780d3001a0ddc0dc4a3781d203d451b4c9786320b22071c5e501c5067e08b819f17ad325607a80f715b12b8e0e68ae2991707346454c93839a00ca636c0f10cb11cbe08b8c6c8dfb0e5c39784210ace1bf2648c36f06e216825e7c1eb179d323e0ff86b0991b03a452742d5822e2f5a09fc2d5013d02660618098826f04dc09f859e9917072447e4c8988860eea449cba7112619b25c9c3b107f204845c94c87823e28c2640cb37190127be0cd868d807627ba028c0510d1a015261bc0f50065083e1078c36990b03fc3424c83865608ba0b4c239047a05a2640c43f022628c261bc21104e1144e21f86510a2630da63fc45d0d9131f602f85b50cbe178c59b83a50b6e19e409d8bc298f7)) (q (ReplayFast.packedGroup 6 0x18ac56c88dd043226420b0c28702c22b4c4c8428782c226441ca86090681058656486290c460db4300805b0186091c0b081110136028400b852500a61a0c38f4161848e030c1b6839f011e0274292816114de0a1c5ae802507d60a0c02e83c916b6178c013864d06be0d320b0c0c3011e02742ff837d0702091c3008ad9073e226444b80c502c200dc1af89ed17f20b84089811f01ca056c150862d98a611da311c9230bab0d842ea458581ce188c51b8c950dae1614301865100b2030404f8309006e0582314c0e70c4628dc64a809b0512100456246278052082c5dd4623811e28da0c9c36b0325186e01a8593076e136c26b81ff08f61c2a304c501016d179607883b1022e1a2c2f186cb0002000c3c945d183a2070c54e415b96e62b74185815a833f197c0cf865c8b7f0e6c2ff446987361b420adc15b13d50bc6240846882b70bc403d85d112422dcc56e81ed0b7e00cc03680fd146628d40ad8ad68ba30204178c0330c120bc40de8699131e17445728a9b0636072453642f18ba22b9449080330bca263c1b280330042017c2f380cb153627ac01482f103ce0adc536460989d62b7a2f2cae51536262c2e8c03309e62b722e5c02316822e9a2dfc365006516e618e84d28b6f123c21145b383fa1de22d6c3b116bd16a60e88c6a8b4b0b7c5e242518402094432945038802040420d440b8cea03dc444867d0002140c365429f88160a7a2d0c08f02021b5c09fc13f111915a65b28275098610822b2c3fb0b51157e0ec82010dd5157620383b881c3308407041f583ea043a0cfc5bb166e067a29fc10900d114ee201840507120edc2c98b890992135c2b48ace8a4703c433f45178042018a286c1171461142603085eb0bd209ec33d84b18d1e12fa09fc10d011e04fc328449186da0fac1a2849100a911a6258846889a331242f844bb87222e1a249c3970ade2e2221dc0810d3110be078805c879b0d841cf88dc87730edc249438d8c12188c2d040d18b7603421c3c18f174d0c561d2866c85ff0edc291423d895e0e5c5c341a783921c220b6c0290b960ada0b5c26104aa05b40b581e7034d05ae11e823908ea05aa15cc5f301960ade1b2862083f307e43af427381d21b82128c629043908863ce80650e9904be084827481331e043c382b90f1d01be2808099025e01bc27988388413015c15e406f874a0944037811701d22f74110820906ba0adc139805d0002000c14487930fe10ade0de8169056e074443542b783be3272104c3a504a201bc08b80e905c208840de8bdd04be098c064812900b62fe410483490e66009415b81690c02219215bc26104c601ec02082fe84130adc03d82090fd10b8632f8b8d0cb90ade5fc82b68443097c131806f019204a412880e9022e0e9403085e3166e2cd4518819f04e6088415bc2e10c02227a110c25100de03a40308273074a045c2f18b3700e6009c2f484a104be098c064812906ba0adc17f822100a602d41dc814485ff1b0415e42b78dce0af2139c06f022e094407485e3074a2cdc0398027146219645ee825f04c60324094805b00f61fa43f9862704130d9c3aa406f84a201bc19d803504e6082415b802106c231f215bc7dd05fe1fd2104c27300de00d412883a50412178c59b82b700e50826104806101ce02aa15bc25100de09cc01a833b0226047c15b82ff041216d4300865f109a0d7c5fc42ff874a08ec11f80ab01ce01842f185e9166e19ec03987c902260bb4072831505fd09ce0378251037a09cc0e887f502d23272139c05b074a010c010836100f631cc17883bb026e19fa037c25100de09cc42987dd05d3074417c427380de094405580e704e6178c59b84f305d10c561f7845309750be6010836518f90ba63fa802917ba1f2408982b684e7039c33f80610fea03fc0f087e680df094403785e30412016405580e700ba018401281bd04b205a442e420990a62e1441f816903c606f421d884480df01bc13982e904120bb611d823f18c50ba612f8263169604c2139c06f04761944423406f966e0e9411d823f00de01cc3e4811304e60bb45a58850856f08ec11f8853056e2312037c2e900de0bb4429406f804e002430d8251074a097c13182bd06d20e1c02c838d06aa04a442681d116aa082c2298b6103fe01bc42b86f110a210bc26d42ed80b20962174c027108e0ad602c82bc84a30ad4569825084e7211c15b88a084a30ad402b826104c60af40208219872a1bca104c4f310a506b603c863a82931a842f8412f81320be41748251025e1fec08b83a504be098c13080c9025208ec03d87d70d861d4433c82970bf2202c0f5874b036206b43a68219095e2b2c40a83f7041104be12f8263019204a40a4812f04a21f64139883707f60bb41b0882908b216e2176c0e904a21f6433f85e7019609cc41b83fb004211642dc8bb9079a011a170c03b057a0da4377412f829203a412f8263019204a41d2811705da04bc0de81eb00c2178c59b8b350cb228c40398007019e0a5c44a8b4b111504be0b48117074a03a411d82e10bc62cdc03b807303fe009c09782bc85c301740308025039a216c08682e085db03a408b8bdd0292097c13180c9025208ec03d87390ea20a5c08687e6829303a40a483a5022e2f7418a805d05da178c3f883e1966e2cd40cf43158002000c012879310ca079c0b642ed874a) (q (ReplayFast.packedGroup 6 0x157e1d5855e8f1317c43c3c5bb0c3a31d23c2c29701a51e0e0e68bee8b3b072c2ce478186fe0d0219fc391067d0b0602c84010581151e4df85468ef30e845ca477789fa025a3bac17f0b7a135a1a1c75507260d0a351c21105fd14de1d783f10d450f1e61a801d018102961de80a50a6e0f1a31ac1710c690d6e442835a8dcf05c4373477384ae30aa0bfc4d702fe136a3b8c56f03ce30745bd455f83b208042af84a7000a00040da8b310ca50e2e1c588f08123180c048847688430ffc2a184208717039c64c80f511da1dc43ef87dd0af20e2c658477189e623da3aec5eb0c2e329a112c1d5031211ac112475b8a6614c41a9413f872204fa3aacacd05891d460848bea8e9b0e6c07e8bed090602023a1c39f06c225a238fc10303d209d237cc1c90a7904562278b9280e70e94039811517f11bbe24e863716ee104a241c1ed00d910de1af8664885b12941d281d10416195c00280010df22d521abc101080210fc255813086a310b40ff858709b50cde17a8bc081a303442f840918122043459942f38cb219da16fc03f09060d5a10fc029174e087c5a342cf87aa04a215ac4af15c109660128c30847f19c416f8bf680a705d402940b3880a10da056c0b30159029605280ba834b0014031416b831e1c720b4cb37182502ae37780ab01bb01bc1048601114e0374430835102d2066c6238585037a078c2358033094e03ec2ad82ce81bb082401280dd034a212206ec82d0c02229c12f8263047608fc02c80dd04b2039c44d86cb0bc62cdc0b58a31066e22aa0d2c1a504b20e042ff41a5841200944168733113505ae59b86590f92212401382b481b7047c39c40ab8dde082402d825f04c608ec037807b0fda20b4055816b00b20694089813101b60bcc32888a685e700a43778209104e178c2f48b370cf628c4039889b06de0e741d888b9058a161463288bd0b260bb622e82f2834b00a411d823f05da03944538407104e2584455416b80de20b43f6820900b601ec130825f04aa098c4248129022e05ac0d28861031e1d220b5c23b0ea208240b5858503a20a5c637874a815701bc416825f04c602ac42481290e3703a408b87388df7072437d8620841301bc407821911360cec104826104c601044168079099a0eac34c858503d200cc6078849187a0ac445347198e322cc4338471380de22e236cc4490db11c2e037882c8df32cc45dd46f180de203a377c06f10e91ac630e86b08dd701bc3f642ad8f0a0ab43c546e785f6028c31a46d7880e32b2366cc5f13311b0655981bf15051ade2798ab88d3f13cc48a438b87020e2c210468f9192063c4b343c386f60f0a21ec37b06fa10f2341c1cd163916a61d884a50b51038e2bf803281bb038c06e417983c2156c284417582f205d2027c683009e2a641c88601016e013c1448a988d07013c3158a988b87045c32c8c3e87530084639404f8066275c2e1804f06ba2fe4230865f144216d46078979104e1b2c485800106d20ea2027c3a50b86013c485836508c223745108c0f12f1013e2e180c3009e1b3401383a9952e029c2e1835f17f21184332865f0cba28840ad85b50c9a303c20383a912f22a7c5f782c50ba1170e040836d0d062f344bc457d87f60e6402b810b0c0615a420d85c308b6150c2be468380b601fa321c3af0c85004630e86a1040600445ab45ad823e16b233aca31178a109c1dd417582ea007a336c56f08391716279816082bf008c022415782be00140ab45078a0e29740c889028a0f06240c7891089630a5c62c814d0b8a2ca2233c50708cd084e24e82130961142e0118c5c85b7129c0a684bf0a1606e216cc2d901390afe08482be850f04845de4097812e0d745e68286812f2adc1438097157e0e5434182db1576042c1fd856885b70b6c32f861d0d060a1c33681f314ca06f41ca8097157e278c34a846115861ca4516466d850e09d414380fd145a278c230c3a5033e2fe216dcbf913c50b1625783b70e250a1e3368ac1072617fc1c98987050e2aec48c86f3156e0f3455642878cea0b6c04b8abf156e08f434740d98392329a04bc9e30d3e2aec55b844507420a1c5568425023e11841628a2d0d6e261c03f80f717ba0b843ad8743123225a407f80d900760d7426983350f12013c3c682ad012e1e0a35bc69f15762adc22289e3084a11841628a2d01fa1adc07c84d3057e1a0a35bc69f15762adc22289e3084a11841628a2d01fa023c3a186ad8e6e0202162c11f084a032407686590256182c33b875b0f42051c608807f00ca04243dc82c509a51aa61c98bfe8d4f0f241d780f70c851a7e143862b155912461c184c0850f0a1c1ae8ab713c600d43324287850e2f344c34287956e016c4f1803500fe19941b089190c02030c248828715751a3e2758ac28a3b147428644bb896a12ea345c71b071217ea341c4f3158119f607e87268ceb2b04336c4f3156d19966028bfc8c470da401d80528ba307342e845a187221682193c1e3064d182607e869e8b3706fc5a144ab811e2cba1ecc40307b1053e255814e8b0b01bc459429980b2166a119c233053105860b08032850f0f245f4416182c218ac56c8161050e248c1b4803b1132225c5a5815b074218244c885850c460d541e489ed0c872d845f485e31705188e1bd8bfe8c1308640b04287850e27b21f5c36511b90a1e1b283a502c2) (ReplayFast.packedGroup 6 0xef40378501009a01a444082890c060fbc318816708e217241f387d087df01a402685010c0611ac51981bd095a29821dec4f30a020134034863b077a01e44ef80350cca31521dec04d00d2239401a8665189504ce08b829701d6034a026c0690216120c393806f0a02013442c8490809b01a40378501009a04cc51981bd0c310136034806f02161c9c0fa863b0512180c248804d0142097459341338216120c3f2849080d30d7c569813300d20ef44128133025e01a41de89e911c620d41ca834700b6082402b84690e9a27444e2871106ea176c50485bb0eaa316450243bd95a604bc1f7839f06920e544b486610196086c34c8b7d01ce03f41de80b717990ef61cf89690cbe16ec40f865d0c9a114c27988e5107627242a288d108fa0ef234cc4f30d3104be0f4812e8d33239438889d487df0e5402b848303da039c07e839f12d2197c229833b09d61bbc1bb83ef07ee206416289ca826704cc34c84690d6d1a6656981330d6e0e541a3846b02660afc2808a5d1222013c01782b70bb6184c337c1c70a1517ee23584ad805e0adc21ac5db0c26142a099c069026611a42808212877b16ec24e80f906760fdc5b8841117c2316420984ad0a2a0ef4043866e842713cc4ef413382662b4c1cf850112d217ec37b413380d20e6c2ff806f057e0e6c02b839f068e25a432f85bb104203f4280804f0266216450884eb14c61d5462c8a5e82670e7c4b4866101961c4446d406989e61b44034843502660e543a88b7d0b1e058407380fd00f2293c49f81170a1a17c42f985bb0196192414b80cf00061ea45a2406989e61b4421a8133072a2a2c34c827500d206f41a3893f08d6063c109469981ce03f40848a4f02c2045c28685f10be616ec30e80cb0e2224fc03c8699037a1e12368c1330d6e10d6099805707360afc21a8483099a039c07e86d1068e01bc27587df11e6294450c884f00461d540c7871d14991f7e08b850d0be217cc2dd861d01961f7c5358711123d1f7e3ef8867151a1d5462c8a888fbf071c3c2452b8046141e08b848b831e2ef221ac39b0da20e6c2ff839b0266141c1a3846b01021a640de850114ba2444109c14d0b9504ce569803509d6122c1cf81330426079403789690cca118432e864d178a0f241ca834704ea03f4279839500ae20045298855100611dc201870e8427122c1cf808112d2118432e8b37181e2022099c48b006a04cc332807308c2044c279852a8267122c01a839f08a625a4332807308c204cc32f8113072a0d1c235843501fa042447682130f2d10d62798797086a250a3d0c5010def13cc53045fb8cc2032c388869e89170e6c2df86d1006a13ac037839b00ae122c24180fd0cca118437b813310821fa42fd8a1a8def23d447c87df0bf71d541a3448b8a0200d4275806f057e0e6c02b848b10b2298c1a3875514be305432e8b370c121bdc508448b8a020afc027814d038e00d4275839f0bf6245c01182b7031e122a2fdc4fd012e00d41cf84af0faa17ec60a89130f42008c24582b68bf719743308b370bf6032c51883830e22044c5098913024223aa412c4f3140d012e08480bd049a012c050480989e6202240fc63d103d1ade28086b69047140447d4821890602045c7481997362dc44e34803876e200a40bc405071d20565fd8c850cb518b63168346803f052c00f480b880e31fa404c6551455200e20284b7071d20064a28a0d14aa00bc0398665022628bc59145d7877a104c28a85d68ff7116421c449180ae124214dc29b0ca91fd62dd861d01a51bb625786ec80d301e4034473f83da2752297c5b9012e0c64027426f84de09a4094852e8e5715d435c421383ba156c07c82128d6311ac12345298186023c07f809a853706fc10086b10be1040e38f81030317020434d4173990e1cfc5cf41338e86197459b86450c9a23440b9852906c20e7c2a286610196197c24e89930236047401a866508a60cec0118ba70e5608d40c58133053514ae50e8a2f15210d2e294852b06950a6607e808f09560a6220bc3b71756105a3f9c4ad0c6d1fc605a8c2e8fd31d3450f45b9862e16e23f3c9bf07891f8e4a680350cca17ec1db8970832b09345ef80c3179101460ca805082cb0db40b247dd83c6320a3e6c1e304511ace3e682fe866300d4012835f073e0cc20b2c0c3048e0154359816501391f661b686e48e47071c34a42f585ea1bda2b5c56b08351b1e14b83f902421c8c2f885bb0c3a1b1c06b47d7818630ba3eac4af0c351b1e00681b28d231b1c34847d387e21114209459b8c3a166a087c1e9021d1f461cc8c508f9f07242314427884e15123e6c389077115a61fd8a5682cf28cc08581670c05131e23a84c68923042c30184910ad11f2e235834684a7094c60a45dd81f6177211bc07b0e7508d611a823700251f1e09083af01e21cc23e1c10b0802037e04780df0f8312ac51447b9806a0eac3c980030e651ec61418165164d1b7e36f850c8f530d7c2db47a18322063c52f479d81ea0784030479980421e2e07b878a8f2f23dc49f846111c91e4603788608b231644019478d852e2892325caa308fe2ad2101c2030416276a1f6c1eb17e10c161b683ec85bf0ed416f4217860a085a30dc3ab0c3518ce2248cb48a770df429d4569872215a21e2c0f918490cce1e2864b0c650a061408301059a0cca3c5c11f0e61))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c051893f02820eec332845712860cc44a34141816e06ac18d8073014624fc066865d166e28c4089843f0a1a23da051c0b703560c6c03980cd009a0e7c19d80a30be2197c0a0864514620eec4a181ff022611443598946835713cc03980b70da611d20b8c3e7184d033627980cc81ab13ac50440cd80e60fbc47240a38b6a028c47b8b3f0f060582051c5bb0b6a03c41fb8b71085e01840d8800301a9022e026802f06c20e7c5924013802604dc1dd4013809a10c433f8021005e0d841cf833b0cbe19743308b370c9a08d4065864514620d2c2a283df008e05c405182fb04fa06bc0d5863700260efc066808a88eb140448a44638a02013a213c5d5009909261c8851280e713cc275804d016e09242318073084e066c23e8628884f325459f8c8c80e7118c213847508c6109c1af8a0d009a1ee452a8453006a0e7c33283bb00e62c8c32f8113080e16d46428ae300c1109e300842688fb078c259443798e22f7a213c35f08c601341cf8437140e00d43328b1908fa05840e680610bc616d432f8c89084d11f612480b7033611ce0f18194886f118c026839f12d2197c2da8061037a10dc0e68160886f092405b819b03290d3603f81648493118c0268501049203dc07a80e91572013c09f8a2a84931804026839f157209241af89690cbe16d42e8806084932ae4229804d073e0cec1af89690bda197c32e8001093a16ec21b864d04920d3423e887f0a5211cc51544758c022c7a231c7d9016d108e28087768837073434443dd8e6a143a026c4eb08c60134211841b07ba118c02680b70ee2327a20dc46308350f3e2b183ce88c7118c01a835f08ea013425684f30cca26ca256c46306be11d41ee804d066212b2231c04d08ea118a259cbdf021a09346384475816e0c6c27e850107ba02dc04b8475033d0f7602683ef07ba13ac211c4f3136d0fbe36980b687bb01341ee84c106be132c01a804d07ba19941cf89690cba2cdc3268645084607fc1f784f313650fbe23d804d09650f7602683dd07de0c6c05b43dd899600d41af80b7009a0e7c230896900e6199432e8113166e19343228bc5084607fc1e4847b0caa0c6c4ae898107ba101c40a42c5880e0b12265c0b7009a1b4c23144c189e626ba259c4dd095b13cc249447381da10441fb863d0bad11be27988d488c713cc4ac43ef8a0225fa12dc4eb1361067e1cb86ec833b12cc40b40b7809a02dc0ce819f09e625ca0cfc04d016e06744038805033e25bc27e892712ed067e0cf804d033a02dc257835f073e25a43f1865c833f067405b804d12e9067605b835f009a067c279837508de0fbc231819d136e26cc4d783310925067623183ef033a067c38885d9166e11bc32281ff073e0d7c3268bd508f602dc026825b095e13641bd83b7135a2b840ad81c70f9612b212dc19f06ea02dc0268c9f009a067c3888375016e0e4c1f789b508c626c42ec8b3708de28c4089835f073e19342a283c908b615bc12d84cb098a11ac0cf81bd09590fbe0cf87110bb211bc1cf835f019619841f783ba88df13cc05b804d12b211cc237819f0e220e7c1af85d90c9a2f5423d80b7009a12bc4ab83b709ae164c27e895a88e7067c388835f01961984279806f016e013460a877912b225543ff892712b5067627980b7009a11cc0ce449389fa26e2239c463033e010c0d1846f031e02dc026808309fa1b14239844d0a0225fc11e898088e714043b4897f08be025a237c04d033e0dd405b881d09e626dc037846309fa26c449389ba88c7067c38880cb0cc21d0a20dc04d083510de1fa87f2833f067c05b835f009a11bc46384eb11ae10dc46987d508c510de026846f016e231c01a843688df0c2c0cf446389fa236220dc50113090bd61c98538833f0bd4279819e87bb0edc220838909bd067e05b804d12b200d427589b706be0e7c27e89b917f201cc0cf86650226258c2ae89b2866312242b481130792169451842f5816e013427989af0c0223520a0c39f0be2193c32f8674826b0e4c35740b7826a0f3409a85d5066213ac2bc8393083612bc0a080b709fa2a3c1f680f514d502de23181bd072614042ea804306920bd407a80b6828314042ea80ab01ce118c0de80430346216452e8493012e05041448603098211bc1c183dd0c1d106e1c985010baa02ac073886d151a0a24301847308de172420d83dd87ba1bf205bc391016e0a222bcc1350baa0cc427984fd15162a5422f80f5176a058209ac33109d615e430d890709e624141c984af026a13f448483ed191504d627583310c36241c2798905095e0e4c336857906be0e7c27e890907da23f407d813500c1186e1b6833109d60bf427e84f306da0d7c3c08a9313aa2a5401a861b0cca2a42336c579043602ac198866d0fc2240c27984fd120a249c484466d866218041b684f305fa2a2a2bcc33110460db417e85788c33117c33645798f420cc63e783310af20d7c2798025073e17b4471836d05fa281a2fdc1c90285163e1f6815a8af30cc42bc806f09fa18043ed892711d115e630084f311c903460688a30884f0edc34543ef966e19342138a30877b12bc17f42f58af22e220b3c0790b1d01a601a82f4809b0d7c03482e509e60ef40268069146606f40858399073e059c0878b7d02c218641f785fb0e7d186650e85fb8bf6180a1f7c72d0be216ec30e813282cf) (ReplayFast.packedGroup 6 0x76e1da8021026a01bc18581db074211141b28c150286197c32e8661037a16d459b80cb0a4608d418a8ba703fe060403d822a846b12bc5d489bd072608d436d41db83b604d44e9838786ca0e9446e43518a02297a02fc02503921d7402f41c38392070a187c3a5061d0d0e1b3876685f7224460341db876a12bc5d481bf80de00565e98367002a0d0a09acb8b026906ae1d28b370c8e0d445d641a78a02243209ac501061600bc25781ab03b60c2c01781ab026a06fc0128387005e01bc0d382fb13e9069e0c783650052069a1c3c02f11de237c21783a507c2178a0dfc02f095e06fc0edc92b13e6076c55241bf805e32cc0128c150cbe19842da80cb085e01741c58387138104d601784af07be06fc09a8aa6837f00bc0df8393095e1ca449689f5031e0d9429684fd01f6163c57f43df805e0f7c48689d904a62a921efc02f07be12bc49589f303b70e4c014818f06ca1c2427e81db15f20fb456342538052094a1efccb3088a0e8401285fa835725444cc88cd00520e9415b82530bb206ac4cd8b370d560ef2129c2b706ca094a1e6c10d0e710efe5e38610873f03b408b83af089217841b0c60d0c1616ec59b8b9c86bf0dac339434f874a047c226842a86630da45e6431d800e1cc218dc07f032700ec0c9430f8d9617b42f1835d18010bd60a681c90286125424f8614858b140452c41f38a0227620e1c02500be17ac30b83a5194e17b20dfc059058a2bca0d5c4fd134106860d0896b039a299a0d0c1c91311067e280897a82830e841d289f480d312bc1db853b071d01360ba81a0805f00bc03481ed14660132034c02f063600bc257806915c20132034c04d00d2016400984af072e2e1c0a0896d134a254c01a87c90be6032c38887b3119d06462278c22828301a40098c93186e05044e7802500c6179c06587110c0223820a0c0131902178c0318517004a16844804069809a004c019806912be285c0ed8025095e15fc03185e31386193459b83ab006a070c5188645076e0fec08981ff09b211ec1a783c90ff504161d58035032101a6034802f043602ac1a482fa80d3004c019857f00d226940828c5880d3004c0198c9300d2273c4fe802517623162034c01300d20504540406980d2196400185a282af07cc519402f809a1bd40174105863e17d42868952805f0134082801313b6180401781570317020431d4157802625b40df81aa820b0e5c01781570e521ecc0cf81050315067e00980cd12da2694467802306c61c720abc397002612bc30081a3019a055c5c3805700fa1b120abc0130c0203340d1812b01021d2408f830e814311ac0cf402f805e1804026402f805e004c053890f004212bc1c9804d170e2ac437a8363019a1c744ed402f809a004c01787ed0fde249c27f893c805f016c04182f503aa054c026818703461d7c017839705120d1c1ae846b09860f7c2ed85b50c26145c0ab80e7048210741f380a085eb016c041804d00261b4c43081a310c603343628927196216e419a876481470c7422a8146809b004c1a4804d114e0c2c49a802f05ea028c53f87110bb20bec59b87c916090bd6026801313f5050601287328147004c02680a306362aba026c0a300260d24026803501560bd418586d306620bec1af8025006a004c65983610f8e05044784361926e29140c78c6686bf240450b8a8100421f1a198c3930e521b4c01a83ab00260cc401283930e5200d41d5801319661e2c49b818f01ee14b2198c9010f322a0217ac0a3015601341a4830b0da60bd417d83308697008c2454331806a0eac009830f066200d41d580130f92047c2f980cb0e22233c47882bf01da2dbc348433192da285c15f811701da00cc14b8690861f0eac0098937148a2a0401183630a0d0bee1c98347095e0edc5d487750b32314c44842f58da60e4c39480130e9a233c4b689a500460d8c0b5425982421a420e1c03500261f242868a448323045c348417187261b6a026c3930972013400981710636273c2ff814111c105c605183930972013400986d314b6072412c85ff121d05060e482588147028c02b86d30726050401a8013057e17fc5e6834700660d7430481c102e219542f980cb09fe188449e88f10faa0804363893682e307043c88863142e1d5410086c71501028e0a0821b01461b4c1c981c30e0200d41d580130ca617c42da87250bfe24020a0c6d3028212e402680130386086c38089010e4a17ac30b8901004a03340b841418972013400982f508d61c844e740a38026204c4be880f07260c2c03e88cf06c60644369834712da068c01186c50eaa1c744d2404d802627fc051804d002611a44e7839b0b7e23841a381410e2108d602c8409071d06c62248c56835f0e54009875116ce2a0a0d5c013119e25b40c787110046176c309817195a211ac603414188d610d2066c0cd121e0624480404d802601344ff80130636028c0978ca1139d013600989ff0026254c15f804c819b06440c78a5a816f064434740a38026254a045c26500e716f4187404d93b607040194013809a01cc604839f00e60d8402680a3011619fc0108012814701bc02680b707de03341c882890c0611c405180e701ea03a40b0813f177e21540b840cd819a0fbc50340cd809a0f3403940a3884e01ce1af84f309d6028c03983ef1289028e27980b703560c6c066803500e6)) (q (ReplayFast.packedGroup 6 0x4c62558a711859023634284ab011a04c2020c26304c2010415e41b18be201da0d7c3af03b50626346846505a1020e280808315a613d40cf8b150106062454189390046086457681af160e1ad422f846b16ea1c4452385db1466042c5da81bd03e506be5768a831272061c1ca8449068e11ac38885df094206bc01986090bc2291a0d7c6c1035d06261ca8585116e062458381550d6a117c23b83fd0fa106261ca8751006618240d88a468107067c27a823d03f2020c57689a7150606243008b0683130624358802503aa0e9c30a80090f1627fa0fcc08315da2a0c49c8703134d020e1128601150624e40c38083134e07540d181f8844b269c5418b0704860da411283448487269c01286cb0bc62cdc1218938847b13d44d38b1504a618ac576823d0722161445b845f0c0611c42b580e70b61094e27a819f134e2c1c1298aed0b560d3449c4253934e2c1c07b825300760da42768b13076a19cc1e4864313fd094e4d38939104e178c59b8243982627fa11ec601127108ae07d8bdb0bb907ce01980eb0a2106fe1d783f10a6e002400584a7038a080434e41b3801a1852056c3af0f15007600e80ac833f067c0d984f3157906ce280819e83570ca41918142834f117c5da41a18c5e160a0cfc5c7156106460f384c682e307343c2416d983a10620b5c11f182626fc0c8416988ba313204ac54b01290416076810482b70fdc1cf415987660bb20aac3ff079d01be25b806e80a7072c16d40398072014a0a0c1cb0961048e0a08aeb075e27c200ac6d3002902b61e080ad07b5031e0918457089e326a036c3b5007601b41b582df018d050e1da82df026b1d6c04c412387c62c4206bc3c90c85026644289e704e1025632d8307067101be202854c80db14cc60c402f805e2ea438282a100d9012604c82ad05660b0c3bf402f86220c3426d402b87a6110200ac06f005e00ac00a8057009208f4575830b125229cc011818f13e21c74034c35d1799012604a806f005e00ac539830b125227c406b8069154632cc0244069805601bc0178a3b13e200cc53981c7052e226c00a839b03da2e240348b5915d604ac08f87b681af01bc185802f005624a4014803314e6071c0c78023002a0e6c25786af15d60ebc06b8aa30092194c2f88613194d035e037802f005612bc00a839b0d5e2bac0198a73038e0c2c494802303da1b6c2358ad102d2184205bc2b10921025615f801480df0254017801500de02dc05082c4816f025400a806f061600bc05081a7005e025400a805700de08f401180a1031e14041b28aa70e3a2762050c1ed14650256315806f802a0afc017809517160c2c47f801506ca273401482c500de01a43328a76812b005415f8b8b00de0054185802f014224ac04a8069034d0256017830b002a069c49688df073607b45c4854f0db611141f887eb00de12bc13a80e7023e104c27e86771266191c32c81ab0ac20d3c477838311220f2404a40a1802a01bc05b8069073612bc02b83b7071e100c401872917160c2c01784630a0201bc439889102e206f415380a080d30e6c2578057076e0e3c40181ed175201a205bcb8b005e02dc06b8aa502da27ca06bc2f104a607ca05bc02f171602dc57989f300460d940b540b7802a0e6c0f686db005e2e2c05b846b0282114c33786170cc6300a05bcac713ca094c0ad40a18a022a9451180f3052e068c0c787a30ec601943dd406d8cb60c1c152406980d2132424c8c1c805b03f4036402b8432005600a802b005e2e2c539402b802a2e2c185802f132e00bc4948393031e1f2c5bf401b8aae0f1418c8113195e0b2200ac02f003600ac00a885f00de13f44938a7c805718ac00a401b861600bc00d8b8b034e0c2c00d802f1716233400a82b5034232cc15a891b00de00943f5802b1836050c493844a80570e5c25786af11de1a0c0ff84fd077a24ca00dc01b014200bc0cf80a1003600bc1b28951031e008c5d385db0c2600541cb82b503421f2c285401b86ca0284185801b034601f405b83428037006c00a80a1076a12bc5d482b504360e84160802300de133c0c78927026a1de432f86610b76184c30e80cb174e0adc3fe87f9129e252c0048007005600b41fc829701ae048c0e381550366090c5a7413592b60a1c4b2401b86ca028400a830b0036068c03e80b70d8a08f44c0804912ad006e011806f056a063c00d83a50052008c5d385d9166e01d40ff813502b605340e38c0d0b95006e1608957129e252c00d8135029a071c14b846b03fe0efc0ac40a186ca08ac00a802f037e02841d08023056a06842268142837f08ac00a830b005e06fc0d1807d031e1b1411e82f18a022a9a0dfc22b002a0e5c01782b50342063c3e581be845708ac00a40a18392063c0df80a1084508ae1b2818f039206fc235833e837f1c1c3844135847a00641da84af17520e5c5b484d90b32120439583dc803708f400d8019076a12bc5d48397098a15d42b382f107b900561858135002a00bc5c588fe802b04d400a81bf15120d444e841bf826a0054433802f037e29d200ac135002a25341158351805208d61b28664845700bc4b58971100e06fa0edc0290f31005609a802f002a27341d280290042076c3c58a7683b70e4c25786af142a148c2f18b37062a07fc1de84fd14f9005609a81db002a0e841f540158a020d4403788590029) (ReplayFast.packedGroup 6 0x1a606b84f300d106ee06b802f0662096a06bc19109e606ec275802f0d5203dc01d8369141a2c8c5ff837b01ae0d520ddc02f066213cc27582da8333001436e4191969600ba0b4c40302d101ae1ca808100d505f61ec837d080a02e2017c501005d05b614b81170fea17c44c68009000e328c0dc41518376033a06fc0fd17da0df406f41378ade117c0b640b7852e073c64840af82fa02ba017c0b7026e004c486802f0c56244209bc0b7026e0544009862b033104de09b80b7005e004c10c8aa482a3005400984f303b5050e0e787b6816f02dc0a88143016e06440a8c0b7005e18ac0a8801509e624fa0a8c151171624fa0a8c4e1128102de0178137016e05442798395002a133c097816100262bd4085860305ca2df451f82bd111e119c08b80eb052e04ac153879e846b134403a422f8052089607581170f12263205bc137005e0544112822f002613ac58088a5016d08be009822f00262f341ae80290cca13944478afc844b302c143801315ee139457a81ed06ca00b43698a3d0a5629d20a8c219026f08940098151002a00bc11a824f026e13cc4fb41378026008400a83a500520ba41b283a9178613f4332813716062bec2c68bdc849f18ac11ac013002a08d44f98af5049e19fc3ce8b850d9a2b1c59f8a74849f0e94009801515ea178c59b83150cf2304c27b81ff02262bcc3598af8846b0054412801500520be40e88365075219945e184fd1632110c59083d30de60df4364422582a200bc00a8225045313cc10942258c5600542604213802626720e4c01309d62bda0a8c02f0392084c0a8801304490546014801309e608a42758b010dea0542114c0130052267c4ce86f50c4e0ae44b541c9839207ce1b382c50689072601781c90426004c0f98229045f13944fc4229802608a42728afc845300a41b9866483e7004c0f9822589d627e20f9c1f3042600a411a801315f62bf437a871914ed07ce0f9801309ca267a0f9c1f30052004c4cd899d182617cc06582b684270a940098af713e6084c2168af484270a9400989f315ee1c643698a74839300bc279862b039107ae299822483932e2c034c4eb163d00be034802f0392005434f41c9805e01a40e48c5b12290726017806900262e2c486406980d200bc0e48015002613cc55441c980d200bc009819989d62aaa034c02f043201a400a8199070e084a0ccc015187501a60cc806907d50666275898480d30e94150402f80d200bc0c881438026050a0c8c01309d624c20a1c01509e624ba017c069005d02662da85bb18861b2a017c219005d017e1b38142805f02ac275802f00be01ec0e481eb09e60ed420688e50fee0e9422984fd128e0cac0c8879711ee0d7408b82df01e206f4116822f04220264062819912090646229819083d7017c27989448393017c2374191967e2414062c3a5004a0bd2017c05f08de13cc2e280fb128a239427e8947005e164c0e680610bd6178c2e98b35026623dc2038158805f114c1d283b501f6250c0c8811f061e0b840008025182a289c482835d016a023c06283450682093c0a1847106fe00ba0c8c0fb074a250c15d88f680bf005447388d700be07ac1d28393002a13f44a483ed0ae22f3c251819108d6241c5bf81c9004a060432b81ff0451017e00a8453124a0e9446b81cd17de16d432f83bb06ba1b9402f890685772f2c09085e30cee03c402e87d300020aec12c406989d601a2162c367058a2f4a15bc2b70da625aa168c4f316010b0e23c8b6482a3054453d422b83c208aa034c06900f613cc16182d1074a0fac009899f05b72e2c4db42d1874a0fac00a84530052004c4ce836706ca19943ca89b308ba124a161c013057a0b442298013057a00544ac88270b6a197c00a836706ca13f460a8795141e11745054069858613cc16d806908c10b6e009821905790b465c58a0c858b1a9401f848685870e5427982c100260b0c3798a408587004c1ca80150de628fa160c71f0c110af64fc801513ed0a662038298856b0df41254271804a2f9c5f1415186ca1bea025c24d0212012c21b40a9849a0f1c64284ab02a202a4138413182623212159c7bf0f4e01943bd42ad81f2112415642b186020c0c5fd40e1880e0382156c11f0a8e16b2152c01313310a861d189e0853f160414f857a850f004c4f940f181e20fa4001831c84c70e4435d8602833f0e240b484b4809f013c041819f1566004c10c8aa883b718ac554419f8106013c5598013155218ac0cf41a7820202320cfc083009e2acc4c1819f07422ae40d3891503b6277a0d3c083009e2acc009831b1551013e02781a704c318040c541a789e6013c041819f155e276c0d382191545069e19d81a684a70f24121c03b06bd069e08f83a707e2052451840a780462ef2048c497097d013e279804f0106025c0cf897d034e090c2b98391121e029c43b80ab051204fc086835d144a0f0c21083f9023203a41f280910199090e0cf8083012e013c0d38aaf12fa243c41385e3166e304c4ed41a780fe069c0c98aaf12fa2a8c4ed87b90a5228920d9c1df03660fa2027c083012e067c279804e844b14c41ac404f844a013c3158aa2809f25f41c8804f144a117c281404f874e0cec1bc804e844b13cc112423d86c61512112c04f155e25f41f881d1089208aa0fccbcb0bc613ba0f9c01312a107562008107087e))) (q (q (ReplayFast.packedGroup 6 0x18840e3416b80520a241ae862b0902180c1c88601058a0d0c0e186f100f6304c2f980cb0c92188411e81eb0792006431884710066172438780b902aa0e8c0b5851307c906162068015074e10ac0d3863b021611ca09dca310be216ec39980e904ed01163f38a308063209c2f4867b0bce032c2f18b370bd6190413d80f7004200a40f0855b08ce0dc41bb828f172200c41158415027a04ec16580450a32061223cc0f5192d02fe33580bf06ad0cce07a828e846311e41bc41d587aa05fa00cc40d02a60aac12681d5021a04ac117809f0eae1d3c00c85190eb20ccc118448b80b608bc071873089030eac0914335867e0bd40908ad4816702cc28d42cf8a5e0cd2096cc7f059e0ee205bc0b702590e3617a83ef094e073c1c68693097d0a0e14b8052809b0a0c0264253823e0ebc2f8868114621b6412982c488e70e6403c8b7d021e0e1c228c451006510ce27883a2834f1f0c0d383a682ff164c1db84db02fe083c19685350b9d0cd60198581066a11cc219447989ea0aea153c2a500f20d62032c033039e0a9c23c82c300c911e623a830680cb156c14b87c5093601943d744758602008e2ad802288e715542ad835088af115c1af446f89e20d42234c1810fb9119e010855b01210e2e5e585a281b71c6c1c580db11e911961d28171894e05c2231c0e90601118614b803288af157c15e445394620bc2228c33f0442050417a444f844a00ca226c46d0397072c285444b8a860682082c297020911161bf834685330edc14c444180421cca146c28d00c1035e08b80990c1a035a21bc73305d110d65d08178885f17c430e8526885b080c03b442b810218ec152442781da03dc1d2422f822e08ba11ac71904b500161d8820b0b52074400280010469108e59c8b84884309c41c1441d93ba19e2136c113052a03820b8cb710be22632041c26d0105008e2368023031e1672098c0ff026103be07781708107086c0414413857e1bfa00ec3910a05006600c801c803703e400d421d875e09620e9c31703a60872204c2ab022e03ac0348773056508be08f8302838f0c1c110822f070505b60e380eb02d9069e20081a68807166c2f843ff96921c8a005c00b0f19033600580cc87df002c2c543ed8016192a101c00b04050fae005859081c7002c07143e780161b021f2c00b0afd0f8e00588b487c3002c58943df80161fba1eec00b10950f6e00588b687b3002c4544033801600ca1ebc00b10190f3e00589a8878f002c40843c38016269a1e0c00b11550efe00588ac877b002c41743bb801622c21d4c00b117d0e9e00588ce874b002c4af43a3801626aa1d0c00b11810e7e00588ba871f002c4574389801620c21c3c00b12710e0e0058a8286f3002c576437380162c321b5c00b16290da60058ab286cb002c55a435f80162aba1acc00b13450d560058b0686a3002c585434f80162c121a1c00b13490cfe00589368663002c5874329801624ea191c00b16110c760058b168637002c55843158016270a187c00b148d0c360058a48860f002c50b430380162912180c00b14850be60058a4a85eb002c47842f1801628ea176c00b14490ba60058aee85c3002c57542db801624a2168c00b14e50b160058996857b002c57442bb80162a8a15cc00b11390ade0058af0854b002c49a42a1801624f2143c00b121d096e0058a80849f002c52d422980162a1a110c00b1201084e0058a7e83d7002c4b641db80162a120e4c00b12f9070e00588128377002c5004199801627f20cbc00b139d064600589fa82c3002c4154137801627c206ec00b11c103660058952818b002c4ff40a98016280a039c00b13b501b601a870c80d308843da404b872e04da01dc4a7191d00be07f80a8802707bc025400b8026002c034801509fa013a009c02f169613cc0058069002a004c620400b80d2005401784f30076004c4fb89ef00d20054279802f0076002c00989f700da275401286cb0bd616d430b865f1696282c06c8c14807700bc03989ef005e01cc01d836900d219cc1e483b5001601b4279801501ee114c32180dd018a002a06ecb4b152101ce0178191033611cc034801509e6002c0098191005e066c03688a301ba05840e68bef0bd6178c2da85d3166a197c0998bf9147e0d7402c80c316b631dc2ff808f007200dc123837b06fe01ca0c8c4f300d200540098a790016070c036c02f03220da4300878109e600bc034801500760da40f58673076a037427e8b2100da16543714191802600bc03484f3002a180457a40d7822e3182036c3d700d9002e01780dd00d2005406b819100ce13cc4d7881b12b20e940cc83b51696090c4d983c907ae0fc41a7811f0d0e2fa42fc800b175a13f438a81ff1372128c26d859500db065c036419980d20054017819100ce08a20c8c0d7005e01a400a81910336265427989af02c2256407c8213074a2d2c121862313660f2405a811f0c6506460178ad301ae00bc034801506da13cc4d7816112e6256410981c7076a2d2c12189b307922fa460080010c2219746538bf881af18040174069805e180403480d70391019e03c806681af13ac06b84b900d2064400982bc832301a40098191133e114c36980c514f50646009802f099a140455540d789d601a400982d081ab2fbc0cc865680d306ec06b802f032201a437480d509d62c6c546844d0189) (ReplayFast.packedGroup 6 0x17a400b880b0c8212841b581cd003500c6000805f0066003404680f7081a016c0f08bef0bd617a432084a101760004018853310160e82018c00d011a000402f803303c22fbc2f5827b0ab6011410d80ab0062022c2518c69088900c615083a90061011e006805b0002011402f8033011a03dc2068407002a0eac0238387104e0a3c2f581130c8203841dc829506d60c642ab81cd0591011e01a800d00b60004022805f0066023407b840d080e07842ad8bef052617ac2f381130c82032c07083b9052a325c16482a1027a04e401081791746011a022c00100be00cc006808d01ee103402d8015043602ac5a5804506f20ae40f085ff17de0dfc2f585e90116190425082b70177325c13683c4808b0db4021800100be00cc006808d01ee103402d8015043602ac04d83db07c60eec2ff837f011616041b583190aae0114089811b011e030c0708247013a0a5412087b105020b1c3de879b0c7e09f459b80bb0c8a1b9c2fe409b81ee103402d81e10ab62fbc14985eb022619040708295059204f421a405f801a0234000805b0a5201ec10d80ab01a2026c12e826900be0ae2068c52901ee101c1db83ab01360f7c20f8113051d029622a85530d621422046c00d00020054046803301a209241aa82a503c210c42f585e30c822cdc052811314620af41e9880b08dd0296019801506aa0784203805b01c20ee405240d1801a0004046803301ea016c00a821b01562d2c30082bd06aa0f640f085ff00c20a4c1bf85eb0226022c32080e1014b0d4414a8478811b0004006805b0a5201ec04683d9013502362038459020e187a006c21b0156000400a8019081a02340528057072a200c56980c707d6314c379834708d600cc1ca80650172003413b406587ba041415c400d80661034006806505b500362ad840d0756071c0ee80db022e0fdc068838d001a2d8a06dc47505e9031e5698252814b023400a80190786000405282c506ce0f4c1a0837d18fe10ca052c03507560cec00a809f88ca0f0a046c001011a027c08183950531027e0468019002a086c05580010786070c03d8c53013600cc2ad809f01160dfc25b8445033e073c05c85210b65027e1e180330ab603e4047840d0746160418c87450f1e0ac414582d88137023c2038059043602ac36b80ff190a0c24142809b013e04941078b2d059a0b4c0ba8226811b00642068015043602ac000804316960db404785ff018614a45e68247013a0dfc04d803307860f1c1eb81c3058a090429287b10116039c2ad83ab006a0e8c14f8319008a044c08e811b17f60a5414082c70f361ef431f827d166e02ec03a86350bf9022e0ea880a803300540458019011a0d641aa830104a6086408b8033057a28c42f883eb0f0d023600a8001111e11641fd862b07860e945d982c50c3e0eac086844e8117000400c815f06b2007622c801c80330db43008bcd06b100060a4805b002a00041b9801900f60cfc010808b025608bc18180e90e361ccc02e828f05c2178c2f48371097a0d9c3158b350cf60d141a781110cd232ac23581d10e9612fc27a82e305ba15643a7817b0ea5022e0008019067e00541b983bf029202fc1a780f70116044c046803100650236047805b01fe2cfc5fa809f04b60b4c0ef8236811705240008019067e02fc1a788270bc62cdc047801506e60efc33c8a3102461bcc1be8031006603fc3e08c84803300041e0801506e60e3c0a4805b0c02091c1a7846b01ee006411783030f720b840c9868d00fe06040cd81b304b50066123846b0bfe0dfc1bd860106da030c0478529013a00cc3d881790d1a110c06383050a6a022c59e40018292016c00a811f000201ec052812b01e2023407380e901c6036c1878301182618ac2f880190b6a2e14183408d875e1ce409d808c81e3047c1d78015035e0e1c17a81d101e104ee00a810d006604ec1c3830f004207341c5413b875e07e414782f4814b023c05f80a501ce03d407b809f00660a941aa824d1826108c10940a5811e047c1d7808d035e0fc42248387045600cc07f8b3f0136088405a81df0519023614782a48003052402d8601011a0294000842708c502963008015061e0d543dc817306f100063008043023e04ec224840b02e607a42f1860b0cee1b2c0a281471822000413c8559014907a659b8c6d08a504ee08f830107f2196409d85e3057a2e5c5c2868d06be066c109408d8bfe0df4123836d018605240478529011a027401980e70f622d6c01387c9083617c20c2c0e9051d05ce1b6834106f61a9c1214149830a05241ca8bcd15a61bcc1ae815f04a600cc240801503d205cc1708373060600d41124173806600540b9827786f204141874173973e19dc59b8c1302e60b6a129c395025e020429f41e989020e5400a8355057a0d3c1528301006a304c2f980cb0c42084c3a8844e82bf040c3044149830a00541a183c306b20ebc08f83f102be04ac0f483a700f6304c361814883d30d640af8427074a010c22483f1023e0ebc32c83610b86094c33b81470b761044608827917ae145400380a5814a2fa20afc0150786023c0f483a70052304c2f885f3093a032c5cf803301fe2cfc04d81eb016a063c0af41e9802a0f0c2948033173e12741294185802a1804315828909020d740c2816b0c7628cc3e1808103d208bc33c81e5006617cc06581a78052)) (q (ReplayFast.packedGroup 6 0xc8c07b83ab051e044c2038c850066023c072801d0646209c2f484a10bc619342f586410cb6073400d831d08ba09ac1e4823c802f00040268001002e0ba41b6860105fa0c8c1f080f70f720744149830d023e14a40208330802f005c1b682fd000a1082026c5ff06f6062412340178c02013400b819b0762082c25480d5037a07340ca8032809b1f64037404989da0aea00bc05b00fe030c0b285ff19520db41c0801700aa013404e403180ca012402f812100620ec40c2405f80d6017c02480310e320c1a035c065009200c403586d3035e01be002835480d7017c018806b000a1b4c187406b80ca017c024805b178204842f885bb0c3a03bc019810d00f604ac38d40658062019412d80050da60dca032c03100d6012202fc0490062017c032806b82a608d2032c05f00ca00cc59f825a80cb017c05f834f0092008401880fb0796017202fc0bf00be012401883b1023e0ccc0198719167e084a02fc1af009101461f88446809300c40028387067e047c37c86d3044100c60248001004200a402880310f8e0cc2018c04900020144064802100520cc4191862b075e2f04090828905d217cc1ae80cb168a167c01880b5177e122a028c30d00a202fc1914051804200a4056833080930004194404787e60fd4282404584f6199a01cc20b123900c60c781da804f0f84187838307ee0a5c2a08ada803313841e7400d875e03cc12c4003894e0242000c031001a006400a8001004e000c187836906f2045c07483d30c560d5404c860d0de6028c1be8c7f06d5000e27a8019004e00c4006800105da0aec315835f00061bcc5cc8096804f00c40068019002a009c187827306d1009e0188027001a00642af82ed08820a1a018c031001a0054000803906d20de41e9880b09fe0daa01cc0310002003427a82bb07a6202c01c40318032003400a803101ee01143708368808b006401880f70dc2006401880f7075600042038027001a0a1c1478113077200e6278809680630054018803906a900c6018855f003100e600e800080630034000801d06bd009e00c805b001a01fc00a800116960db4300802700620af415d837905e213ec0ec811708ba0fa404280c302ca07c4182803905220152018c0270c02003400c8015000200c43dc830f0abe0bb2018c35506be0c0402281d90dbd009e0008b4b001a00541188019004e03dc3708031004e006407b803507560004203800d002a0da4127802503be1cc408983b9014a025a020c09b006500c600c805b001a0d32013c0010c022d2c00c800d002a115c1aa4019802a003400c8031043208c200cc047001a009c0408015003210341a483ab00622f341ae804103460334157803305861db42ad830f070e0e0c08b80a68083015c000839510060104006806b006601943164047801a009c0408015003210340008059008e01441ca81030876200c01981f70342017c11c823b04aa097c197804880bf0e5402c880304320ae401e4051808e003400a80010786072416283d3101613e41d1404780b200340138081002a00642068001069200c41ca810308761a6c0208803037a039c0fb803d0a660f6c40582ce807b305c05c4031801a072400a84f50785009e0008b4b06da009c5e682c4804f0db45e6803507560cec0138015013e0062013c0011696009c56982c4804f2b4c000800d039201fc37881c3002a0f0c203836d09f2129c14d83a303d6202c1dc83d5024e0142006c00d00b6000400a8031004e00cc071803d081a0444023805f00de0c3c1c38117104e17ac2f185d3166a03ba037c05b081a0444071807b0d7a00cc00a83b703c2156c11b87450b0207f4225837d06fe038202fcb4b06f20bc40f0811707d2021439b4047801a000401880270066016c071803d002a1ee418781e117de0a4c08980d0807b005404581e100c217ac2f185d3166a00f4099805e807b2cdc01e83b70a1a0c0417a845907f6147a01ecb4b0c020af42868300804f00c40068001002a011c07b803d07c60c3c08b87b901320de42f8860d06ce2f4c5a583d30d4a1bcc013838708f60d141be8071104e11ac63f85eb0bc617a41b58207029e2cd433d845505aa19a460f80d7028e0224043855104f208ca01ec001001a00c402380db017600f4089811705e20f4c465808c807b011c10d80ab007a02642f8806f08ba05a42c9832b082e17342b682d7033e05fc17f83d515ce07fc5d782da80df03dc1fb827f0006086c05583a1056e0a841b38827051e314c2f585e306e20d1430b8b3508d619a40e881cb052a12fc114854f00de11da01ec0f7043602ac1ee82f505e2209c1478bd30de617a41b7803d06fe19ec632817f05f102ee07b87b905460bd408980bb104d036e000800d0062011c5a580db05e217fc1be837f00060adc070c6a30259000e1fb80f708aa154c63286d50cee000c59a82d481b700340008031008e03dc1518113070a03463dc80bb8bc62cdc32281ff0d66023627882f8808f0054023808b861e0d54300862b070e11041bc4047808e0114151808b057a1bcc1e9837d18fe11ba045c45907f6043430f405f860218ac1784047843602ac1db8113022e0f74180839108b20fec35c8489087215dc17c83d102c612ea022c0e701d20c041c88564806300340008015080e023402f8033008a011c018838706f2209c5e983d30bd6) (q (ReplayFast.packedGroup 6 0x3c1918205030e1a5c2fb829d057e074c019400f882602840fa803302160004007830d09da0bb2007c0eb001e18ec04286ac80230004006800706aa0f8400885f10c3a313c34a401180220e1c000867107c10046003835500220dcc08f81ad00020f84006815307ce14f2008c007111e0d52006c00d002200141e1800706aa28cc000800d00220f8400283c303ca0102008c011000a004c0e48005000213b41e7401380220014003835903ce012c00d4011807e001c0ab8b53000a0044153801306bd007601c8655069e2d2c15e40138002001c276832280230004003832304160ec401480750be218742dd80430e4e039c3a68301022e0a5c10584a902a1003e08b8001042a0a5c067831f0bea00441b283170402003a008c3b10859003e0e08408801b0034003800503d6223c109400d8706001c109825b0002076c00281eb001e093c10285ad0bea18e43e18307022a0032007c0070426001405081ea801b042c15f8a330c3206f436384d280170d8c1734007802e001c019812f0015001e07c8013001a001c005800100560dcc08f800f070e01e45b680df004d003e003802b06e6112408f800f0762107405a8c2f00560dcc60985f10b761cbc187400d800e003c1d880fd00260c3c0068117052e00a4348400d95a60e1a003c00b09720afc0f684cd090600cc01680e7000e00a400783b104160ffc014800f0762082c03a85f10b761cbc3698306800f003c1d882f507de045c01583f704160cd4003869080170044005802b01be1f5c040400b802200ac006801100020854007800b040a0dcc181822f02560afc0768033038201a2008c4f500150036005800f07620fc42d685f1001a0074008830e803b0034212800f001616b42fa863907620484028804e801b002c00782bf055a00ca005c00f0406004c1b4802b057e0c6c019801d05da002c079800d000e2e9200ec01300560c6c1b4800f01fa00b439381bd1542093a009c4e1001f0124000800f061a004c01a836480270004007830d00260ebc19883ab05d22d2c203802b000a0f3c10d8201038a13e410a8081063a1dbc0ac81ef0066156c18b80f90efa170415940138002003c1868005079e004c00e8331009a0d941008407145e092c0898295085e01da026c001001e0c3401ac001000a0f3c0f280fd04e900760098001001e0c3400283cf084a00d4073801d16fa0df407c8131006500d60098035003a0004007830d000a0f3c07e86ce806b004c000800f061a00141e7801d00f20ca408f84490fe2107200ec001037e0d92009c001000a0f3c007830d0cfa0f82007c001000a0f3c02480c900ae0e7c389800f073a0eac1d782e906622d2c01a8295052e00cc05e824d0ea204240f782ef01020df41758321042e004c00e40358002003c1d7833107560ba45a5832900560f4c1ce8117009203241cf8713000a0f3c3348b6b166a0d9433b81e519560c7422e8035087209ac1be84050b2e1d441548143006500d622e84b907a6015c2068013064a0c440ac837d0ea202ca009c25707a604a4057835a801f00041fb8013066200ac01a832900521cb42f88793001e1a8201ac00100260cc40158b4b05d200d419d8170802700040768049000a0f3c026832900aa0e6c1f082f3173e004c01940558002012400283cf0ea2059c019815b06c9013600080ed009200141e78029066e0874007804d0ea21182026c001000a0f3c1cd8a69094e0f82024c001009a0124186404d802e1f5c0af40498002076c00b8117072a2f3437985ff06ba0ba419483ab069500ae00b802b17990106276836880570d74015804106f2000403683e080830d9c0158b4b070e00041f083b1041600a403a85f70c0a12a4352804108f6101c26a84e90b0e05641b54041805200041f083b1061e1e4c007811716e206c2018c723006500ae00b8001006213340158b8b073e0f7c11f82b88063000410a80170062082c0208033009a1f640248b3b0be2187439184ed049d01265a58048809b02045a980cd03461d82020c2bf002d00c600b800106ca2e2c1748031007f0afc0194031840219142f98649006a0eac0e0831704a2127c2db402b8da6005c00282091716120c0f6839b00ae0004629802d02120bf417d803306ba06741ce802b095201b4178816d05a100ae17481050619005e0028017003300641e1401b8746001400084e9079d00660008005079e2e2c18582c5047e0e9a00bc00500020062002c005002e00c40158c5300360a941ef86eb072e010435c401b800a006c267801700b6008401f807d17160e4c36982fd068e068c066835d090a1dac10f83ec807f00145c5821b0156005c0188c53000a00fc1cb84590a061ae413780418ace0bea01fc02b003608fc15e402b802e010401582f5003612a42f2402b802e010400d83b1041612a413880d50442073459f8032803b0ecc0154005807e001400d8017006218ac00e828906f20c3c1ae851c808b11641fd83910c06187c35c846b01ce04342a7805d006601142f54005800a01bc00d4005803601040028017070d010600d83cb104d00fe002801b8002005c194802100360c3401f83230c5610da01fc00100360c340748117002e0ca401887b9051e0ba41ce8bd307a600fa00dc001002e00c400d81f305d100fe1b3803f06a6121c1a2401b8002005c1948031003a) (ReplayFast.packedGroup 6 0x200c41db8003000a001c063857c800f00dc0008031002a004c00180050c76005c0158021094e0112000c003000a00040198007027e009a003c0010066032400340018002009400f800b002e002401380f500560084254848d081d002600080250016005c07a80370056008400f83ad000600140048013094a0d5c21f8651020202c42a480290e8210a43a34009800600142008001004a002c00b80f5006e007c32881010a921d1c2c48b7b0021001e0008025001600dc00b801f00060014013812b023203a41e64001800200fc0084001802a004c0038017005600045c0801c800300ac0018005002a004c00785eb04f60e4400d8001094e074422f860302aa098c1fe8476800f001c00e80c70066000c00280150026007c3e1802c800f001c001802e800f000c00281e51465000e015803b002a004c0038017104e17ac30b8003089a0072001c009003e00ec00a8013000e005c01588270bc6129c51c8019076a00dc00180410022006c1b381ab05be13d4006832703c608b410881348013001c00b802b104e179c06580370042000c02080110076006c00080090032169c5a28469001900262c9817d02b1001e063800380760054009840d0066156c01180390086000c02b839503ca001c00f83b7089600240138095052e1f12004c39500ae200c00d80010079001e001803b002a004c25380331872086400c400380760054009802b002e008400380e70bde17ac2e980330072129c2ad827b097e11ac2f380cb0082004401a8445003e0bfc0ff81b50012000a021c0430065008e006803b002a13d400940078056001c00e803b006600540118012800f001c023839516f9011e003803b006600e407c80150026156c0208011081a006c000802b002e00dc41380350d7a1d142f585e3003e174c59a83b7016e112c013837d06fe2d44049817e800f00cc07c800700760054009800d0102075c39d869b03f5010e00e803b002a004c011802a808300ec01fc01509e2004a01cc015039e004a018c03b004a00ac0028031002e00e401f8012801f0084218805d03c2003c019403f894a00840224039804a00ec002802b0dea00e41ba801c807700942708013007200ac01d801718f6009201dc00b004900e65c58018806f001c03d403597de2d34608400b89c2004c00586d30039002e27080130736001c00586f306ea0062018c4e100260014050802f84c20012016c141004d00ae003800a8053017435f8716800300041c4402780020c52012c0010375007e0008198803b00040cb401b80021c2a00cc001026d005e00080d8802700040624011800202a2006c00100e5001e000800700e60c2c27a80c4800f0004003830b0189001e00b80010022065c00385eb0026003403080d8802f000400681d101b1001e00085d304f600440cb84a70336003406c81d1000e064400b803303c605bc5ef846b029612fc5aa855303fe1f340544017800209ec00680d903a2001c0c884a70ab61ac425f40078002174c00b83150c8200440cb84a70026066c00680d907121c2c00d826704ca007c00c801d18f206640198297000e06dc23c80d303fe02a4089832d08b6165c189843d16b2106200fc00107f6066400ec001002e0c540088197094e004c0cd800d01b2006463c801f0065006e00085d3002e0c540088197094e004c00680d90036007408683fb0066066400fcc59052e001a00ec0010036043401985d3002e0c54320827b0022065c009800d01b20a5c0038be508f20664054845b04c5006e00085d3002e0c543208011032e004c0cd800d01b2129c00c8c7900660ce414b80070f4a2f9423c80d3033202a422d87ad027a1eac111873c8033066c0a581b908fa118200bc0010022065c00680d907121c2c02c84010202194404784ab052a030401b84a703a2007c0dc40138002003406c83890e1603a407a80f7062a00cc0c8840103c600ba008c001002218040c8401180020db400680d9004a077c07b80630bd617a413d85d30cf60044019855b173e0d040cc837f09c206ec00980a90b5e0ddc6348344802700ec17f401180020aac00680d9094e000423681df004a03dc03185eb04f612fc2ac84e10bd219ec2e9861704360ef40b0814d194a2d540ae8b29031a060c24782f7041a0cf431281a902ee011c122400f800203a409f8314801b0db40008995032e13340628067006601e400680010c7606442ad828300a60c5414a82b517d900362358b2a8017000406e40078c0e0c7c2e985e9034a2ca2002c191000300340008005079e002c0008331111e00040038323001b1384006400b801e002c10d801100860004003801303160c8a007c00f0027002c273800c801700442128007000a002c0b58358801f000400283ce8017001c007835f000e002c1608300801700040038323002204841ca86f3057a11fc005400f801e0b940088c130be6032c08780330732042c5be8043075e003425c8bcd06ba069a008c011084a0034003801715a60a940af810b07320a1c0878b7d08a100460068001084a12e4041400f884a0034000836509c6003425c804e801b001400c800d00220afc0078007002617c430e800100620c8a009c007001e004c26682a5000219c41914013800e003c000832306be004c152801d001e001c1af800108060c8a009c001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20688 : (runProg 6 (evenMask 217) (s20688,get4 s20688 0) p20688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u108 (R u98 (R u74 Z2158 74) 98) 108)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6038,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1151 21),(R (R Z7150 u71 71) u104 104),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u101 Z2311 101),Z3441⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z6484,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1421 91),(R Z7541 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2632,Z3752⟩,⟨⟨(R u74 Z704 74),(R Z6798 u104 104),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1580 91),Z7794,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 (R u52 Z2878 52) 56),Z4310⟩,⟨⟨Z989,Z6977,Z989,Z989⟩,(R u101 Z1893 101),Z3208,(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6106 u71 71),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1239,Z7332,Z1239,Z1239⟩,(R Z2380 u106 106),Z3524⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u106 106),Z6582,(R (R u74 (R Z511 u66 66) 74) u106 106),(R (R u74 (R Z511 u66 66) 74) u106 106)⟩,⟨Z1489,Z7642,Z1489,Z1489⟩,(R u52 Z2667 52),Z3854⟩,⟨⟨Z739,Z6834,Z739,Z739⟩,⟨Z1634,Z7841,Z1634,Z1634⟩,(R u121 Z2977 121),Z4562⟩,⟨⟨(R Z1037 u116 116),Z7008,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u37 Z1960 37),Z3260,Z5066⟩⟩,⟨⟨⟨(R Z139 u71 71),Z6240,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1307,Z7368,Z1307,Z1307⟩,Z2434,Z3603⟩,⟨⟨(R u74 Z605 74),(R Z6628 u104 104),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1512,Z7686,Z1512,Z1512⟩,Z2784,(R Z3982 u8 8)⟩,⟨⟨(R u16 Z793 16),Z6872,(R u16 Z793 16),(R u16 Z793 16)⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R u121 Z3132 121),(R Z4760 u8 8)⟩,⟨⟨(R u21 Z1097 21),(R Z7059 u71 71),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u121 Z2106 121),Z3294,Z5436⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6370 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z7509,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2485 u80 80) u104 104),Z3691⟩,⟨⟨Z668,(R (R Z6740 u71 71) u104 104),Z668,Z668⟩,⟨Z1542,Z7726,Z1542,Z1542⟩,(R u56 (R u52 Z2860 52) 56),Z4146⟩,⟨⟨Z918,Z6926,Z918,Z918⟩,Z1825,Z3186,(R Z4785 u8 8)⟩,⟨⟨Z1115,(R Z7116 u71 71),Z1115,Z1115⟩,(R u108 Z2258 108),Z3359,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6054,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1162 21),(R Z7161 u71 71),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u101 Z2320 101),Z3449⟩,⟨⟨(R u1 Z424 1),Z6491,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1425 91),Z7552,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2644 u116 116),Z3763⟩,⟨⟨(R u74 Z714 74),Z6805,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1591 91),(R Z7806 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2934 121),Z4430⟩,⟨⟨(R u52 Z1002 52),Z6983,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u101 Z1901 101),Z3219,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6134 u71 71),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1249 u120 120),Z7338,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2394,Z3545⟩,⟨⟨(R u91 Z544 91),(R Z6608 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),Z7657,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z6848 u104 104),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,Z1645,(R u57 (R u27 Z3014 27) 57),Z4638⟩,⟨⟨(R Z1041 u116 116),(R Z7014 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u37 Z1970 37),(R u56 Z3269 56),Z5120⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6262 u104 104),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1332 u10 10),(R Z7375 u104 104),(R Z1332 u10 10),(R Z1332 u10 10)⟩,(R u16 Z2439 16),Z3619⟩,⟨⟨Z618,Z6719,Z618,Z618⟩,⟨Z1524,Z7702,Z1524,Z1524⟩,(R Z2802 u120 120),(R Z3994 u8 8)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6883,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,Z1765,(R u121 Z3144 121),(R Z4768 u8 8)⟩,⟨⟨(R u21 Z1101 21),(R Z7065 u71 71),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2170,Z3309,Z5462⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6382,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1389 91),(R Z7514 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2537 u97 97),Z3708⟩,⟨⟨(R u16 Z673 16),(R Z6747 u71 71),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1546,(R Z7770 u104 104),Z1546,Z1546⟩,(R u56 (R u52 Z2864 52) 56),Z4198⟩,⟨⟨(R Z930 u66 66),Z6948,(R Z930 u66 66),(R Z930 u66 66)⟩,(R u98 Z1848 98),Z3195,(R Z4792 u8 8)⟩,⟨⟨Z1135,(R Z7122 u71 71),Z1135,Z1135⟩,(R u108 Z2268 108),Z3376,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6071 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1183,Z7308,Z1183,Z1183⟩,(R Z2351 u38 38),Z3488⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6503 u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1429 91),Z7558,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2657 52),Z3816⟩,⟨⟨(R Z721 u80 80),Z6823,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1598 91),(R Z7811 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2947 57),Z4462⟩,⟨⟨(R u52 Z1008 52),Z6989,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u101 (R u98 Z1936 98) 101),Z3236,(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6140 u71 71) u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7345 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2415,Z3566⟩,⟨⟨(R u91 Z557 91),(R Z6617 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1503,(R Z7662 u104 104),Z1503,Z1503⟩,(R u101 Z2732 101),Z3880⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z6854,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,Z1654,(R u121 (R u91 Z3040 91) 121),Z4682⟩,⟨⟨(R u21 Z1051 21),Z7025,(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u37 Z1974 37),(R u56 Z3275 56),Z5141⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6274,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1355,Z7386,Z1355,Z1355⟩,Z2449,Z3645⟩,⟨⟨(R Z640 u5 5),Z6725,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1529,(R Z7709 u104 104),Z1529,Z1529⟩,(R u56 Z2808 56),(R (R Z4014 u8 8) u106 106)⟩,⟨⟨(R u65 Z859 65),(R Z6892 u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1791,Z3170,(R Z4772 u8 8)⟩,⟨⟨(R u21 Z1105 21),(R Z7089 u71 71),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2197 108),Z3317,Z5656⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6458,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1393 91),Z7521,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u98 Z2577 98),Z3719⟩,⟨⟨Z680,(R Z6771 u104 104),Z680,Z680⟩,⟨(R u27 Z1554 27),(R Z7775 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u56 (R u52 Z2870 52) 56),Z4226⟩,⟨⟨(R u27 Z941 27),Z6954,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1880 37),Z3199,(R Z4800 u8 8)⟩,⟨⟨Z1139,(R (R Z7137 u71 71) u104 104),Z1139,Z1139⟩,(R u37 Z2278 37),Z3384,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z7314,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R Z2376 u106 106),Z3496⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6524,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 Z1461 21),Z7637,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u52 Z2663 52),Z3830⟩,⟨⟨(R u16 Z728 16),Z6828,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1622 16),Z7834,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u57 Z2956 57),Z4530⟩,⟨⟨Z1026,Z7003,Z1026,Z1026⟩,(R u101 Z1940 101),Z3251,(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6158 u71 71),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7352,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2430,Z3575⟩,⟨⟨(R u16 Z582 16),(R Z6622 u104 104),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1507,Z7675,Z1507,Z1507⟩,Z2753,Z3885⟩,⟨⟨(R u16 Z783 16),(R Z6860 u104 104),(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z1658 u80 80),(R u57 Z3106 57),(R Z4751 u8 8)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7035,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u56 Z2028 56),(R u56 Z3281 56),Z5215⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6356,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1380 91),Z7503,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2462 108),Z3668⟩,⟨⟨Z647,Z6730,Z647,Z647⟩,⟨Z1538,Z7720,Z1538,Z1538⟩,(R Z2855 u120 120),(R Z4042 u8 8)⟩,⟨⟨Z906,(R Z6898 u71 71),Z906,Z906⟩,(R Z1815 u97 97),Z3175,(R Z4776 u8 8)⟩,⟨⟨Z1111,(R Z7109 u71 71),Z1111,Z1111⟩,Z2207,Z3351,(R Z5958 u71 71)⟩⟩,⟨⟨⟨Z391,Z6470,Z391,Z391⟩,⟨(R u27 Z1400 27),Z7536,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2589 u116 116),Z3743⟩,⟨⟨(R u16 Z687 16),Z6777,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1566 27),Z7786,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2874 56),Z4270⟩,⟨⟨(R u91 Z970 91),Z6971,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3204,(R Z4811 u8 8)⟩,⟨⟨(R Z1144 u85 85),(R Z7143 u71 71),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u37 Z2291 37),Z3390,(R Z6029 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6040,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1152 21),(R (R Z7151 u71 71) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z2313 101),Z3443⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6486,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1422 91),(R Z7543 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2639,Z3754⟩,⟨⟨Z705,Z6800,Z705,Z705⟩,⟨(R u91 Z1585 91),Z7795,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2879 56),Z4366⟩,⟨⟨(R u52 Z993 52),Z6979,(R u52 Z993 52),(R u52 Z993 52)⟩,(R u101 Z1895 101),Z3209,(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6114 u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1241,Z7334,Z1241,Z1241⟩,(R Z2381 u106 106),Z3525⟩,⟨⟨(R u27 Z518 27),Z6592,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),(R Z7652 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2700,Z3861⟩,⟨⟨Z740,Z6836,Z740,Z740⟩,⟨Z1636,Z7846,Z1636,Z1636⟩,(R u121 Z2979 121),Z4578⟩,⟨⟨(R Z1038 u116 116),(R Z7010 u104 104),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u37 Z1961 37),Z3263,Z5076⟩⟩,⟨⟨⟨Z141,Z6246,Z141,Z141⟩,⟨Z1318,(R Z7371 u104 104),Z1318,Z1318⟩,Z2435,Z3613⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6654,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1513,Z7687,Z1513,Z1513⟩,Z2797,(R Z3983 u8 8)⟩,⟨⟨(R u16 Z796 16),Z6875,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u121 Z3136 121),(R Z4761 u8 8)⟩,⟨⟨(R u21 Z1098 21),(R (R Z7060 u71 71) u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R Z2112 u97 97) u106 106),Z3300,Z5447⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6372 u104 104),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1385 91),Z7510,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2511,Z3694⟩,⟨⟨Z669,(R Z6742 u71 71),Z669,Z669⟩,⟨Z1543,Z7730,Z1543,Z1543⟩,(R u56 Z2861 56),Z4178⟩,⟨⟨Z920,Z6929,Z920,Z920⟩,(R u52 Z1828 52),Z3187,(R Z4787 u8 8)⟩,⟨⟨Z1132,(R Z7117 u71 71),Z1132,Z1132⟩,(R u108 Z2259 108),Z3372,Z5982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6058,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1164 21),(R Z7164 u71 71),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u101 Z2322 101),Z3469⟩,⟨⟨(R Z429 u10 10),Z6498,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1426 91),Z7554,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u56 (R u52 Z2648 52) 56),Z3773⟩,⟨⟨(R u74 Z715 74),Z6818,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1592 91),(R Z7807 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2939 121),Z4442⟩,⟨⟨Z1003,(R Z6984 u104 104),Z1003,Z1003⟩,(R u101 Z1902 101),Z3232,(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6137 u71 71) u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1250 u120 120),Z7340,(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2404,Z3550⟩,⟨⟨(R u91 Z550 91),(R Z6610 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,Z7658,Z1500,Z1500⟩,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z6850,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,Z1647,(R u57 (R u27 Z3015 27) 57),Z4642⟩,⟨⟨(R u21 Z1043 21),(R Z7015 u104 104),(R u21 Z1043 21),(R u21 Z1043 21)⟩,(R u37 Z1971 37),(R u56 Z3272 56),Z5127⟩⟩,⟨⟨⟨Z184,(R Z6264 u104 104),Z184,Z184⟩,⟨(R u74 Z1347 74),(R Z7376 u104 104),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2443,Z3620⟩,⟨⟨Z621,Z6720,Z621,Z621⟩,⟨Z1526,Z7704,Z1526,Z1526⟩,(R Z2803 u120 120),(R Z3998 u8 8)⟩,⟨⟨Z830,(R Z6885 u71 71),Z830,Z830⟩,Z1786,(R u121 Z3149 121),(R Z4769 u8 8)⟩,⟨⟨(R u21 Z1102 21),(R Z7066 u71 71),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2193 u44 44),Z3313,Z5591⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6390,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1390 91),Z7516,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2541,Z3713⟩,⟨⟨(R u16 Z674 16),Z6767,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1547,(R Z7771 u104 104),Z1547,Z1547⟩,(R u56 (R u52 Z2865 52) 56),Z4206⟩,⟨⟨(R Z933 u66 66),Z6950,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u108 Z1853 108),Z3196,(R Z4794 u8 8)⟩,⟨⟨Z1136,(R Z7123 u71 71),Z1136,Z1136⟩,(R u108 (R Z2273 u106 106) 108),Z3378,Z5996⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6072 u104 104),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1195 u71 71) u85 85),Z7309,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R Z2353 u38 38),Z3489⟩,⟨⟨(R u65 Z443 65),(R Z6504 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),Z7564,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u56 (R u52 Z2658 52) 56),Z3817⟩,⟨⟨Z724,Z6824,Z724,Z724⟩,⟨Z1603,(R Z7815 u104 104),Z1603,Z1603⟩,(R u57 Z2949 57),Z4510⟩,⟨⟨Z1016,Z6990,Z1016,Z1016⟩,(R u101 (R u98 Z1937 98) 101),Z3245,(R (R Z4859 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6146 u71 71),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7347,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2418,Z3569⟩,⟨⟨(R u91 Z558 91),(R Z6618 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,(R Z7664 u104 104),Z1504,Z1504⟩,(R u101 Z2734 101),Z3881⟩,⟨⟨(R u16 Z778 16),Z6855,(R u16 Z778 16),(R u16 Z778 16)⟩,(R Z1655 u80 80),(R u121 (R u91 Z3041 91) 121),Z4698⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z7028,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z1995 101),Z3277,Z5146⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6282,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1377 27),Z7389,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u16 Z2450 16),Z3661⟩,⟨⟨(R Z642 u5 5),Z6726,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1531,(R Z7710 u104 104),Z1531,Z1531⟩,(R u56 Z2815 56),(R Z4018 u8 8)⟩,⟨⟨Z883,(R (R Z6893 u71 71) u104 104),Z883,Z883⟩,(R Z1812 u97 97),Z3172,(R Z4773 u8 8)⟩,⟨⟨Z1106,(R Z7090 u71 71),Z1106,Z1106⟩,(R u108 Z2201 108),Z3326,Z5691⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z6460,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1395 27),(R Z7531 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u98 Z2584 98),Z3722⟩,⟨⟨Z681,Z6773,Z681,Z681⟩,⟨(R u27 Z1559 27),Z7782,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 (R u52 Z2871 52) 56),Z4242⟩,⟨⟨(R u27 Z954 27),Z6956,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1882 37),Z3200,(R Z4801 u8 8)⟩,⟨⟨Z1140,(R Z7139 u71 71),Z1140,Z1140⟩,(R u37 Z2281 37),Z3385,Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z7315,Z1201,Z1201⟩,(R Z2377 u106 106),Z3517⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u106 106),(R Z6570 u104 104),(R (R u74 (R Z507 u66 66) 74) u106 106),(R (R u74 (R Z507 u66 66) 74) u106 106)⟩,⟨(R u21 Z1467 21),Z7638,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u56 (R u52 Z2664 52) 56),Z3833⟩,⟨⟨(R u16 Z729 16),Z6830,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1625 16),Z7835,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u121 Z2973 121),Z4542⟩,⟨⟨Z1027,Z7004,Z1027,Z1027⟩,(R u101 Z1941 101),Z3257,Z5010⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6159 u71 71),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7362 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2431,Z3579⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z6624 u104 104),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1509,Z7677,Z1509,Z1509⟩,(R u56 Z2755 56),(R Z3974 u8 8)⟩,⟨⟨(R u16 Z784 16),(R Z6861 u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),(R Z4753 u8 8)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7036,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R (R Z2033 u8 8) u38 38),(R u56 Z3282 56),Z5315⟩⟩,⟨⟨⟨Z247,Z6358,Z247,Z247⟩,⟨(R u91 Z1381 91),(R Z7504 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2464,Z3670⟩,⟨⟨Z648,(R Z6736 u71 71),Z648,Z648⟩,⟨Z1539,Z7722,Z1539,Z1539⟩,(R Z2856 u120 120),(R Z4046 u8 8)⟩,⟨⟨Z907,(R Z6900 u71 71),Z907,Z907⟩,(R Z1817 u97 97),Z3178,(R Z4777 u8 8)⟩,⟨⟨Z1112,(R (R Z7110 u71 71) u104 104),Z1112,Z1112⟩,Z2222,Z3352,(R Z5960 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z6474,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),Z7537,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3746⟩,⟨⟨Z691,Z6794,Z691,Z691⟩,⟨(R u27 Z1570 27),Z7788,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 Z2875 56),Z4286⟩,⟨⟨(R u91 Z971 91),Z6973,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1889 101),Z3205,(R Z4815 u8 8)⟩,⟨⟨(R Z1145 u85 85),(R (R Z7146 u71 71) u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 Z2304 101),Z3403,(R Z6030 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6046,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1158,(R Z7158 u71 71),Z1158,Z1158⟩,(R u101 Z2316 101),Z3446⟩,⟨⟨Z406,Z6489,Z406,Z406⟩,⟨(R u91 Z1423 91),(R Z7544 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2641 u116 116),Z3756⟩,⟨⟨Z706,Z6803,Z706,Z706⟩,⟨(R u91 Z1586 91),(R Z7803 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2929 57),Z4418⟩,⟨⟨(R u52 Z999 52),Z6980,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u101 Z1896 101),Z3210,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6122 u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1244,(R Z7335 u104 104),Z1244,Z1244⟩,Z2382,Z3539⟩,⟨⟨(R u27 Z522 27),Z6596,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),Z7654,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u37 Z2703 37),Z3866⟩,⟨⟨Z763,Z6837,Z763,Z763⟩,Z1641,(R u121 Z2981 121),(R Z4610 u106 106)⟩,⟨⟨(R Z1039 u116 116),(R Z7011 u104 104),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u37 Z1962 37),Z3264,Z5090⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6250,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1330 u10 10),(R Z7372 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2437,Z3614⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z6678,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1515,(R Z7697 u104 104),Z1515,Z1515⟩,(R Z2800 u120 120),(R Z3986 u8 8)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6881,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R u121 Z3137 121),(R Z4766 u8 8)⟩,⟨⟨(R u21 Z1099 21),(R Z7062 u71 71),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R Z2140 u10 10) u44 44),Z3302,Z5452⟩⟩,⟨⟨⟨Z287,Z6378,Z287,Z287⟩,⟨(R u91 Z1387 91),Z7511,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2516 121),Z3696⟩,⟨⟨Z670,(R Z6745 u71 71),Z670,Z670⟩,⟨Z1544,Z7731,Z1544,Z1544⟩,(R u56 Z2862 56),Z4182⟩,⟨⟨Z924,Z6931,Z924,Z924⟩,(R u52 Z1837 52),Z3188,(R Z4788 u8 8)⟩,⟨⟨Z1133,(R Z7119 u71 71),Z1133,Z1133⟩,(R u108 Z2266 108),Z3373,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6069 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1173,(R Z7170 u71 71),Z1173,Z1173⟩,Z2329,Z3470⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6501 u104 104),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1427 91),Z7555,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u56 (R u52 Z2653 52) 56),Z3810⟩,⟨⟨(R u74 Z716 74),Z6820,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1596 91),(R Z7809 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2941 121),Z4446⟩,⟨⟨(R u52 Z1004 52),Z6986,(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R u101 Z1903 101),Z3233,(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6138 u71 71) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1251 u120 120),Z7342,(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2406,Z3563⟩,⟨⟨(R u91 Z554 91),(R Z6611 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,Z7659,Z1501,Z1501⟩,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨⟨(R Z773 u80 80),Z6851,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1650,(R u121 (R u91 Z3029 91) 121),Z4662⟩,⟨⟨(R u21 Z1044 21),Z7022,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1972 37),(R u56 Z3273 56),Z5131⟩⟩,⟨⟨⟨Z185,Z6270,Z185,Z185⟩,⟨(R u74 Z1350 74),Z7383,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u16 Z2444 16),Z3642⟩,⟨⟨Z622,Z6722,Z622,Z622⟩,⟨Z1527,(R Z7706 u104 104),Z1527,Z1527⟩,(R Z2805 u120 120),(R Z4002 u8 8)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6887 u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1787,Z3155,(R Z4770 u8 8)⟩,⟨⟨(R u21 Z1103 21),(R Z7086 u71 71),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R Z2194 u44 44),(R Z3314 u120 120),Z5601⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6396,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1391 91),Z7517,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2554 52),Z3716⟩,⟨⟨(R u16 Z675 16),Z6768,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1548,(R Z7773 u104 104),Z1548,Z1548⟩,(R u56 (R u52 Z2866 52) 56),Z4210⟩,⟨⟨(R Z934 u66 66),(R Z6951 u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u108 (R u98 Z1859 98) 108),Z3197,(R Z4797 u8 8)⟩,⟨⟨Z1137,(R Z7125 u71 71),Z1137,Z1137⟩,(R u108 (R Z2275 u106 106) 108),Z3380,(R Z5998 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6078,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z7311,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,(R Z2354 u38 38),Z3491⟩,⟨⟨(R u65 Z450 65),Z6514,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z7565,Z1447,Z1447⟩,(R u56 (R u52 Z2659 52) 56),Z3823⟩,⟨⟨(R u16 Z725 16),Z6826,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1606,(R Z7816 u104 104),Z1606,Z1606⟩,(R u57 Z2952 57),Z4514⟩,⟨⟨Z1018,Z6991,Z1018,Z1018⟩,(R u101 (R u98 Z1938 98) 101),Z3246,(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6148 u71 71),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7348,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2427,Z3572⟩,⟨⟨Z565,(R Z6619 u104 104),Z565,Z565⟩,⟨Z1505,(R Z7665 u104 104),Z1505,Z1505⟩,(R u101 Z2738 101),Z3882⟩,⟨⟨(R u16 Z780 16),(R Z6857 u104 104),(R u16 Z780 16),(R u16 Z780 16)⟩,(R Z1656 u80 80),(R u108 Z3097 108),Z4722⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7029,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1996 101),(R u56 Z3278 56),Z5208⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6284,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1378 91),Z7395,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u16 Z2451 16),Z3663⟩,⟨⟨(R Z643 u5 5),Z6728,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1533,(R Z7711 u104 104),Z1533,Z1533⟩,Z2832,(R Z4022 u8 8)⟩,⟨⟨Z904,(R Z6895 u71 71),Z904,Z904⟩,(R Z1813 u97 97),Z3173,(R Z4774 u8 8)⟩,⟨⟨Z1107,(R Z7092 u71 71),Z1107,Z1107⟩,(R u108 Z2203 108),Z3331,Z5736⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z6462 u104 104),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),Z7533,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u98 Z2586 98),Z3724⟩,⟨⟨(R u16 Z685 16),Z6774,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1560 27),Z7784,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 (R u52 Z2872 52) 56),Z4246⟩,⟨⟨(R u91 Z964 91),Z6957,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1883 37),Z3201,(R Z4802 u8 8)⟩,⟨⟨Z1141,(R Z7140 u71 71),Z1141,Z1141⟩,(R u37 Z2284 37),Z3386,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1222 u8 8),Z7317,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R Z2378 u106 106),Z3519⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z6572 u104 104),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨Z1470,Z7640,Z1470,Z1470⟩,(R u56 (R u52 Z2665 52) 56),Z3835⟩,⟨⟨(R u16 Z732 16),(R Z6831 u104 104),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1626 16),Z7836,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u121 Z2974 121),Z4546⟩,⟨⟨Z1029,Z7006,Z1029,Z1029⟩,Z1958,Z3258,Z5059⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6162 u71 71),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7364,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2432,Z3591⟩,⟨⟨(R u74 Z593 74),(R Z6626 u104 104),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1510,Z7679,Z1510,Z1510⟩,(R u56 Z2768 56),(R Z3978 u8 8)⟩,⟨⟨(R u16 Z787 16),(R Z6862 u104 104),(R u16 Z787 16),(R u16 Z787 16)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),(R Z4756 u8 8)⟩,⟨⟨Z1095,(R Z7054 u71 71),Z1095,Z1095⟩,(R u57 Z2067 57),(R u56 Z3284 56),Z5371⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6366,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z7506,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2467 108),Z3689⟩,⟨⟨Z665,(R Z6737 u71 71),Z665,Z665⟩,⟨Z1540,Z7724,Z1540,Z1540⟩,(R Z2857 u120 120),Z4078⟩,⟨⟨Z908,Z6920,Z908,Z908⟩,Z1818,Z3180,(R Z4783 u8 8)⟩,⟨⟨Z1113,(R Z7113 u71 71),Z1113,Z1113⟩,(R u108 Z2254 108),Z3353,Z5966⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),Z6482,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1402 27),Z7538,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2597 52),Z3749⟩,⟨⟨(R u74 Z702 74),Z6795,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1571 27),Z7789,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 (R u52 Z2876 52) 56),Z4302⟩,⟨⟨(R u91 Z977 91),(R Z6974 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1891 101),Z3206,(R Z4824 u8 8)⟩,⟨⟨(R Z1146 u85 85),(R (R Z7147 u71 71) u104 104),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u101 Z2307 101),Z3432,(R Z6031 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6048,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1160 21),(R Z7160 u71 71),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u101 Z2317 101),Z3447⟩,⟨⟨(R u1 Z417 1),Z6490,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1424 91),(R Z7545 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2642 u116 116),Z3757⟩,⟨⟨Z707,Z6804,Z707,Z707⟩,⟨(R u91 Z1590 91),(R Z7805 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2931 121),Z4426⟩,⟨⟨Z1001,Z6981,Z1001,Z1001⟩,(R u101 Z1897 101),Z3211,(R Z4838 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z6125 u71 71),Z88,Z88⟩,⟨Z1248,Z7337,Z1248,Z1248⟩,Z2389,Z3540⟩,⟨⟨(R u91 Z541 91),(R Z6606 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1498 u85 85),Z7655,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨⟨Z766,Z6838,Z766,Z766⟩,Z1643,(R u57 (R u27 Z3012 27) 57),Z4622⟩,⟨⟨(R Z1040 u116 116),(R Z7013 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z1969 37),Z3268,Z5104⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6258,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1331 u10 10),(R Z7374 u104 104),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2438,Z3615⟩,⟨⟨(R u108 Z611 108),(R Z6713 u71 71),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1523,Z7699,Z1523,Z1523⟩,(R Z2801 u120 120),(R Z3990 u8 8)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6882,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R u121 Z3138 121),(R Z4767 u8 8)⟩,⟨⟨(R u21 Z1100 21),(R Z7063 u71 71),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R (R Z2141 u10 10) u34 34) u44 44),Z3306,Z5457⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6380,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1388 91),Z7513,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2529 121),Z3707⟩,⟨⟨Z671,(R Z6746 u71 71),Z671,Z671⟩,⟨Z1545,Z7732,Z1545,Z1545⟩,(R u56 Z2863 56),Z4194⟩,⟨⟨Z927,Z6947,Z927,Z927⟩,(R u108 (R u98 Z1846 98) 108),Z3192,(R Z4789 u8 8)⟩,⟨⟨Z1134,(R (R Z7120 u71 71) u104 104),Z1134,Z1134⟩,(R u108 Z2267 108),Z3375,Z5986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6070 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R Z7171 u71 71),Z1181,Z1181⟩,Z2342,Z3472⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6502 u104 104),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1428 91),Z7556,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u56 (R u52 Z2654 52) 56),Z3811⟩,⟨⟨Z717,(R Z6821 u104 104),Z717,Z717⟩,⟨(R u91 Z1597 91),(R Z7810 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2945 121),Z4450⟩,⟨⟨(R u52 Z1005 52),Z6987,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u101 (R Z1904 u97 97) 101),Z3234,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6139 u71 71) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1253 u120 120),Z7344,(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2414,Z3564⟩,⟨⟨(R u91 Z555 91),(R Z6612 u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1502,(R Z7661 u104 104),Z1502,Z1502⟩,(R u101 Z2729 101),Z3879⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z6853,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,(R Z1653 u80 80),(R u121 (R u91 Z3038 91) 121),Z4670⟩,⟨⟨(R u21 Z1046 21),Z7024,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1973 37),Z3274,Z5136⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6272,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u74 Z1353 74),Z7385,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u16 Z2445 16),Z3644⟩,⟨⟨(R Z639 u5 5),(R Z6723 u104 104),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1528,(R Z7707 u104 104),Z1528,Z1528⟩,Z2806,(R Z4006 u8 8)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6890 u71 71),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1788,Z3158,(R Z4771 u8 8)⟩,⟨⟨(R u21 Z1104 21),(R (R Z7087 u71 71) u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2195 u44 44),(R Z3315 u120 120),Z5636⟩⟩,⟨⟨⟨Z317,Z6450,Z317,Z317⟩,⟨(R u91 Z1392 91),Z7519,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u98 Z2573 98),Z3718⟩,⟨⟨Z679,Z6770,Z679,Z679⟩,⟨Z1551,(R Z7774 u104 104),Z1551,Z1551⟩,(R u56 Z2868 56),Z4214⟩,⟨⟨(R Z935 u66 66),Z6953,(R Z935 u66 66),(R Z935 u66 66)⟩,(R u37 Z1879 37),Z3198,(R Z4799 u8 8)⟩,⟨⟨Z1138,(R Z7127 u71 71),Z1138,Z1138⟩,Z2276,Z3382,(R Z6000 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z7312 u104 104),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2371,Z3495⟩,⟨⟨(R u74 Z497 74),Z6522,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1455 21),Z7634,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u56 (R u52 Z2660 52) 56),Z3824⟩,⟨⟨(R u16 Z726 16),Z6827,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1620 16),(R Z7817 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u57 Z2953 57),Z4526⟩,⟨⟨Z1021,(R Z7001 u104 104),Z1021,Z1021⟩,(R u101 Z1939 101),Z3247,(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6150 u71 71),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7350,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2429,Z3574⟩,⟨⟨(R u16 Z570 16),(R Z6620 u104 104),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1506,(R Z7666 u104 104),Z1506,Z1506⟩,(R u101 Z2740 101),Z3883⟩,⟨⟨(R u16 Z781 16),(R Z6858 u104 104),(R u16 Z781 16),(R u16 Z781 16)⟩,(R Z1657 u80 80),(R Z3100 u116 116),Z4726⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7034,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1998 101),Z3280,Z5210⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6286,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1379 91),Z7501,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u16 Z2455 16),Z3666⟩,⟨⟨(R Z644 u5 5),Z6729,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1536,Z7718,Z1536,Z1536⟩,(R Z2853 u120 120),(R Z4038 u8 8)⟩,⟨⟨Z905,(R Z6896 u71 71),Z905,Z905⟩,(R Z1814 u97 97),Z3174,(R (R Z4775 u8 8) u106 106)⟩,⟨⟨Z1110,(R Z7107 u71 71),Z1110,Z1110⟩,(R u108 Z2205 108),Z3341,Z5954⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z6464 u104 104),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z7534,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u98 Z2587 98),Z3742⟩,⟨⟨(R u16 Z686 16),Z6776,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1564 27),Z7785,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u56 Z2873 56),Z4250⟩,⟨⟨(R u91 Z967 91),Z6958,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1885 37),Z3203,(R Z4806 u8 8)⟩,⟨⟨(R Z1143 u85 85),(R Z7142 u71 71),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u37 Z2285 37),Z3388,Z6020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z6105 u71 71),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1232,Z7318,Z1232,Z1232⟩,Z2379,Z3522⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z6578,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1483,Z7641,Z1483,Z1483⟩,(R u56 (R u52 Z2666 52) 56),Z3839⟩,⟨⟨(R u16 Z733 16),Z6833,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1628,Z7840,Z1628,Z1628⟩,(R u121 Z2976 121),Z4550⟩,⟨⟨Z1032,Z7007,Z1032,Z1032⟩,(R u37 Z1959 37),Z3259,Z5061⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6238,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7367,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2433,Z3598⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z6627 u104 104),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1511,Z7681,Z1511,Z1511⟩,(R Z2778 u38 38),(R Z3979 u8 8)⟩,⟨⟨(R u16 Z790 16),Z6871,(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R u57 Z3123 57),(R Z4757 u8 8)⟩,⟨⟨(R u21 Z1096 21),(R Z7056 u71 71),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u57 Z2076 57),Z3293,Z5420⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6368,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z7507,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2473 108),Z3690⟩,⟨⟨Z666,(R Z6739 u71 71),Z666,Z666⟩,⟨Z1541,Z7725,Z1541,Z1541⟩,Z2858,Z4110⟩,⟨⟨Z909,(R Z6924 u104 104),Z909,Z909⟩,(R u52 Z1824 52),Z3181,(R Z4784 u8 8)⟩,⟨⟨Z1114,(R Z7115 u71 71),Z1114,Z1114⟩,(R u108 Z2256 108),Z3355,Z5968⟩⟩,⟨⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z6483,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1404 27),(R Z7540 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2600 52),Z3750⟩,⟨⟨(R u74 Z703 74),Z6797,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1572 27),Z7790,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u56 (R u52 Z2877 52) 56),Z4306⟩,⟨⟨(R u91 Z980 91),Z6976,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1892 101),Z3207,(R Z4826 u8 8)⟩,⟨⟨Z1148,(R (R Z7149 u71 71) u104 104),Z1148,Z1148⟩,(R u101 Z2310 101),Z3433,(R Z6032 u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20688 ok20688)
