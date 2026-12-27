import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s41790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 8191048001141289992206) (lf 57349)) (node (lf 14966579351) (lf 954870334929666092) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021045) (lf 864776896805077020) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693667) (lf 882786898811584532) (lf 7315693667) (lf 7315693667))) (node (node (lf 7305658333200028598407) (lf 3424567) (lf 8117459186528457113620) (lf 7305658333200028598407)) (node (lf 6912548903) (lf 1035944475614822484) (lf 6912548903) (lf 6912548903)) (node (lf 125907571875973) (lf 7822257249148155150376) (lf 125907571875973) (lf 125907571875973)) (node (lf 68726792478765) (lf 107759387836467) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1812127763) (lf 3178857) (lf 8781650068370359042084) (lf 1812127763)) (node (lf 12819226767) (lf 1026913083681701928) (lf 12819226767) (lf 12819226767)) (node (lf 14698602707) (lf 8855464075059188760628) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8191020976244990836744) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 878304192119652376) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 9150287705672744402968) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 882803942382665736) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719069) (lf 7305577262904345001996) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335429) (lf 3260685) (lf 846754802519474190) (lf 1335429)) (node (lf 10537345169) (lf 1080971124630487086) (lf 10537345169) (lf 10537345169)) (node (lf 9298023808194401632412) (lf 8855464061865049227292) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134155788124324) (lf 1112496870435356698) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 110512261177481) (lf 3440961) (lf 8117306067439661121562) (lf 110512261177481)) (node (lf 335909) (lf 138551552344160) (lf 335909) (lf 335909)) (node (lf 963880284776317062) (lf 9298059825442386935848) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110621361578709332567834670) (lf 1153057307581481030) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 8191345264005464424508) (lf 83418980732527781374738436)) (node (lf 1369155863667130412) (lf 1116987275252531244) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14295916741) (lf 1026926274868412480) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 8117306057544056471560) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952629915) (lf 900827138327379996) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 1080947480969609240) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 1112519958971924488) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358985951) (lf 7305649320498383061004) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 8781641049076476379150) (lf 4630618117)) (node (lf 1368227) (lf 878307492936286266) (lf 1368227) (lf 1368227)) (node (lf 12819325103) (lf 6862999530218191224862) (lf 12819325103) (lf 12819325103)) (node (lf 8121098343) (lf 990890335318802468) (lf 8121098343) (lf 8121098343))) (node (node (lf 95117487743109) (lf 3375433) (lf 9445615755937240875034) (lf 95117487743109)) (node (lf 15772000419) (lf 1144052856904466556) (lf 15772000419) (lf 15772000419)) (node (lf 13490495625) (lf 9298194933431208296488) (lf 13490495625) (lf 13490495625)) (node (lf 7584211053) (lf 140746079174707) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 990899677409542212) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 1080966174814896186) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 8781532959386884407304) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361549) (lf 900827138461597726) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 8412471988117571960860) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 98415686811660) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 882782500026875916) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7231862348601457147924) (lf 1006706695)) (node (lf 99517413531813) (lf 1080971125838446656) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 8412490009113151242280) (lf 565315) (lf 565315)) (node (lf 13282160192310947151912) (lf 1071960072789655603) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 86871083442310) (lf 3490135) (lf 846766897147379748) (lf 86871083442310)) (node (lf 59927477723173) (lf 774706006990356510) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302181903) (lf 837765194645454894) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 5682236760618164142088) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 107214867136570) (lf 1071965570348187718) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 1135024763506229334) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 135805658841139) (lf 16711852233) (lf 16711852233)) (node (lf 9372081034554964132026) (lf 9445804897225986129928) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572181645) (lf 954870334661230632) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 7379481341585722294300) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144036915530088606) (lf 990890333842407438) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304359002353) (lf 1152998479011610636) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548869) (lf 3326211) (lf 6936714440123032567822) (lf 548869)) (node (lf 87421577519247) (lf 1035935128222482476) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 8412616103305648078876) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852630117) (lf 135799619026964) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205143286557491204) (lf 3359035) (lf 8191345242015231868948) (lf 9740205143286557491204)) (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 1026930679425286276) (lf 9297996775047603634216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792429613) (lf 1071964470836232243) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403111059) (lf 3195245) (lf 9445804912619148918820) (lf 10403111059)) (node (lf 131404458745999) (lf 1134999474738790440) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 8412670162993851039802) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 6051225685288554807304) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 756688306724732952) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 990866690986631176) (lf 16846151899) (lf 16846151899)) (node (lf 1153060609606975708) (lf 8781316788803793485836) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597575) (lf 3211535) (lf 8117450176030667472910) (lf 1597575)) (node (lf 864778000343957648) (lf 878304193998700596) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4362592303) (lf 9150620974244193681436) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 990890334647713818) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7231970438291049119770) (lf 7379454313395251101828)) (node (lf 335881) (lf 1117018065000661092) (lf 335881) (lf 335881)) (node (lf 4899528773) (lf 9371900844932887904296) (lf 4899528773) (lf 4899528773)) (node (lf 132507192090855) (lf 1071977664975962163) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 3539315) (lf 999902478617788476) (lf 99516071190675)) (node (lf 434227) (lf 1026916382216585262) (lf 434227) (lf 434227)) (node (lf 117112149942421) (lf 1144019866924875840) (lf 117112149942421) (lf 117112149942421)) (node (lf 991351) (lf 9445471630853560107016) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 7084261378811794538524) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 1112467182681440268) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140204578824415) (lf 8781388846397831544844) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9463472261) (lf 3244315) (lf 9445732842930482954254) (lf 9463472261)) (node (lf 29140078370853) (lf 1026927929907249210) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 837756398552432670) (lf 17114325167) (lf 17114325167)) (node (lf 8121016361) (lf 135800692768804) (lf 8121016361) (lf 8121016361))) (node (node (lf 85771571798148) (lf 3244363) (lf 9445624763136495632410) (lf 85771571798148)) (node (lf 128654538801314) (lf 774704907478728732) (lf 128654538801314) (lf 128654538801314)) (node (lf 745551) (lf 9372080988917983051816) (lf 745551) (lf 745551)) (node (lf 8657969263) (lf 5460866824533992112136) (lf 8657969263) (lf 8657969263))) (node (node (lf 2080579607) (lf 3383707) (lf 8781650085962545086532) (lf 2080579607)) (node (lf 103915996881045) (lf 105562780729408) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 9371972926716181774420) (lf 14430134471) (lf 14430134471)) (node (lf 8389615723) (lf 891787500258377736) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386186389) (lf 1026927928028200990) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 9297915703657241051164) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451415) (lf 1071955127001006092) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023611969) (lf 8191246158425383026700) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3178801) (lf 7231970434992514236436) (lf 1543626759)) (node (lf 99517413499013) (lf 954873085252239432) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9371720700947792756776) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1153024870713393212) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3244381) (lf 8191237164420267802660) (lf 79724190736521)) (node (lf 11611185293) (lf 86871083057182) (lf 11611185293) (lf 11611185293)) (node (lf 16174882961) (lf 7379535397975390371892) (lf 16174882961) (lf 16174882961)) (node (lf 2056439) (lf 7305550239107557474312) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 13087408224) (lf 8781650099156684619868) (lf 31337759285257)) (node (lf 1515671) (lf 138548129792096) (lf 1515671) (lf 1515671)) (node (lf 136353804878024) (lf 1112466082901360648) (lf 136353804878024) (lf 136353804878024)) (node (lf 70926889492541) (lf 6936615359831718608908) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1302559) (lf 1026913080728420363) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 8412526031313100505116) (lf 68723570810909) (lf 68723570810909)) (node (lf 193522637217886) (lf 999877190588547086) (lf 193522637217886) (lf 193522637217886)) (node (lf 141304358904001) (lf 7231790287708884205582) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 8191093037137563779086) (lf 155659)) (node (lf 122608365592719) (lf 1144021519279570988) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 8412670146501176623132) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 1112519959777230868) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9740205152083657170948) (lf 3522875) (lf 999880488385232916) (lf 9740205152083657170948)) (node (lf 15503515811) (lf 1080981571400237142) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 864783493874843688) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788191944845590572) (lf 1153029268759904324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944596496403) (lf 3342701) (lf 882808888305942588) (lf 15944596496403)) (node (lf 4362461225) (lf 864785696119324716) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045637) (lf 8855401027962940342330) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 8117261021547782684680) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957988797898440714) (lf 1080971123154092056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 7822257240352062128152) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 999897532694511624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 7305604284502109274124) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 873787397950718084) (lf 3326223) (lf 9445615749340171108366) (lf 873787397950718084)) (node (lf 105563720712336) (lf 963877534721294388) (lf 105563720712336) (lf 105563720712336)) (node (lf 8523341883) (lf 9372062967922403770396) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 135800021680154) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 3293509) (lf 846761399589240858) (lf 106507)) (node (lf 101166412513444) (lf 1117019164512288870) (lf 101166412513444) (lf 101166412513444)) (node (lf 1477220814650114056) (lf 1134999473396383784) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203907735727) (lf 135804585082974) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 3424633) (lf 1153024867290677308) (lf 99516071190661)) (node (lf 1482931) (lf 954862086713409588) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 1080973869248675912) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 8191201120230085984264) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 51129237069837) (lf 51129237069837)) (node (lf 67624059232283) (lf 9371657643955939688476) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053717661) (lf 1112496869495832588) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099733975230) (lf 8117414146134136815628) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 6051225691885624573972) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 1135014320964337722) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575997) (lf 9297996769550045495326) (lf 8657575997) (lf 8657575997)) (node (lf 7584129065) (lf 1153057305299779620) (lf 7584129065) (lf 7584129065))) (node (node (lf 1171471) (lf 3342675) (lf 9445723842328297963546) (lf 1171471)) (node (lf 1417261) (lf 900805697045331996) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 963864884700430380) (lf 876635) (lf 876635)) (node (lf 1056881) (lf 7231754255613330292744) (lf 1056881) (lf 1056881))) (node (node (lf 10268893331) (lf 3539327) (lf 9445804930211334963268) (lf 10268893331)) (node (lf 6936804533563976614036) (lf 109960827240520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 1144039658134208608) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599019) (lf 990866692060708872) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 1144021518340046878) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 7379472334386467536924) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 1112473779885522958) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889525345) (lf 8191345237617185357836) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 8781496937186935144468) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 1035937872303685643) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 7084360464600666636328) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 891820486345408580) (lf 8255299691) (lf 8255299691))) (node (node (lf 9731956873) (lf 3277151) (lf 8117459195324550135844) (lf 9731956873)) (node (lf 1433647) (lf 1144001176435408926) (lf 1433647) (lf 1433647)) (node (lf 1966224) (lf 8412553066105004310580) (lf 1966224) (lf 1966224)) (node (lf 2056403) (lf 8781289765007005958152) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 136352529252472) (lf 1071978764487721054) (lf 10268893333)) (node (lf 1466519) (lf 1135032460087623780) (lf 1466519) (lf 1466519)) (node (lf 136353670561944) (lf 1112470480947937288) (lf 136353670561944) (lf 136353670561944)) (node (lf 114852675792889672658419772) (lf 8190993956846249820172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882882575) (lf 1116999921246863400) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714816837451367415836) (lf 8412553052910864777244) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778806307) (lf 78073312411662) (lf 6778806307) (lf 6778806307)) (node (lf 141303956250817) (lf 666610817424326670) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 7231970431693979353102) (lf 548899)) (node (lf 12953313437) (lf 963877534318641198) (lf 12953313437) (lf 12953313437)) (node (lf 139100905906333) (lf 1026906483659112476) (lf 139100905906333) (lf 139100905906333)) (node (lf 134155788370084) (lf 1112479278249050138) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 92918464454789) (lf 3326269) (lf 1153002877058121748) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 125357412614240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 900812290893873192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897071) (lf 135802974470214) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190542357) (lf 3285391) (lf 8191246184813662093372) (lf 46731190542357)) (node (lf 7583834153) (lf 94567664451628) (lf 7583834153) (lf 7583834153)) (node (lf 12544308438262509879364) (lf 9150620990736868098106) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114357) (lf 9445426594857286320136) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073901723) (lf 878288799225069596) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 9150422813661565763608) (lf 12416622761) (lf 12416622761)) (node (lf 51133398294557) (lf 74774777528328) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138711704186634747966) (lf 8781343810401557757964) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 8781541969884674048014) (lf 2483101701)) (node (lf 10699552943005363372067) (lf 1080971125033140276) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575611) (lf 9371702681051725103134) (lf 12953575611) (lf 12953575611)) (node (lf 7584145509) (lf 846775147242684452) (lf 7584145509) (lf 7584145509))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 8117450182627737239578) (lf 1206980094170578948)) (node (lf 11745468579) (lf 1135039060579942512) (lf 11745468579) (lf 11745468579)) (node (lf 1646791) (lf 9150611973642008690728) (lf 1646791) (lf 1646791)) (node (lf 1080995317913796782) (lf 130849266565171) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 3187075) (lf 891820485607211076) (lf 117110136283269)) (node (lf 1482805) (lf 900822189719748666) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9150611991234194735176) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 878297595452440606) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819341499) (lf 7084306414808068325404) (lf 12819341499) (lf 12819341499)) (node (lf 1135028616763703452) (lf 1112510063635562508) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023841401) (lf 9445579719443640451084) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 8117261028144852451348) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 6641602578033813061672) (lf 12953559225) (lf 12953559225)) (node (lf 8121098281) (lf 999902483382517820) (lf 8121098281) (lf 8121098281))) (node (node (lf 81605370723245044522893318) (lf 3539285) (lf 1153006175593005082) (lf 81605370723245044522893318)) (node (lf 4094009357) (lf 1116978479159509020) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 1144008871808598060) (lf 1925339) (lf 1925339)) (node (lf 958547) (lf 630578721870413832) (lf 958547) (lf 958547))) (node (node (lf 10671546515) (lf 107213659177000) (lf 9445723866517553774662) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 1117009265485086804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 1144052852273938528) (lf 14430150809) (lf 14430150809)) (node (lf 17114816731) (lf 8781650052977196253192) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861581) (lf 878307491728326696) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860077) (lf 9150359765465805717532) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943790294) (lf 882803942785318926) (lf 139652943790294) (lf 139652943790294)) (node (lf 70926621089857) (lf 999876090338721804) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 8191237155624174780436) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 1135017070347386952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 8855247895680004816936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925347) (lf 999906875724562483) (lf 1925347) (lf 1925347))) (node (node (lf 1187981) (lf 3440993) (lf 990882085223497764) (lf 1187981)) (node (lf 7449600047) (lf 864783497096069160) (lf 7449600047) (lf 7449600047)) (node (lf 102157552558725185994768402) (lf 7822284277342989189172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1728691) (lf 6936642379230459625480) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 878288798956634136) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 1144052853481914492) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 1112479277041090568) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792886373586534460) (lf 5682263784414951669772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10671579279) (lf 878300894926897196) (lf 10671579279) (lf 10671579279)) (node (lf 106115557187741) (lf 9297996768450533867548) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 1153057303823384590) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124345024) (lf 6936669404126758780942) (lf 1157564759124345024) (lf 1157564759124345024)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 693632415188598798) (lf 90117)) (node (lf 12819095695) (lf 963877534184423468) (lf 12819095695) (lf 12819095695)) (node (lf 103916399599773) (lf 8412580074508629049372) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778806341) (lf 1112496870032703508) (lf 6778806341) (lf 6778806341))) (node (node (lf 1122313) (lf 3473719) (lf 891794097328144404) (lf 1122313)) (node (lf 6912532515) (lf 1080980471888609364) (lf 6912532515) (lf 6912532515)) (node (lf 125908377182341) (lf 7896044225443127574568) (lf 125908377182341) (lf 125908377182341)) (node (lf 68727060930661) (lf 107764152893508) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3211625) (lf 9445732855025110859812) (lf 10134659219)) (node (lf 16040583343) (lf 1035920282936459304) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 9372026952319524274228) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 666607518889443336) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253513) (lf 878307490654584856) (lf 1253513) (lf 1253513)) (node (lf 4362543157) (lf 6862900447727854010392) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 882780301741817864) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719037) (lf 8117234002149041668108) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597573) (lf 3293453) (lf 8781496933888400261134) (lf 1597573)) (node (lf 12953297049) (lf 1116999921649516590) (lf 12953297049) (lf 12953297049)) (node (lf 9298010295745849426076) (lf 9150611967044938924060) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 891811142845382682) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 3506497) (lf 738675008532152346) (lf 110512261243017)) (node (lf 2751766537) (lf 139651063988320) (lf 2751766537) (lf 2751766537)) (node (lf 1035937878814244998) (lf 954855486422417448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110620845065368920025317422) (lf 1112511168515915868) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 990895279363031100) (lf 83418980840614172431630340)) (node (lf 1369155863667130408) (lf 1135001673762045996) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14295916693) (lf 1080969471202164800) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 8191093033839028895752) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983818403986) (lf 954870333855924252) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 6198817663272125448220) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 1153019920025387016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358887647) (lf 8117306059743079727116) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 9445723835731228196878) (lf 2483200005)) (node (lf 1859747) (lf 900827140340645946) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 8855247890182446678046) (lf 12819325087) (lf 12819325087)) (node (lf 7584145481) (lf 999897534573559844) (lf 7584145481) (lf 7584145481))) (node (node (lf 95118293082253) (lf 3539273) (lf 8117459189826991996954) (lf 95118293082253)) (node (lf 15772115117) (lf 702645114417414168) (lf 15772115117) (lf 15772115117)) (node (lf 13490495625) (lf 9298239969427482083368) (lf 13490495625) (lf 13490495625)) (node (lf 70926084202605) (lf 140746079264876) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 8781641078763290329156) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 1116994971833925690) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 1026937269984690260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 9445615746041636225032) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861595) (lf 954870333990141982) (lf 12684861595) (lf 12684861595)) (node (lf 16845856923) (lf 8486258964412544385052) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 76973800783884) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 8781532961585907662860) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 8117306064141126238228) (lf 1543577607)) (node (lf 95119098552453) (lf 1116999922857476160) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 8855211866882985787432) (lf 581699) (lf 581699)) (node (lf 13282196226605658472488) (lf 1071960077420576828) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 95667176464518) (lf 3539287) (lf 9445579732637779984420) (lf 95667176464518)) (node (lf 59926403915789) (lf 837756401773658142) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 8412553062806469427246) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 6051171642093026263048) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 107215269789760) (lf 1153030364848816198) (lf 7895918115861830975622)) (node (lf 1515699) (lf 1144031962760986710) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 630578718045208584) (lf 14295834777) (lf 14295834777)) (node (lf 2072701) (lf 5460875833932270125068) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 963877533915988008) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 6862999529118679597084) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 1112510063769780238) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002305) (lf 5682263785514463297550) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 7231862345302922264590) (lf 155655)) (node (lf 105014032031887) (lf 1080971124496269356) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 8486403079600620503068) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693637) (lf 1071938082557026324) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205152082650513412) (lf 3391803) (lf 990873289130475540) (lf 9740205152082650513412)) (node (lf 11342766215) (lf 117660831187030) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 9371783751342576058408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788193594314408036) (lf 1071964475467087940) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161240211) (lf 3244397) (lf 7305793462074738245692) (lf 14161240211)) (node (lf 1071961176664227982) (lf 783720902826508332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 8486457139288823463994) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 6936669400828223897608) (lf 8389566517) (lf 8389566517))) (node (node (lf 85231410240267290920763402) (lf 107212585041944) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 9371702677753190219800) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 990890333439754248) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609606975676) (lf 9445399575458545303564) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1335443) (lf 3244303) (lf 8191237152325639897102) (lf 1335443)) (node (lf 86871888822416) (lf 878307492533633076) (lf 86871888822416) (lf 86871888822416)) (node (lf 4362592287) (lf 9150666010240467468316) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526567) (lf 990876588403556378) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 7305757414586021543962) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 1135032463510175844) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 963862685677174824) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735787) (lf 1071977669606621276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670547) (lf 3252619) (lf 8781650081564498575420) (lf 117108525670547)) (node (lf 483379) (lf 1035923581471342638) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 9371972915721065496640) (lf 14832804037) (lf 14832804037)) (node (lf 1040503) (lf 7231970428395444469768) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025429) (lf 1035935127148740636) (lf 33537051025429) (lf 33537051025429)) (node (lf 9150449853405299277976) (lf 7895918118056491204636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766869) (lf 806234502648332300) (lf 139103053766869) (lf 139103053766869)) (node (lf 140203773386943) (lf 9445471633052583362572) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000343173) (lf 3277083) (lf 1071934784022609934) (lf 10000343173)) (node (lf 55528357437477) (lf 1035935129162006586) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 8486340030305348829214) (lf 17114325151) (lf 17114325151)) (node (lf 6912811049) (lf 1071946878650048548) (lf 6912811049) (lf 6912811049))) (node (node (lf 94567664820356) (lf 3260747) (lf 8191345245313766752282) (lf 94567664820356)) (node (lf 128655344124076) (lf 783712106733486108) (lf 128655344124076) (lf 128655344124076)) (node (lf 876623) (lf 7084360466799689891884) (lf 876623) (lf 876623)) (node (lf 8657969261) (lf 5682227753418909384712) (lf 8657969261) (lf 8657969261))) (node (node (lf 1677910023) (lf 3408255) (lf 9445732872617296904260) (lf 1677910023)) (node (lf 134702859460773) (lf 1135012668878323776) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 9372026969911710318676) (lf 14967038151) (lf 14967038151)) (node (lf 8389615675) (lf 8781541966586139164680) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 1035935127282958366) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 9371702679952213475356) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451359) (lf 1112519959240359948) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590897) (lf 891789699281633292) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 8117414150532183326740) (lf 2617368583)) (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8412499016312405999656) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 1153057306910392380) (lf 7315742819) (lf 7315742819))) (node (node (lf 9731956877) (lf 3277149) (lf 882795694166409252) (lf 9731956877)) (node (lf 12684992653) (lf 1026907586123563038) (lf 12684992653) (lf 12684992653)) (node (lf 1966280) (lf 7822257255745224917044) (lf 1966280) (lf 1966280)) (node (lf 2023651) (lf 8117206978352254140424) (lf 2023651) (lf 2023651))) (node (node (lf 1261038683667218452) (lf 125357412974692) (lf 9445732885811436437596) (lf 1261038683667218452)) (node (lf 2023609) (lf 139647641436256) (lf 2023609) (lf 2023609)) (node (lf 117661972889752) (lf 806222407751811080) (lf 117661972889752) (lf 117661972889752)) (node (lf 70926889361469) (lf 7231763265011608305676) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 17044242358287) (lf 1026927928699289640) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570745373) (lf 9150395794262824747036) (lf 68723570745373) (lf 68723570745373)) (node (lf 193522637217884) (lf 1112511163281424398) (lf 193522637217884) (lf 193522637217884)) (node (lf 141304224751857) (lf 7305577264003856629774) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 286731) (lf 3211529) (lf 738668411462385678) (lf 286731)) (node (lf 8191210140077751713934) (lf 878300895061114926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103915996946589) (lf 8855392004271011168284) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 1153019920830693396) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 92919001325703) (lf 3178813) (lf 8781650059574266019860) (lf 92919001325703)) (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768226848834) (lf 9298023796645367906344) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314358828) (lf 1153057307447263300) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 46730922074131) (lf 3162479) (lf 8781532987974186729532) (lf 46730922074131)) (node (lf 7583686697) (lf 900814493138354220) (lf 7583686697) (lf 7583686697)) (node (lf 51132995510293) (lf 1035930175722487866) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 8191047997842755108872) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957989897410068490) (lf 1116999920173121560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 7896044216647034552344) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1112511162878771208) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 8117261023746805940236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3178773) (lf 8117459183229922230286) (lf 1089541)) (node (lf 105563586494608) (lf 107214464090164) (lf 105563586494608) (lf 105563586494608)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 1108012517094375590) (lf 1071941381091909658) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 122891) (lf 3342661) (lf 8781496940485470027802) (lf 122891)) (node (lf 92919873962120) (lf 1135033563021803622) (lf 92919873962120) (lf 92919873962120)) (node (lf 13490512069) (lf 1144006672785342504) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 1071978764487606323) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136316053) (lf 3449251) (lf 9445804925813288452156) (lf 117110136316053)) (node (lf 1532083) (lf 1026919680751468596) (lf 1532083) (lf 1532083)) (node (lf 14295802005) (lf 1135017065582428232) (lf 14295802005) (lf 14295802005)) (node (lf 2089207) (lf 846751503984590856) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 6346436651858344083484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138553297944788) (lf 891811141905858572) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445881518900173848766) (lf 8191201122429109239820) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 6936669407425293664276) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 1144021520219095098) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664705601592) (lf 8855337962174994251806) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121000009) (lf 882808893070671932) (lf 8121000009) (lf 8121000009))) (node (node (lf 9961593097067773902854) (lf 3375445) (lf 999883786920116250) (lf 9961593097067773902854)) (node (lf 4094009381) (lf 954848892573876252) (lf 4094009381) (lf 4094009381)) (node (lf 12175328519692063621130) (lf 9371909854331165917228) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 17248952559) (lf 7305541231908302716936) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671562903) (lf 107212585435160) (lf 8191345269503022563398) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 1026930675867746376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1144046255204073568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8781641045777941495816) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312397) (lf 774711499381112872) (lf 10537312397) (lf 10537312397)) (node (lf 33539064504349) (lf 7822194192156302082076) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245099679) (lf 738668407637180430) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889525313) (lf 990868891083964428) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 9445579723841686962196) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 1035937878545055816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 7379508369780556333096) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943843) (lf 1112497972765573188) (lf 16040943843) (lf 16040943843))) (node (node (lf 1187983) (lf 3318163) (lf 891802893421166628) (lf 1187983)) (node (lf 3154436111) (lf 774711504548495400) (lf 3154436111) (lf 3154436111)) (node (lf 16107765904) (lf 8486340042399976734772) (lf 16107765904) (lf 16107765904)) (node (lf 2056371) (lf 9445372551661757775880) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 138551552508028) (lf 1153043558988349534) (lf 10268893321)) (node (lf 1564839) (lf 1144039659342381156) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 806229004821676040) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 639588120148426764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960982613777399830) (lf 1135014319756378152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 95509714830349899516968988) (lf 8486340029205837201436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913024035) (lf 135799216373774) (lf 6913024035) (lf 6913024035)) (node (lf 1157564759124410608) (lf 8781316789903305113614) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 7305757407988951777294) (lf 77978150488493595035746308)) (node (lf 10671562897) (lf 107214061436974) (lf 10671562897) (lf 10671562897)) (node (lf 7084401006900703232156) (lf 1080949679992864796) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 125909249589412) (lf 882790193923776538) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 110510650499205) (lf 3350935) (lf 6936714446720102334490) (lf 110510650499205)) (node (lf 1384489) (lf 126456924258400) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 8412616109902717845544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574767) (lf 1071965570347876403) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 3309935) (lf 891816087560699964) (lf 46732801155093)) (node (lf 1369129474180087848) (lf 1026915282704957484) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12544308438262509879316) (lf 9372026955618059157562) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549861) (lf 6936714436824497684488) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868947) (lf 878297595318222876) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 9297996766251510611992) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 135798813720584) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634616894) (lf 9445426597056309575692) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 9445624756539425865742) (lf 4630585349)) (node (lf 11208532131) (lf 1116999922052169780) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 8121016421) (lf 882803944261713956) (lf 8121016421) (lf 8121016421))) (node (node (lf 1206988890263601156) (lf 3260743) (lf 8191237158922709663770) (lf 1206988890263601156)) (node (lf 12550791341) (lf 1144046259834699888) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 9298185926231953539112) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788374702) (lf 130853897093228) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 8781541999571487998020) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 963872584503050298) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 8855473093253559795784) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515448) (lf 8117450172732132589576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 878300893987373086) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107355) (lf 7379454319987958022172) (lf 12685107355) (lf 12685107355)) (node (lf 138553297895580) (lf 999897532962947084) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023841377) (lf 7305793435686459179020) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221798021) (lf 3457315) (lf 693635713723482132) (lf 13221798021)) (node (lf 88255274414894044227608580) (lf 107215269396544) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248559293) (lf 7379472340983537303592) (lf 17248559293) (lf 17248559293)) (node (lf 7583899689) (lf 1112511166368432188) (lf 7583899689) (lf 7583899689))) (node (node (lf 87420906365063) (lf 3359063) (lf 7231970443788607258660) (lf 87420906365063)) (node (lf 7315365933) (lf 1134992877669023772) (lf 7315365933) (lf 7315365933)) (node (lf 15705260226) (lf 7896017207143898185774) (lf 15705260226) (lf 15705260226)) (node (lf 1007699) (lf 8781280757807751200776) (lf 1007699) (lf 1007699))) (node (node (lf 14429642899) (lf 107213927612460) (lf 999907976175927366) (lf 14429642899)) (node (lf 516153) (lf 1135023663994601556) (lf 516153) (lf 516153)) (node (lf 16711868617) (lf 9150621013826612281444) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 9445732839631948070920) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345229) (lf 900812289282998283) (lf 14832345229) (lf 14832345229)) (node (lf 68723570860061) (lf 9297933718055750565916) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610177982622) (lf 882783600276701198) (lf 122610177982622) (lf 122610177982622)) (node (lf 70926620958785) (lf 8781650055176219508748) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3522869) (lf 882786898073387028) (lf 13355835527)) (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9297969753449839362088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056427) (lf 999906881429028932) (lf 2056427) (lf 2056427))) (node (node (lf 1187977) (lf 3490145) (lf 8781641061171104284708) (lf 1187977)) (node (lf 7449468943) (lf 900812294115098664) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 7896071253637961613364) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 7231790284410349322248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253525) (lf 878294296514854936) (lf 1253525) (lf 1253525)) (node (lf 2023591) (lf 6198808653873847435288) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 846775145363636232) (lf 8255168603) (lf 8255168603)) (node (lf 141304224768221) (lf 6051198665889813790732) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12819095707) (lf 878304193461829676) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472891) (lf 7379562406379015110684) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 806234503185203220) (lf 15504007331) (lf 15504007331)) (node (lf 1157564758855909568) (lf 7231817309306648477710) (lf 1157564758855909568) (lf 1157564758855909568)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8781343811501069385742) (lf 155653)) (node (lf 14966579343) (lf 107213927219244) (lf 14966579343) (lf 14966579343)) (node (lf 139100906021037) (lf 9150449837458353291292) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806309) (lf 891811142442729492) (lf 6778806309) (lf 6778806309))) (node (node (lf 40134926082057) (lf 3506487) (lf 8781541973183208931348) (lf 40134926082057)) (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276696404162) (lf 837761896110571560) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129722662957) (lf 107760126361668) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10403094675) (lf 3309929) (lf 1071946878650515492) (lf 10403094675)) (node (lf 16040452239) (lf 1080956279210246184) (lf 16040452239) (lf 16040452239)) (node (lf 14698569875) (lf 8412616119798322495546) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 8781316786604770230280) (lf 8121131061) (lf 8121131061))) (node (node (lf 1515673) (lf 900827138058944536) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 6346436649659320827928) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 1112496869227397128) (lf 14832853147) (lf 14832853147)) (node (lf 141304224522429) (lf 8191020978444014092300) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1204359) (lf 3326221) (lf 9445579720543152078862) (lf 1204359)) (node (lf 12953297041) (lf 1135014320159031342) (lf 12953297041) (lf 12953297041)) (node (lf 9298023808193998979228) (lf 9298185919634883772444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913024071) (lf 1112497969947000858) (lf 6913024071) (lf 6913024071))) (node (node (lf 6198790635083801870468) (lf 3522881) (lf 8781388854094412939290) (lf 6198790635083801870468)) (node (lf 3825541129) (lf 1035953271707844708) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575395639430) (lf 8412670153098246389800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332567638062) (lf 120958292426844) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371454885892) (lf 3424627) (lf 8781641074365243818044) (lf 83418980840616371454885892)) (node (lf 1369155863667114024) (lf 1144008873016803372) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 121510330785989) (lf 1116998268757999680) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 738665112927502344) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983952621714) (lf 963877533110681628) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 6641539521041959993372) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 1153057303420731400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358887615) (lf 8191093036038052151308) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630683653) (lf 3162395) (lf 999877189850349582) (lf 4630683653)) (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 7379535385880762466334) (lf 17114325179) (lf 17114325179)) (node (lf 7584145449) (lf 1112511164757819428) (lf 7584145449) (lf 7584145449))) (node (node (lf 95118293049477) (lf 3162443) (lf 8191246166121964421146) (lf 95118293049477)) (node (lf 15772115119) (lf 810731505474502680) (lf 15772115119) (lf 15772115119)) (node (lf 1646729) (lf 9298275998224501112872) (lf 1646729) (lf 1646729)) (node (lf 7584211053) (lf 140754065293420) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957885309060) (lf 3539325) (lf 9445723865418042146884) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 1135009370343440442) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 1080980466318442580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 8117459179931387346952) (lf 2056315) (lf 2056315))) (node (node (lf 14832345243) (lf 963877533244899358) (lf 14832345243) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 8855193845887406506012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 135799082156044) (lf 69825498701903) (lf 69825498701903)) (node (lf 70927023743073) (lf 9445615748240659480588) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 738671709997269012) (lf 2617319431)) (node (lf 125905692598437) (lf 1135014321366990912) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 9150359772062875484200) (lf 680003) (lf 680003)) (node (lf 13282196226605524254760) (lf 1071960073394044988) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 95668115996815) (lf 3178845) (lf 7305793448880598712356) (lf 95668115996815)) (node (lf 59927477723149) (lf 900806796556959774) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989263) (lf 9150422825756193669166) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 6936615357632695353352) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 116561319952468) (lf 9445804931310846591046) (lf 1253401)) (node (lf 1564857) (lf 125353990062176) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 806221308240166920) (lf 16711852185) (lf 16711852185)) (node (lf 68727732019293) (lf 5682236762817187397644) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730829) (lf 92365419733032) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 7084360458003596869660) (lf 68723839311901) (lf 68723839311901)) (node (lf 193520556818524) (lf 999877188910473230) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304358969585) (lf 6051198666989325418510) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 7305649321597894688782) (lf 286727)) (node (lf 122606218076303) (lf 1116999921515298860) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 8855337961075482624028) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693605) (lf 1071955127537877012) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869319544422404) (lf 3440955) (lf 8781641052375011262484) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 1026938375871692886) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276495052932) (lf 7822284270745919422504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429734148749317144620) (lf 1071964471440556100) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 8117450201319434911804) (lf 7748434236364146507923)) (node (lf 3154485289) (lf 810742500590780460) (lf 3154485289) (lf 3154485289)) (node (lf 51132995624981) (lf 8855392020763685584954) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852564565) (lf 7231817306008113594376) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590831888008332066826) (lf 1026927927625547800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 6862999526919656341528) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 990866692798906376) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606779068) (lf 6936669403027247153164) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597587) (lf 3260687) (lf 882783599538503694) (lf 1597587)) (node (lf 105563720745112) (lf 900827139937992756) (lf 105563720745112) (lf 105563720745112)) (node (lf 8523358271) (lf 9298239962830412316700) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 1112510064575086618) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767399558) (lf 3227973) (lf 8117414153830718210074) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 1144039662764933220) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528713) (lf 1026913080728879144) (lf 4899528713) (lf 4899528713)) (node (lf 140203907735783) (lf 1112519964609069148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 3375481) (lf 9445732868219250393148) (lf 99516339658901)) (node (lf 417827) (lf 837768496401563700) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 9372026958916594040896) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 7305757404690416893960) (lf 974951) (lf 974951))) (node (node (lf 51129237069845) (lf 1080971123422527516) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 711654509474201628) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 846775145632071692) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445881521099734106334) (lf 7231970430594467725324) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3293467) (lf 1152999578523238414) (lf 11074084997)) (node (lf 55528894308389) (lf 1080971125435793466) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 8855274911780210950174) (lf 1581121) (lf 1581121)) (node (lf 8121098341) (lf 1071955128611618852) (lf 8121098341) (lf 8121098341))) (node (node (lf 94568470151309) (lf 3293515) (lf 990876587665358874) (lf 94568470151309)) (node (lf 128655344107682) (lf 810733704497758236) (lf 128655344107682) (lf 128655344107682)) (node (lf 647179) (lf 8412526040109193527340) (lf 647179) (lf 647179)) (node (lf 925805) (lf 6051162634893771505672) (lf 925805) (lf 925805))) (node (node (lf 5838675991) (lf 3441023) (lf 1071964470836559940) (lf 5838675991)) (node (lf 134702859460757) (lf 1144019868133081152) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 1080989262411497568) (lf 14967038103) (lf 14967038103)) (node (lf 8523833403) (lf 9445624753240890982408) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186381) (lf 1116999920575774750) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 6420241642551826022428) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 1153057303689166860) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590881) (lf 8781541968785162420236) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 8191201126827155750932) (lf 4764852231)) (node (lf 125905692565637) (lf 109964249792584) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 8486285992607378423848) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 891820483057057843) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731956877) (lf 3293533) (lf 8781532974780047196196) (lf 9731956877)) (node (lf 103915460010125) (lf 1116979578671136798) (lf 103915460010125) (lf 103915460010125)) (node (lf 1638544) (lf 7896044232040197341236) (lf 1638544) (lf 1638544)) (node (lf 2023603) (lf 8190993954647226564616) (lf 2023603) (lf 2023603))) (node (node (lf 10330428896601853558792) (lf 126456924602470) (lf 1071977664976093276) (lf 10330428896601853558792)) (node (lf 1564851) (lf 1035953268285292644) (lf 1564851) (lf 1564851)) (node (lf 136353804877976) (lf 1112467182413004808) (lf 136353804877976) (lf 136353804877976)) (node (lf 68727329366109) (lf 7305550241306580729868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915343) (lf 1035935127954047016) (lf 52228882915343) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 7379535384781250838556) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1859683) (lf 78072573747214) (lf 1859683) (lf 1859683)) (node (lf 141304224751809) (lf 8117234003248553295886) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 8781388847497343172622) (lf 286739)) (node (lf 10671595673) (lf 900827139535339566) (lf 10671595673) (lf 10671595673)) (node (lf 139100905971885) (lf 963856088607408156) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705543946405) (lf 1153057304226037780) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 110511187370119) (lf 3277117) (lf 9445732846229017837588) (lf 110511187370119)) (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9371810772940340330536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 999907980940656710) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 3211631) (lf 9445615774628938547260) (lf 46732801122323)) (node (lf 4362444841) (lf 954857688666898476) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045589) (lf 1080966172667281466) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 693629116653715464) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008792731) (lf 1135014318682636312) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 837753100017549336) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 74774038863880) (lf 68725987057755) (lf 68725987057755)) (node (lf 70927023726687) (lf 8191048000041778364428) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 872488965) (lf 3195157) (lf 8191246159524894654478) (lf 872488965)) (node (lf 1335331) (lf 1026927929504596020) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 6862945487022662680606) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720617126) (lf 1071941381696372762) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 3162439) (lf 9445579727140221845530) (lf 221195)) (node (lf 101166412513416) (lf 1144040762276560998) (lf 101166412513416) (lf 101166412513416)) (node (lf 13490512069) (lf 8486529186987256873000) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452463) (lf 1071978765091717214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 3506553) (lf 8117459212916736180292) (lf 117108525670533)) (node (lf 1466531) (lf 1116991673299042356) (lf 1466531) (lf 1466531)) (node (lf 16443416725) (lf 1144024264971386952) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 8781496930589865377800) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 878294296917508126) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 6641584557038233780252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510666338460) (lf 1112497969007476748) (lf 121510666338460) (lf 121510666338460)) (node (lf 9408965512754617893054) (lf 846753703007846412) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 7231817312605183361044) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575613) (lf 9150539910550412492830) (lf 12953575613) (lf 12953575613)) (node (lf 8120999977) (lf 1112496872717058108) (lf 8120999977) (lf 8120999977))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 8781650062872800903194) (lf 9961593105863866925062)) (node (lf 3020201997) (lf 85771571429404) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 1026915279752134700) (lf 1794243) (lf 1794243)) (node (lf 17181843694) (lf 8117197971152999383048) (lf 17181843694) (lf 17181843694))) (node (node (lf 10268893319) (lf 107212853870620) (lf 990900776921169990) (lf 10268893319)) (node (lf 9002857885867424759956) (lf 1135017066924834888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150857) (lf 1135043453861691488) (lf 14430150857) (lf 14430150857)) (node (lf 16980598971) (lf 9445723832432693313544) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 878296496611885096) (lf 12684861589) (lf 12684861589)) (node (lf 68723570860085) (lf 774704904257503260) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 806234502782550030) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889394241) (lf 8781641047976964751372) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 7305793440084505690132) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 1080973874818842696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910847266882) (lf 810740298346299432) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16846282987) (lf 990899676335603763) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731940489) (lf 3375457) (lf 8781541981979301953572) (lf 9731940489)) (node (lf 7449468967) (lf 810740301567524904) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150422829054728552500) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 5682263782215928414216) (lf 1859795) (lf 1859795))) (node (node (lf 1253527) (lf 139651064135806) (lf 9445804944504986124382) (lf 1253527)) (node (lf 1564823) (lf 1117019161089736806) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 1112473779482869768) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672121417788) (lf 8781289767206029213708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551960982613777367054) (lf 1144006672785104936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557187765) (lf 8855274910680699322396) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 1071955127135223822) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 9445399576558056931342) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 8117414147233648443406) (lf 1106053)) (node (lf 12953313433) (lf 1026927929101942830) (lf 12953313433) (lf 12953313433)) (node (lf 9298023808194401697964) (lf 1116978477548699676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099004218327990436) (lf 882803943590625306) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 92919001325701) (lf 3375425) (lf 7231862351899992031258) (lf 92919001325701)) (node (lf 2751782921) (lf 131954482479200) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 8486403086197690269736) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 1071965574978715718) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 3342703) (lf 8781541995173441486908) (lf 46732801187861)) (node (lf 11216124835161132335144) (lf 1035922481959714860) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12544308434414017740820) (lf 9298276008120105762874) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 7231862342004387381256) (lf 16980549845) (lf 16980549845))) (node (node (lf 837756402579759250) (lf 878300893853155356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 7822284261949826400280) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1071931485487259656) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711701987074490430) (lf 6936714439023520940044) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 8191345238716696985614) (lf 1409392645)) (node (lf 1351843) (lf 1135014320561684532) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 774706003769131038) (lf 12953575583) (lf 12953575583)) (node (lf 6913040457) (lf 1112496871106445348) (lf 6913040457) (lf 6913040457))) (node (node (lf 1206988891270258698) (lf 3293511) (lf 882790196608270362) (lf 1206988891270258698)) (node (lf 15772016813) (lf 1135043458626453624) (lf 15772016813) (lf 15772016813)) (node (lf 13490512009) (lf 9371972902526925963304) (lf 13490512009) (lf 13490512009)) (node (lf 1144045712696983726) (lf 130849870561388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 9445624786226239815748) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 102264245846074) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9150620998433449492552) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018101) (lf 8191237149027105013768) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478164998020038606868) (lf 878304192522305566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16845873339) (lf 7822176177757792567324) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 1112511163147206668) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 8117450174931155845132) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 8781343814799604269076) (lf 7231862348606289805445)) (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248559289) (lf 7822194198753371848744) (lf 17248559289) (lf 17248559289)) (node (lf 8120770601) (lf 103366106382396) (lf 8120770601) (lf 8120770601))) (node (node (lf 96217938927759) (lf 3408215) (lf 7305757420083579682852) (lf 96217938927759)) (node (lf 7315234829) (lf 1144000076923781148) (lf 7315234829) (lf 7315234829)) (node (lf 6375989319) (lf 810743596881182766) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 9445363544462503018504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 107214061830190) (lf 8781650087062056714310) (lf 10671546503)) (node (lf 466967) (lf 117657408634966) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 9298240002412830916708) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 1071931485487726600) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832607389) (lf 900812289283219496) (lf 14832607389) (lf 14832607389)) (node (lf 35738221977645) (lf 9371720694350722990108) (lf 35738221977645) (lf 35738221977645)) (node (lf 139652943790238) (lf 1112496869630050318) (lf 139652943790238) (lf 139652943790238)) (node (lf 70926084087873) (lf 9445732841830971326476) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 8781532965983954173972) (lf 13355901063)) (node (lf 2751782947) (lf 116561319559252) (lf 2751782947) (lf 2751782947)) (node (lf 11953940565910645915652) (lf 9371756729744811786280) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478821) (lf 999906877402497092) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 3514795) (lf 9445723847825856102436) (lf 1204243)) (node (lf 11745419407) (lf 963862688898400296) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 8412580087702768582708) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 7305577260705321746440) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 878297595049787416) (lf 10268876937) (lf 10268876937)) (node (lf 2023575) (lf 6862891440528599253016) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 1112492471180820488) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768189) (lf 6936642381429482881036) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14966579355) (lf 878307491996762156) (lf 14966579355) (lf 14966579355)) (node (lf 103916399665325) (lf 7822284264148849655836) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 882786895388893204) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157563659344281792) (lf 7305604285601620901902) (lf 1157563659344281792) (lf 1157563659344281792)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 9445426598155821203470) (lf 286725)) (node (lf 14966841503) (lf 1026927928967725100) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021021) (lf 9371810766343270563868) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520133) (lf 98416223682580) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740061028098481635332) (lf 3522871) (lf 9445624759837960749076) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 954873085387358340) (lf 8412553059507934543912) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68727060930605) (lf 135802840252484) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3178861) (lf 1153011673151143972) (lf 14161191059)) (node (lf 131403384938639) (lf 1116985076229275688) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 7896161328929044070458) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 9445399573259522048008) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 6862945483724127797272) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 891811141637423112) (lf 14967070931) (lf 14967070931)) (node (lf 139104664395965) (lf 666609717912698892) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335431) (lf 3162383) (lf 7305793436785970806798) (lf 1335431)) (node (lf 12953264273) (lf 1144021519413788718) (lf 12953264273) (lf 12953264273)) (node (lf 4362592315) (lf 8855473069064303984668) (lf 4362592315) (lf 4362592315)) (node (lf 7449927751) (lf 990876586591281178) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 9445471640749164757018) (lf 7379382255801213173892)) (node (lf 466985) (lf 1080989267981631588) (lf 466985) (lf 466985)) (node (lf 1646665) (lf 9298113868637915480104) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332299202606) (lf 135804450865244) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980840616371656237060) (lf 3473779) (lf 9445723861019995635772) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 900815592649981998) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 1135012667535917120) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040562678857908) (lf 8781388844198808289288) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 107212853477404) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 6862900449926877265948) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 806222408020246540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358756543) (lf 738667311950757900) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630814725) (lf 3195163) (lf 8781650056275731136526) (lf 4630814725)) (node (lf 55528088969251) (lf 107214866743354) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 7822257243650597011486) (lf 12819226783) (lf 12819226783)) (node (lf 8121016393) (lf 98417297424420) (lf 8121016393) (lf 8121016393))) (node (node (lf 774704907479523460) (lf 3195211) (lf 891797395863027738) (lf 774704907479523460)) (node (lf 102266259734690) (lf 756690508969213980) (lf 102266259734690) (lf 102266259734690)) (node (lf 647235) (lf 9372062974519473537064) (lf 647235) (lf 647235)) (node (lf 925807) (lf 5239505895649074839560) (lf 925807) (lf 925807))) (node (node (lf 1237015) (lf 3359103) (lf 999906876664299588) (lf 1237015)) (node (lf 101716973625493) (lf 1144016569598197818) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 9298185950421209350228) (lf 14967038163) (lf 14967038163)) (node (lf 8523849851) (lf 8191246156226359771144) (lf 8523849851) (lf 8523849851))) (node (node (lf 86322065875085) (lf 107212987695134) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 9150341751067296202780) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 1071933684510515212) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743041) (lf 8117459182130410602508) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 8781388850795878055956) (lf 4764803079)) (node (lf 125906229469349) (lf 1144021520621748288) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 9297933724652820332584) (lf 811075) (lf 811075)) (node (lf 1925227) (lf 1112519962461585468) (lf 1925227) (lf 1925227))) (node (node (lf 95668115988614) (lf 3195229) (lf 8117450188125295378468) (lf 95668115988614)) (node (lf 12684992677) (lf 963857191340261406) (lf 12684992677) (lf 12684992677)) (node (lf 7449731087) (lf 900815589428756526) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 7231763262812585050120) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 117660831580246) (lf 999920070803832924) (lf 13745439023113)) (node (lf 1515687) (lf 136349106503776) (lf 1515687) (lf 1515687)) (node (lf 16711753881) (lf 630578722608611336) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492573) (lf 6051171644292049518604) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117414155484147122316) (lf 107213658783784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810925) (lf 810733701276532764) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337444088922204) (lf 999897533097164814) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358969537) (lf 6936642382528994508814) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 8117306060842591354894) (lf 548871)) (node (lf 122606218043535) (lf 1135014320024813612) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 9150485866255372320796) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778560549) (lf 1071938083161489428) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083657170950) (lf 3506491) (lf 9445723839029763080212) (lf 9740205152083657170950)) (node (lf 11745419427) (lf 1035945575126450262) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 7896071247040891846696) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 1112519962998456388) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1220629) (lf 3309933) (lf 8191237177614407335996) (lf 1220629)) (node (lf 4362461229) (lf 837764098355052588) (lf 4362461229) (lf 4362461229)) (node (lf 46734814781461) (lf 9150539925943575281722) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 7305604282303086018568) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957989897477251082) (lf 1035935126880305176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 7379535382582227583000) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 1112510063367127048) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054572732) (lf 7231817308207136849932) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597603) (lf 3293455) (lf 8781532962685419290638) (lf 1597603)) (node (lf 105563720745104) (lf 954870335466537012) (lf 105563720745104) (lf 105563720745104)) (node (lf 4228341791) (lf 9372026939125384740892) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720846534) (lf 98416626335770) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7379454317793767399556) (lf 3260741) (lf 8191201130125690634266) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 1080990367493259366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899512329) (lf 1116985074618466344) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058031) (lf 122057804054622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 3408249) (lf 1071960072790048828) (lf 117108525703317)) (node (lf 417811) (lf 864790094165835828) (lf 417811) (lf 417811)) (node (lf 14832803989) (lf 1035937872303882312) (lf 14832803989) (lf 14832803989)) (node (lf 974935) (lf 8117414143935113560072) (lf 974935) (lf 974935))) (node (node (lf 33537051025421) (lf 1116999920441557020) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638710399003) (lf 9297870667660967264284) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766813) (lf 882803942651101196) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099734106302) (lf 7305757406889440149516) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221568645) (lf 3326235) (lf 9445804900524521013262) (lf 13221568645)) (node (lf 55528894341157) (lf 1116999922454822970) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575929) (lf 9150422816960100646942) (lf 4362575929) (lf 4362575929)) (node (lf 7584129097) (lf 1153019921904435236) (lf 7584129097) (lf 7584129097))) (node (node (lf 94568470126724) (lf 3342667) (lf 8781641055673546145818) (lf 94568470126724)) (node (lf 128655344124066) (lf 837755302262030364) (lf 128655344124066) (lf 128655344124066)) (node (lf 876611) (lf 8412580083304722071596) (lf 876611) (lf 876611)) (node (lf 8657969261) (lf 6936606350433440595976) (lf 8657969261) (lf 8657969261))) (node (node (lf 5838725143) (lf 3506559) (lf 1153029265337188420) (lf 5838725143)) (node (lf 134702322458773) (lf 963880281084444744) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430036119) (lf 1135032458745249888) (lf 14430036119) (lf 14430036119)) (node (lf 17114833147) (lf 8191345235418162102280) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 1135014319085289502) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 6641602571436743295004) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 806229005224329230) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 9445624755439914237964) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 846758101054357524) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 1026930679290298440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 6862999535715749363752) (lf 1859779) (lf 1859779)) (node (lf 7449960547) (lf 891820490371940420) (lf 7449960547) (lf 7449960547))) (node (node (lf 9731956873) (lf 3342685) (lf 9445615761434799013924) (lf 9731956873)) (node (lf 103365704188044) (lf 1134993977180651550) (lf 103365704188044) (lf 103365704188044)) (node (lf 16107765904) (lf 837768493180338228) (lf 16107765904) (lf 16107765904)) (node (lf 2056419) (lf 639585921125171208) (lf 2056419) (lf 2056419))) (node (node (lf 1261038683667218440) (lf 131954482741360) (lf 1153042459476721756) (lf 1261038683667218440)) (node (lf 1466535) (lf 1117018061578109028) (lf 1466535) (lf 1466535)) (node (lf 136353804779672) (lf 806225706286743560) (lf 136353804779672) (lf 136353804779672)) (node (lf 68726792364093) (lf 8117206980551277395980) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52231030431771) (lf 1080971124227833896) (lf 52231030431771) (lf 52231030431771)) (node (lf 95509714830349899919622172) (lf 837755299040804892) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040483) (lf 98415821029390) (lf 6913040483) (lf 6913040483)) (node (lf 141304224686273) (lf 8191020979543525720078) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 9445471634152094990350) (lf 548883)) (node (lf 10671595665) (lf 954870335063883822) (lf 10671595665) (lf 10671595665)) (node (lf 139100905971869) (lf 9371909845535072895004) (lf 139100905971869) (lf 139100905971869)) (node (lf 134155788370116) (lf 806234503587856410) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 110512261111943) (lf 3309885) (lf 1071938082557493268) (lf 110512261111943)) (node (lf 15503515783) (lf 1144031966183538774) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 7822320299542938452008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 108863664521286) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004497941) (lf 3244399) (lf 8117459208518689669180) (lf 29139004497941)) (node (lf 7583670313) (lf 963864887921655852) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 8855464078357723643962) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 8781343808202534502408) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073885339) (lf 1144021517937393688) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 8486340027006813945880) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 98415418376200) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634747998) (lf 693631315676971020) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 891790798793261070) (lf 1409359877)) (node (lf 6644080675) (lf 1035935128759353396) (lf 6644080675) (lf 6644080675)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 1153006175593095194) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3211591) (lf 7305793443383040573466) (lf 1155085)) (node (lf 101166412497032) (lf 1117024662070427760) (lf 101166412497032) (lf 101166412497032)) (node (lf 110514274869385) (lf 8855464068462118993960) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262788374758) (lf 1153057309192093790) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136348821) (lf 3539321) (lf 8191246189211708604484) (lf 117110136348821)) (node (lf 1466515) (lf 864793392700719162) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 8486529204579442917448) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 9445579717244617195528) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 878296495940796446) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104750433446281242) (lf 6862945485923151052828) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 138553297944732) (lf 990890333708189708) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 8781496932788888633356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 7305604288900155785236) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559295) (lf 9298239963929923944478) (lf 17248559295) (lf 17248559295)) (node (lf 6778593321) (lf 891816092325429308) (lf 6778593321) (lf 6778593321))) (node (node (lf 9961593105864873598986) (lf 3490133) (lf 1071941381092376602) (lf 9961593105864873598986)) (node (lf 7315234853) (lf 1026906486611935260) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 1135001672419639340) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 8190984947447971807240) (lf 1007733) (lf 1007733))) (node (node (lf 14429659287) (lf 107212988088350) (lf 8781641079862801956934) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 116557897007188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 1144050653250650208) (lf 16711868629) (lf 16711868629)) (node (lf 17114816747) (lf 999873891315466248) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345237) (lf 878300894658461736) (lf 14832345237) (lf 14832345237)) (node (lf 33539064438813) (lf 8855211860285916020764) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 882783596854009870) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089889) (lf 9445723834631716569100) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 8117450179329202356244) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 1117002671837872200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868501719538221060) (lf 8412526037910170271784) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958123) (lf 990899682174271556) (lf 1958123) (lf 1958123))) (node (node (lf 9731940489) (lf 3408225) (lf 8191345250811324891172) (lf 9731940489)) (node (lf 4228243471) (lf 837761899331797032) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 9297996781644673400884) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 6051198663690790535176) (lf 1859763) (lf 1859763))) (node (node (lf 10268876937) (lf 878287699444989976) (lf 1153052355081388140) (lf 10268876937)) (node (lf 2023615) (lf 1135043455203901560) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 806234502379896840) (lf 6241869907) (lf 6241869907)) (node (lf 114852565098911132447113276) (lf 9445372553860781031436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671579287) (lf 1144021519011135528) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 9150422815860589019164) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 1112519959374577678) (lf 15369789603) (lf 15369789603)) (node (lf 1157564759124410560) (lf 6051225688587089690638) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8191201123528620867598) (lf 1204357)) (node (lf 12953313425) (lf 1035935128356700206) (lf 12953313425) (lf 12953313425)) (node (lf 9298023808194401697948) (lf 1144000075715575836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099004218327990436) (lf 882790197346467866) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 92919001391241) (lf 3408193) (lf 7305649328194964455450) (lf 92919001391241)) (node (lf 2751766537) (lf 136352529055840) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575462789314) (lf 9150485872852442087464) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110621361578709332567834702) (lf 1071965570952183878) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 9445624781828193304636) (lf 83417800140907063963435012)) (node (lf 1369155862459154472) (lf 1080958478233501740) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14832804051) (lf 8855392024062220468288) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 7305649318299359805448) (lf 16980549813) (lf 16980549813))) (node (node (lf 981871590655615122) (lf 878307490923020316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 7896071238244798824472) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 1071955126732570632) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985967) (lf 7231862344203410636812) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 990869990595592206) (lf 2483134469)) (node (lf 15235063971) (lf 1144021519816441908) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 9371720695450234617886) (lf 17114341567) (lf 17114341567)) (node (lf 6913040425) (lf 891811143516471332) (lf 6913040425) (lf 6913040425))) (node (node (lf 9887652997285959254020) (lf 3342663) (lf 8781532969282489057306) (lf 9887652997285959254020)) (node (lf 12550774947) (lf 1144050657881211000) (lf 12550774947) (lf 12550774947)) (node (lf 1646789) (lf 9150620980841263448104) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 135805658841196) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 8191345268403510935620) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 1026922979286351930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 9298239987019668127816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114361) (lf 882780301003620360) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361557) (lf 878307491057238046) (lf 10537361557) (lf 10537361557)) (node (lf 138001394393243) (lf 756690505747988508) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701915) (lf 76973062119436) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023808625) (lf 8191237151226128269324) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1105927) (lf 3195173) (lf 9445426601454356086804) (lf 1105927)) (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231151800) (lf 774711501327269928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605658701864) (lf 135802303381564) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 783713206245908614) (lf 3424599) (lf 8191201135623248773156) (lf 783713206245908614)) (node (lf 33538124849165) (lf 756691608480841758) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 9371756733043346669614) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 5460875831733246869512) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 107214464483380) (lf 9445732873716808532038) (lf 14429708439)) (node (lf 516119) (lf 1117010364996714582) (lf 516119) (lf 516119)) (node (lf 16711868569) (lf 9372026978707803340900) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 1152996279988355080) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 900827139132686376) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 6862972507520915324956) (lf 35738221977629) (lf 35738221977629)) (node (lf 139652943757470) (lf 891811142040076302) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304359002361) (lf 1071933684510982156) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 9445615752638705991700) (lf 13356032135)) (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 7084387486198430908456) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930565189677) (lf 1112511166905303108) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1812111379) (lf 3539297) (lf 999889284478255140) (lf 1812111379)) (node (lf 16040452263) (lf 92368641196072) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1080962874132398132) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 8117233999950018412552) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 878300893584719896) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 8412417942723020161048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 882780298319126536) (lf 14967087323) (lf 14967087323)) (node (lf 139105067049149) (lf 7231790286609372577804) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10671546511) (lf 900827139401121836) (lf 10671546511) (lf 10671546511)) (node (lf 103916399665309) (lf 7896071240443822080028) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 882803943187972116) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8117261024846317568014) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p41790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488446a534183fa4b5a99fc57f25d248bc2ee51a7a34e242299ec02d09b54cee0b2813ca673162c0d0533784860b3a99ac3ad05954cce3d186baa663266410f899ea603014c980532f88de1bea996c67726494cae26284eca65315fc977532782ca021a992c2e918fd4c8e11e82c6a64308f4137531f8382032298ecc89079231ea98dc5e30b4d4c661cf845ea4e70d1c0a044cd899a1324939531782ee029a98ac01f03454c4e26c82cea62311a4260929ca61f129c276530d85d2479a976c053047a4bb2985c0ed23cd4c2603780f101c5225648c8894a60f0b6c16c8fca904b226c41253058672059409d53038a5616d2980c2e9019d4bfe4358320a5fb19dc95fc2cf257e0b2a473c93b11cd4bee33b86baa5f314bc2da52f78cee0b3c01784daa5eb0aa404552f381d64b54978c01d01c14bbe33b84daa5db0ba413752eb8afe1772974c57f0f461772973c30525cb19dc63f52e383b615fc2ee85b50b6e1ea4970c71d0f154b7e03780ef01c14b7601a92cea5b70eb496cc677059d4b5e2c5819ea5ab03ac969c1db01914b4601a80baa59f132c95a45e18e6e1ccc2f052cd8e6e1ccc2ec52cb847a00c2964c60b0c1e4412963c36f0dee18c2482c90508f14b1605c881b103a24e449d884510260634005808aa58700d404552c187760682425c91910954afe11e82eea57b08f4167477d8efa1e0c37d52bb8542474a95cc2e7256f08f413952b5a55602ea959c76f05ca06ec347919301794ac648788eca55f115c22e837ea55b0cdc19a8030a557464c34752a9853e0942953c2dd23a300d415491d0a54b1cf437d52a38ffa1ac43fb52a1860a038a94fc7410ad921be479886ea4cf0104933529d80b214e4243529b83fe080c1bf5299807a02fc8c9868c921f23cc487529780b6122a94ac4d90bb54a4e35584da870b1ccc22283848f631ccc3d85291809e130c245528f874e0ad2946c331025a0e6c1aa528b8da613c2944c089104f209c49c8810a50f05ec119528586d20d9410948cf919e134a941c81f011648de4958814928f48dc4a352819276242293fc7e50add49f638b8742876b0cac0c483b4a4f70cac1da5279913a49de4a489468e871cc41d38742a4eb15f40f6818ca4e703fc0c65271a4ca02ea937c829115724ec455526d916a241a935c18d24d3465c40d5267817211dc932c825113622ca931c8b9125620aa452c8a5114e251243bc93310ed498608d833e91132524444525f8362415292ec28d0c65496e08b9259a4460cfa92bc7310e8549560c180a6a4271cc49095253822e05aa928c54b0bb5493e26282b4a49b147c37d524b8e361e22924c17b0275491e39883a72425491638d878aa4870e7c920c43f08bd48fe09985b491b748dc46d487b83723e4a406c80d10f50cfe194833ea47b1ccc3a787aca477250446a5239866210341cb871f06a9486e39a921aa46f25244965235823a16740c49058a4672284498c933126148c6405893486b30cc41ac522f8e9e1e2a916c331072e0d52915c875125d41ae38d86170dde1e22829d053036241aa914c80d1149489e2fa8616907f24cc41f52258e621c641ce8742a447487c0b55221928220f2490c83b02d5203e40789210db9487e43a883ca43b0d9c1b287af0dde18c290dc5f50c65486644f8875928221d21c2c75b0f610a761c2832905460a748d1834090fb203c43e8360a42f05ac8d0c361234220ea8d5c4f72356462a90ac2950d5e18d2909c7130e854846379837ea41f1d3c37d48418e460d5a405c80b1081483619987330eb61bea1a9c33106a50d5e1988356a4171d2c1d9c32b076548264a488daa40f1d3c3d7520582f6480e0eb823298ff08f41644c7184760a6241cc91910711e462c2819e86a30cc41a8478d8f221b843c64bb9977231c41e98c7ea4031bbc30c51ff8e3a1e3a310c735052217ec318461b8c361b8c31051fd83ae14e42da51fb83fa47e6082819ea3ef076c8fac055019147ce3908616a3e30e9415a51ef83a647b602880c8a3d7152c25051e9a392182c482c8b10cc2201e4038904a3cf014c06551e5a38e47248f1c90b115b24ac45651e1873e0ad48efc37308bd15163978544a3bb01440f080c8a3b7015424444a388d6128a8ecc0550195475e1d2833702a2462215bc28d0c690ace1598367056d475614a85f50c61474e01f82d523a302ec8e7c31f239b207449d886aa36312b48d851cb8d9a471a8e4c4610c1600ec23c48058176207c40288ad08f1471e305868ca38b169c8e1c8212383246447551bf88c218440238478a37b13f437d51bb80720a8c04551b9916221964798864a36f0bec06a51b58b16136a8c8c03f232202ee05880baa367011c14f84ab2363019c04540d5816603528d7c0470542183c12a51ad8a8646ae36e88dd2353250449148b5927222d28d3c93b10254696362868ca3470d8443991a1929221f28cfc02f004212228cec06d01a9466e40d91999272209a0b9c17306fd465e49c8844a32b211c49d8828a327243c4798822a32309548c7c81f10c324ac430435f86ba0d7c229518d8b361c243b948fb91fa23ea8c5c4f70a85462639a828d06fd461e222875b0789461614a863699fb0e241c78cfca3070a3431851818aa6055c2b8517f81860bba8bec3830652093c1ee833ca2f701f4252517989ae097612e82630061) (ReplayFast.packedGroup 6 0x504e3278651011550460df91f8a81f114c445889ea81b189c351540b8d7a177c3118541093550262ba88cea80f08ec0185405837e4f6aa01c579031d500629486faa7ff22444a853fd836e00f405f5275837e49d29fdc6130c2a1bea9fcc51308f94fde38a85f50c314f6e02b93daa7eb246c35153f1a32e15e49f8818ca7e706c48cb857903224fc600b8880a7df15e49f6c0ff03214fae3138496a7d3125c9f3c6a327cb246c45e53e38c461e4c34f53e1806a02e29efc0590a7212329e9c57d12494e2603080d2a6d30b74968535782e205e41bf52dd80c20352965c07b25414a6603d80e6a4eb041409e52678b02160c30986faa43b08e443f51e985f646728c5c1ed11e6002c06951818cd20bec352494980f603824a0c0611036466406a493f80ea11ac96548c78472231a49dc57f24a124e61999368920b118448249338dd24e22495c0b124cd24a60589298900b010440249278e6e4602492c03d24d5248e2309356923f0b7496e4913895e47a247ec46127a523ce05a927491931ccc90e447788c211da23dc46108f511f6230847c88eb118423a447988c211e22a1c72f0a85229e397918a8e771ca439d479b8e561e6a3cec72b0f391e5e39587968f331cac3cc449b88c6126a1dbc32b076d064e05a8192831702d40c54191816a06420c7c0b5031d124e23184928933118c24c449788c6125a0c6c0b50319035e05980d6867b0ca419e434186520d0206cc0b301b1034e05980d2892b118c24a40b9816202e205ec0b1017902fe05880be9123229c4484843914e210a44dc9331191216e499885a9013226c404489991362262433c89b10cd213e44d884e9063226c41848859276221200dc93b0035217e49d885e91c323f447048d791fa235a428c8fd10a108e648f823891a3250449148cd928224fa445c9411115214e4a48852912f23cc44b48039256200a45cc92b1171220649c88808fff24e43ff48cb9272244a36ec9290db9232649286dc918f249c36e44f991a213e2269c8cb09a5231646484d2910b231c2694883919a134a440c8c509a50d86442836090ff220c1b0485b91020d82400c87f06c108e642d82388037200400d48099012006a401c80300351ffe3ff801aa7ab1184257860b00764f328cec4e101664672948c4692521497639a925ca40f1ccc903529788d24a5a90ac7352429490e3f49242a3ab1cd48ea42b78e6a0ada8e4c4af2391129623584a4893f11ac24f517b88d645ea3d6c7330f591ed639987b48f5f1ccc3d7450788da141a3d9c7330f65043619b810c86ab0cc41aa46338e6a18ca8c2c735230918de39a86368c5f1cd4317517d8e1e45f28c1c735230518c639a86308c6b1cd431a44a188d612822fec46f0bf912162348484891b11a4246448b88d2122a244c4690911154e39b8552a58f11a49ea46ed8dda4b1a94ec46925394f763f59246a3b711a48ed49198a1216d2478c91911e149ae05881a901fe49ac05f53db86fe05e41a3813aa7b322ac40953d78b0a4c0a9eac05b0a6e185424653b98b064ee2965c04d2595246e479891a890f013c234852b0986121a9e9c04105c6184440253d18eaa0b32038c07127a14f2607a93c8a7a301cc1bf53cf82ca08aa9e6c4792797478c34653c983b64f1e02480c8a78b14249e24819913620629e2c54102ca15aa9e1c1c50f2102be17882c8815b02b400e80aea78311a4295805b090d4efe3b785a6a353019c961427986c21b748d4887e84e309e40108270860f01e418380e2a77b0e5c1d0813aa77713f42c8420984120dfa9dcc5810df5221e1b088a7110d211e49d8846a76f0ba497353378cf24cda9dac37f00f20bf407353b388d2121a9d8c2a9011d4ebe409881d927620729d6c81d1276204c9d153ab84ca0aca9d4c46900b612229d3c03525e94e96886876722294e8e01a936ca7430b3c8c3c333230d4e7e52d8a670f82298a475c8eb123222ba97bc6b125ed4e762289394a7370e7c11950cb804a03827cad0cb1fa206cc7ca50cb835e06ec86553998eb21ec29cbc76f0d1d4e5601a82a901764e4e8e68324a58b00d49625391998a32c43e08cc8a71f06141bf538781e64a2a9bfd1cd064120d6180837e8bc303cc10280e50afe20d427885dd0bc24e1c224937e814b01bc02580a4a6d316dc2da87550e3a4da29c6c2a915f10f16199844307894e2e25392f4a7131bbc33a86330d794e1e07286b10bb94e1619983c4a7070c149c0c67705914dfe3f09206a6fb19ec37d537b8586136a9bcc1d302f608aa9bbc2e925d308f416652e3a5d24b8a438c89b10e14dd6117822b0742117a9b9c81d1276204c9b6537189f61bea9b7c2a9010d4db615491b0a6d719dc95e492392461b729a4c02704e54bfe18286772691216647e88589213242449d92fea6d3149c9b3d3530df54d962ff868ca6af01043058804906b15fc9ab85b2902b24ec41a409192562054047c0910002023a9b1c16504614d8603092f4a6bf12fc27551c7920e471a9aec125106f24ac41b535b926223e2422c845127222a246fc93311bd4d662aa85daa6af15fc10280f30bb615542765355847a09d29a9c46f0cf2136a9a8c67b0cf21bea97dc30525f54d3e2bf85b6a69b136c9a5c6750ce61bea9a4c2cf004e039a9a3c5570fed4d161d682cea68711a402784c30911488601382ce91ab)) (q (ReplayFast.packedGroup 6 0x16a244cc89911dd577622d8232abb7461c96c55d991d61692aebc1f901c157561a2813aaba700ac16655d1807a06dc05c55cf80ce1252ae6c1b12b97010405c468188c2010428981b70172206c40f8821110222b48e0868108f9572600e80250b0a073c26d81a30586033aae3c1052b8b0eec0d155c38682487c0b655c1a44a09baadfc6af2b7b0a5431855bb85120ac241ec14d070e05ac41d883d241221d42a186d9067d0a3e01892ad051e0dfaadcc14902dd1d4e3a8875309b556de21a8798ab6b0c2410180e4ab67076c2da5569807e1834ab455b188724e12ad7c7090b421dcaad6c07b01c556ae3a38798ab531c241c683e124c1569e3f084490d62481aad2c70302d648c439d55a38f7a56862168452ab3f1ab43d9559d8856114a946d2930f5d34f620b928c9a73046c0b543c5832a0f1264fcd39193e327431d8c9a9a7334e432a86491a6d34e669e863f1a71566e21595998f9e0e3c39d9233a466114aacbc74f0f614c6e2ba931aaab302cc0f6857d2ab2034aacac57f09b5564e01f959185c602eaac7c60d232155be231956eab1b189cac5c661100e22f2ac4c44b0f69561e3b185b2ab0b161485855838b6a16ec2b987632b032204483868eaaff4a542ec844b0f5d55f60e285850b69500626c85b48a7b14f4a00557b8b0a068aabcc18502ea0dfaabbd443102155d68e085a2a3f706fc8fd55739006207aab8c20501c1219e4338910aadf4fac334953caadb4a04346556b806a55a63469567a32602eaab2c579110951b607f946caac700f405d5561863e035caafd19910d155764378324a69b11ac9a653cd88c2182c36693ccaab722a48cc953eaab320c446755398e4654e2a5cc6772971555e081837eaaab218412a5553a7ea220aaa8c00d011546ce255803b2365553e36693d4aa9b1d549c2554b85ae19a4aa29512aa9346e412a554785521b34489541b9032022a107c20f01c146ce8d986112835547e2c4951eaa8b243c4415543910e24daaa0c0470c2211f2a9fc06d09c2034aa9ec8b9118954ee2a784a0a67700ec23b933b01114cd68cb9335031d4cee284933aaa03203ca80553984d60d4aa9bc5332a2d54d617d80d6aa6701d423584bd23d546de27391b6aa630bec8ce882b11724faaa97c1e9031954b62db85b50e3a1d4437d548d808a5232a95c67b28d154a603f8631093d549e8e084d2aa4b2044a91c8b527d5548641492812349547e33d84daaa3b1a8ca8dc91b105d54662959517896a4ecaa8ac8b91091544e30891a4aa230b5405c882310ca46ba8d2c6692349543e38d8618aa1b138c440550b87360d52a84d4cb017d541e2398a5caa0b15fc2da483585fa20d2a81c813103a4f82a80c93d0ee153fe05c881f246e53b2a7ec81f115a4722939c8910db905fe0bf92728417016c2c7858d27f61232104c20b041148ee27b85430a3648ec46e54fb804e09d2a7cc05706a509e6335866d04f153de03f837ea9eb133406954f38a8e141aa78c4a929d153be069919b017153b615191b0a9d7018404454e98082182ca73d4cb0171539633b91b4a9c7178c2d154e1809203d406454dfa4ca4fe2a6ec8391041536e16a80baa9b3199c16754d7848617f2a6ac1ed12495326a64919ca9a713940f680d6a9a303bc03792a0a99f14bc09f54cd80820b5430780bb2997499423c54c99052531e40e80baa98b1c8c1ac54c381fe06a447954c1892e0bc4a5fc6230d7152f62c791f8a977194c5e354b9860a0b3aa2dc4df28b552de2a48506a96b163c1e181a2a967139496e54b1895e527aa4ac4e5292952be0158272a95b14ac24254ab892e52a6931919c828b0ce409fc145003e04faa53c5830b0a4e12a52c2d529470a7c96893af258552860c28232a93f00d4151945f27b24b0aa4ec58d0df55266a4c93a2a87f06a4a1f549b85aa46cca4cd3af25a1525e0db851312555176414882b103a22ac91b945d25a152560f680d2a92712a4a475489a9120c92a48c81d017d523e3078478a91b144c23b548b87320d52a44c44d0461521e01a9485a75a02faa41c81b017d5206071821701cd1116222947f8eb61ed29f5c4df27d551f636391d0a8f717d4318547985920bc418f547781c201dc1bf547590c2207c05f541589ce5052a39c46100ce12ac40488b308ed51c615484af01164f6423b546fa75a02e2a36c57d28d7233c427818ca8d3148429886fa830315e40c84173830205caa33c8b328cb209405c545b8c1e12a4a2d5463916a22a2a30c54f02c5517e30784af08f1517602084ab2352092c23c545b88f2189c45488b5092d51663aa92e8a8af11049c25455809e14cca145453916e514640e80b8a89f011430593f8a89b1e8c2ec4933878a461c499544b81fe06b40c654498ebe0f12a23c37f288b05640ae8030a88746640695441909620b4069543f81fe0632a1ec7670d9e1a4aa1dc82911564722303c60724391a0633e85a88cff144c02286810cfe16a447593f8a87308d496c54378c1a1982a1ac6cd0d1950ce2e1849aa8634e1499b542f8a664ecaa16c5ff091150ae3908618a853130c9d941eb83d60632a13c07500614d969b28488a84b043401854238ece1b3c34754218a96127aa0fc2c9059608d41d6880310920642a0ec44d26c5506e9ec8478a83312ac23b541780a60ba406351c79102471aa0ac061236d) (q (ReplayFast.packedGroup 6 0x74013807b00de01e416492d9230e4e1435e836524360bbc31982b504ea1b8c1aa409b8136582404d829d0b02161426a845b0f0a0b9c1758233045a16ec07780db03fe2e24392853b0a6e107c086805d057e00c25c4c7850b760bac173830509323a5415f85810b0a1354295852f021a017401845ed9096208405f449989b20df639a87330d790a7618285810b0a136416482cb004e0cd412180e301ce087ca248785084a16ec39293b9241a1cc43fb428f8e4a0d5a134c2d905aa43820aec2d31f4d05662c2857f09aa45ec109837d02ba056474a82b90061098e9dc87810a5a16ea09cc45b0f0a107c2dd813906ad051e223844325b1030629693b8813715fc2c2828f09b213542c98baf0b761e143c094492c1645ec109837106fa05740ac93b91d2a17b4121849900620b342b5848129ae1ad490a8481250a084c1bc826306fa051c3db86950ada1fb411980c101360bbc122955704d22e745cf829d0bd623e447a887711be49dc5c4842d191a1e643a68d110632320a5c4cb89197a322c63e8bcb17161c341e6811b07060cfa5c4cb890632357a5c4c38b0ca21c3468d8c2f1a060f3419e429d853a354c6a8865119650a76395829d195a32146558b8918ea2efc386832b079a1d3427b8387022e0cfc36ec80d0db90a7614e83191a990a76216872b0ca21c3468a8c1b174233fc1e68119053a3be25cfcbff173e348c690865119212e7e2f588f9107e237c6468b9e97ff34ac696865119292e7e5cf8bff191e351467d4c8d8b82229a5cecd0d1952347c2f58d0711f22ff45ce8cf9191a20fc6a2c39124a5347e65186511a85341e2f5963b1a0d32a66a486511951341e21687990f3a1d342e08d069a1b34346a28d4b1a3e17ac216874d0f3258ee93b88f4890309b4240861a84c7098c158517b86ee111c74a4bafa2f616ac3698baf0ff920f62e0883ca2f70a3c10f928a81b301b427080d8893318a48bd428f893216ec296828eac730b64b104bf1984a2fa41ea8bf0ac6f01340509354ac6b419483d94cd1f0d3e7616e82d705b63e72b17c2dd2c41309e3248c26ac4f222449e5621808249c423b561fa04e44dc621910aac3b136439a87330d6d0a3e369828eac2301840454e1d89b2033c680c021059931360d780bc974b01f4251431b83562f02147c22d1a02587424c85850b06116cad8845708ba08ac2bf857309b21fcc35c873305fe587c14782cd05a2589c9bb831b0bfa4ee419b833108fe2e941988c4d00b609d424480a1056931362b784a7100a39ec6ec8dff1b5e535470e48058662118430588051b5a1b34626447f80ae04ea18dc22d2c3a136435c82f108ba115c3f987332c4e0b442dd85830b0217fc136826b08fe0dfc9fd917b0636315e081813a863716ec284822d0b0a116c226857f0ade129c18d84c50016000462b961508f622a48cc9611233a019c7775615ac4242f262bc0012c2a58c462b907500da3fa2b0ad61508f50c6e2bf8585045a116c25385bb0a121134b03831b2c5658bc62b84752c2b58544584c5781fe58d47d68f6b18ae3efab1ad563104658564379614ac5f58d47bf962f1df558d623088051d9258ce01d9470ac5758c423088052c563de2b18cf0d1f1e58be36691d0ac571184402804528e23b2a18dc31b217a416c7cb90b108c206d4495431bac565884b17804508f622c4454886f23320c6cb0882a9233a3bbab17cf871e0658b60209470ac57001407f907b28e23c0ab14c461100911fe2b786f708fe47cab13c22d08b608acb12c0f905dd2e965d28e2eac4713541b880812559588683d9111228e315c816561f8b761554b02561d89b21f9c3f886b69a031cd4116845b0b0a160cad884991a013576305860d1c75345e07f961a974b0cc46f78e5d1d5e381c0f681ab1749340674a8e230b762ebe2b09604974b2ebc5d283d5174d315e0d5961a988707b46214c4d9aba345c1ea8d009887315c62183d51899586ea699619a32a23ca74ad2d9266e0cd49dc4e238d6a1abc3f94499845a16142c1845b2b62113411584d90b561e043f687e30fde1adc35d82f1093215b2702d19d1c0a3a54a618e22ac2f37bc8ce8e96851f135401580270042058c147555780ae04fc09e83312aad584e00f801d02c5126639a86230b0216142bf84d909aa150424e837102c2056c9dc82430c520b34018892705a200cc060809b094e0bbc02b805b0932584c7698fcb0d9a0aa44898fbaac27584c4349617233a138441588b90925585e7b996158d9a0c82b09d199116a467424984dd1ee11266b069199116a126449196110926467426e9044ac23456c86394d3206d12668cb849920ea42dc89b94c3204d126645a9199093246740338ee6ac1f44e49d18f3eac1b206c05d449d8aa612742b8560b8e6e16142bf815f042651241b68447266e4ee2b04c5830b0a0c14b04944925fa4b6401092d4ac1308b4ad892feac0f03ec94556058da613aab01c0612887510c40d560185ba57fe362868eabfb07a42ed55fb83aa116c11655f9836215e40c655f7836e57448e185a4abeb22aca4655f38aae1282af8c06d092d57be07680c8abdb13640cc82ce8153029c054828902e54d6607285dd26b2569c2d955eb803e0322955d2ab017d57a60368494abcf162c0fe85daabcb4fbc09283d50b51578e3b785a8abc315e4a2555df91d6) (ReplayFast.packedGroup 6 0x2b121d7c7130f0e1e0438d871d0e3e024469591310dc23f846a68f5f1aa2453c23080352262352c14d8ec11d8602e440f92371a3e15c425392c3125646a4030806300ca34548b1904d21322524561816902360f140e28b35165a436465583af2a85354614d88149a9b1c7438d87811a9a4a448a74d4d8f021c7438f878701221c4c38d8d2b1aa242640258141004a35326a8c0410f021c7438f8787226202446a587130e3634ac14d8d53220e354482682d9017e206c45a85711c47129c25e856d22c638162a08d5f89c257a26a9c04105be0cec05f882310ca183c12d4d5180de01346a6c4c5014d2b0e5618acd02362b4a695cd2b01f63d7a6a5c1a7036a04fc84c4d2d85f60c7a695c29b226220548a7803b1a96204c40e88471a5642646968fe103b644c4075904d0b6a15fc2c2917321b206ac07f88f29a970a6c6a4c5710076129c68d808a9a5704fc0d381e101723f8268dc0670972458a68ac1d7027d20562f693df091a346c2429107213200cc02a8823103e129c19d8fe110ca48dc96182df001a0942048c29b0f0e1e04898871d0e36059468a8f5f102a34ac8a78d1b090a207c25380909a5744c469580f91fc206d40d7909921b2086c2c294109a8b07b49c44d2b9ebe00ec0b28d1f1026207405c80f91fc1347e14d84af011d20563c08d151ebe059414d878722621c7c38e871b09da129c0478813103a205468d914f007634ac68f90989a5b06d405c4d2b8f0234547af871b0e3a1e1c898829b02ca13b4253808f1026207468d914f007647747f082d90175347e0b291311a3e348e0d581b521b23f84690c5852b65347e89880b91fc2347c19d930d220d347e566811f039e03fc86c4d1b8bda4f7c2469107213200cc02a8fe1036a345e16f80be9a2b028c04f84ec9a23076c0664d0d83c604fa655c7030e75322e22587b29887310c805860b2025310e307860d20592e7639483950292216a039c23b09aa013403980308d6b4fec2f6c05b091909b603095770115055607f803d0bda064209cc1dd0841026e621823d173a1e143c081391916026c2c284d90da64a2cb0e822727721fec3d29187057e0b3417f86b529ae09b40aa938e98872e743c287811886160c2c284d905de32ac68b8b8899ff461c35d4cab9a220b22621cb9d0f0a16bc2c18585188656c4a2480f9045d310e04d8b9d0b5e3874645930119552e76645809b0b06161467f85ad1a362e74980828f1a1a310c6558e1c9a1b116c68a428f82660a3a5ceccff1a1a04e464584d9173a116c3fe87f725461ccc356852d27722e24a6b82c905ce186a5cecc8b0b0a160c621809b173a089c9454d1b830a026a68ac2eb084934362958d0d19ff16ec0ed8cfe9a1b325409c809b0b5e1e04686930100aa123430c86eb048617d40aa8d150b0a136474a91870d79055626a815182aa05440184d15830a32a2686c1390f0232542c085830b0a136468a848d1a1a4fec68bc6d32c3934562c1858509b2008402d8d1105de0b22688c30305de4e141664d0d8c32090c2fa8d0d0d6e461c06d4d0d8fc20bbc35e8d07859a0c0c9c24cff992a322c04d85830b0a16ec6218223173b4a8c97e41398136060c5ce8333066a13641668139096a14aca8c93c1192a01541774139973a1b9c19982bf060a0cd426c82cd06de588c02d805502720bba5cec6e70dee185c5ce4cfb808202ea5cec36f01362e740c191f0973b0cd426c8333059a0b4437382bf060a0bc4198809b02ca33fc9bb853b26aa00cc5ce84a72c092e765ce8cfb1b2e35944918d8099f733ec04488131022207445591992c2e472405d8dae9a07018494480d499ff0ccc19a84d9059a322c655809a99f701840338dde99f337540308d7682731b9c1b1833303ba04e2655c6d32516089c07c87fd0f0a0bba654c2ff06060dfa64ac1dd191f1e142dd4c8b8136159cb024c83854232da63ec2dd04d1036e17782cc8137026c2d780db0da64a2c112873d0ff931e68169147217a31d68cb919909ca462a621d1872b621fda5ffc3950236569206dc09b0b5a045406d4ba188f220168dc825a893312fcb02429d86760a8412d4159a9a6586c41480052921045639b87310ad9036e04d81dd0b5e075c14e82bf09320bfc17884d90b0a160c0ed80db034e16042bf8b89059a0b44177880504da09940ac96050da6581c2538b9d0bfe588c9fd8115173e2e84b0a907b01fe42f25d0d631017a206c8cc86cd23a2587c8ce8ee6822b2e845ff8115185f01840368ed297ff3b1c7b58f6d1ec62f2e154803723922ebe9ec91b0822b1b345d7811517961394b0d80d51f1e50ec7654bcb9dae3f247df943b23392ebe7be8f8518863de208ac6cd01fe3b2cb1582a9022a31e25d0cf731f0e3f6468b8f96973f0104a734b8b82b600c2402c29d057e026c0ed81dd09b22e2416682ef05a216bc0eb84990b0a160c06d9607171609d4019805b100a535c35a86af173e1fe2402c2f103b6075c2d781dd0b5a20149dc4b9f844a4a2a402c5810b0a15fc4028b9d89725812402c3710aa615ac25386d3173a37044028dae973b58348cc91972c2e38144028dd897170bfc26c8b8b27720d8c15a4b8b85fe535c9478e2297130cd412193b88a7708f40268274893348b41aa839d25450afe24c8e94853b16142c1809b03ba16bc8c395b10da61fe206dc3052902)))) (q (q (ReplayFast.packedGroup 6 0x31fa9acc1d508b6109211dc2ab047609ba9aac1b103194b3e8e180bca5231dbc33492aaa5130eec165411f8b1e0efc08f517b89c245ea929c06d233222d4a6080d4a45b0bac065518b808211da8bdc8b5233201b4af480d30a8257f2761c4af00c2527a760c23d1aa30eec1664d4980ce125a1d4cd51075212fc25c907d210a138426e8d491fe6424c278857f040a4d626a8c4ed01f63c146a8907d095e13b4760881f246e03cc7f980fb1e0a03e47c48061274d35462768ec11046243c07c8f891aa213aa760c0fb1e0a03e47c480351d2b02ec711c2dd212d354e16e80ba9aa31afc1d4852b2782121483385ff212e132c171868c9233069c48c4d4d85ba4b3a6a4c4e11fe603c4782803b00ce03b47c48d490a1251c26a4c3a909ba424c2bf85b5034e51ba1d4c3a9210a13847f980f31a91168e23b88eb0b45352e070823100ee01e49574d498752421426e909309c23fcc27684f1094e131425f86bf20fa081407080e5003a009c03c82f11e0a00ec15491b11026205c455886f28be11e418f832320ce17fc168844d04e647c41184d3981e613b2695c6e30a7d0ea61d4909309ca3fcc691c0f31a35347e8d195a89a3712e42764d1581f24c32665c4bb179f03dc27648158b4e519447743a988d63834708854b097247ac24f801d00fe0ea431887a78dea1b8c2fa84890a7d0ea625c846b23d6152c40a856b07522b1410385df0f4e2f3a601c20512912ff623584b523d52fee93480b897d70e1c69c4be9829e229a5bfc7470f2d2dee1c4873a958b01f4a7b4893827e041438c839d29f204f2123c3790569024638e87130f0e1c6c0488b7f16f6224c12384a70ae2114411080f901e616d47da90210afe161456295cb225242c45f2cc751035091e2538b7f0e261e1c38d871d16f6224c2b884a70442091c2da8ac50b0a03e47cb81ab1f69091e1108227048d2f3e36a84ea958b069c0da8be891272dfc048871f0e3a1c6c3c387630dc61b9c37286df2222114444980b7007a0b640da80bf104621bc44b83ef07e60eb419d90eb0da20c8419282f1053609c4463801d00424bf4167914d09b254b417d94812059224e3b18fc1112643ac02982e91599224e5e78fc122220b4c19d83f311262b1406185b517ca15fc2c2821f25e631e25e7d11103562faa562cac5179d2fae7e08d2121792fa60d495850b692e062bf85d896ff024438f871d0e361e1c3898b7f17022e8c837804108e202dc0798ff117d23c0c030845105b202ec40f9237271613ac35f939497d3060c2b884a72c6e58d25d1c71d0e3e2e8a5d4c1af18e92e065c08ba383ae2e8a5c0d06f20f617b4242848d252241940198f0305be02ec40f84b5246e53b48414b7f96fe1c7c38e8b81174705ec09f4b8181f23e1a5bfc1d703b63e1a5bdc4bf0909205625c881496eb249c2b44b3580ce12ac0444b3380ca21f224ac4df09292cc625793b0959b08f413b48c7a6aa0bba40ac54b0ad114ee27b851a876311ac26d43af80f61282123cbfb17fa11cc601415995b22b5c32a8ac6823f4cf40d140ef896a1212048c7130f0e1e0438d871d0e3e0244077811f02b23d7c89886e3261e091c7f091dd03b656cc84c80c90b0a014c86c910703560cec5664247875e091c0d381af0b6a161486c424782ca091a13ec01d29f5091e01a80bf103e48dc4568089048e01848264247806a13b427884a7011e022402f806701c6458c259914f2b7e11e432a863f16e9056607c8fe122620ebc110822704360564079904c82b316d42bf858522e643640d781ed17522e8c1888158831748ac1a0411f830603be04887870f0244c438f871d0e361c4c37e818b0a76069c0eb81db038a42647f090d9075e047c01e80bf103622d42b880ef1ebe091c8a785ed102a0a8c8834247894e00f405f881f246e208c44b80ff01623b04761876308c258845cf8d491a36046c287880307e2091c13e85f10762231a077c57101de388c826411f8a76069c0c5878103ae42640ed8fe1007a1c6c38f8787226202441d780bf103e20dc91b81c521b203fc38e8713023e0cec8838571166258dc7af4b31894e4ec229dc7870f0244c438f871d027e426469180910e361c4c59887810e3a1c7c09f909901221e1c898871b16660cec29d811b220e3d7c5de92c704e202148a782d12c420ba47f04b3381221c7c38d871317d22fac32a8bb496632dec5bf8655170114ee898813f0a764262596c04728bd2b161128cca958700ac13a418b81221e1c3c091310e3e1c6c389818b1fc2477484c8b330676441c1748270831702443c3878122621c7c38e871b0e261d8c6a583af158a426401e8ac3017e208c40d8897232e2cb47af81c521b203fc598844d046207a40c583c916652cc61f9853b867614ec8834b2d8f021c7438f87872262352c38d8091075e2b1484c803d017e206c8cb8ac30b5e1c4c0e290d901fe2cc459691631a2a2cce57a8b350caa2cca68ac4630f021c6c38f8787226202441d7803d017e207c91b833b220e4b1c8a784ab1256046c0444b2d81fe465c8cc846b165a413463a917329ea07a411885dd087e4bbc9034b3180c2019c8269163165b25240f48205031a15f48b94ac58e3a1c7c68a43af85a20b7c138910681231e1c3c0871f0e3a1c6c3898091075e34ac8ee90992262076c0648ac300a6441c19d8b310232) (q (ReplayFast.packedGroup 6 0x77409c934f0a5e0eec8a3907b298642f263cc58503a24b025f3d2d51a7121b614f82d506490bd635f96491f820bd488882d925a2206c8cc886d229a5054816881f246e020cb0791d100f60bc407980e290db59247e082f522220b6435f86d3273a453a17ad1412c923f0417a907b2ba2206c8cc886d205a50548a6881f246e594c89c8061006a0aa4043808b02ca129c369914f17ce451c2a5856b0ade127c38b86ad0a7e161c2ec4be782ca40b4ae888212382206c8cc81b70b7a15d427285e318f24b749c485a50386593c17881e9023608b426c928908122f9a436d6491f82574440f92371036465c04182a92c1e11ac03d94ed23d6451c2ba80f310da038407f960890db03cc07081e903f253022e9c3bb03390bd68a085d305ea0a7c17390ea85eb59247e085ab05a21afc18f832508520bc496888212382207c91b881b232e208c432810f078e00d40588e851d020b9c8759321260a4cd485e81b10af221b416792d90cce4534a3882f5205a4ec4043805f001654bc07353b18af2465c1c6810110b621f442b88732762094400a8019031a220427181f4a7630cfc388870b0b510406080814903194cd60e495c6a60b043c1e380351d0a3a04982532185ce43ac168810f078e00d47428e8109b215cc43682cf260b00ac11a80212322094419c83830e1e0cfc4399305010e2cce0318b32a60b05940ea813a90db113401a83ad0776100c85e81b1031e06440f4800b2c16021a2e9d6491f82450401a80830d7e21b426c93210ba644e4033930523a643ac76090bd036202e49d7960ea60b59247e09321006a0bc463f82c9276243ac01582350042208c40f82d510ca48dc128808703aa4c122e9d6491f824c842b984d909aa16ac01a86bf2cae0bc499a8c7f05924a249d8902d21d64b5401390bd1036207c03082d5094206c463c9237064a174c043844d03aa582ab2bd6491f824c8404186bf2cae474c012801d004e01fc875834904de47c4b2dc1d508fd4c8614d829f21d60d2402b9320acaf59247e080350d7e474c8758057047a3b041668031217a0eb407e81b117f6064299ac07b2c923f0401a80e703d2595c0d880b9266a206ab2bd2892179594eb2493a31f8153069aa90bc90db59247e09141010621b4875829f05aa0754ae390bd03620acc5d9486d83aa21b2835c07b006121b602b823d069209bc14d82772c923f048a080352b8e42f40d885790172206c40f9197246e21b41d6819101fa002c993813a90db106c21187ef20d516aeb248fc1006a21ac40e96530b56450405d95d101720b4416c907b034e06c488890bd29823b022d5d65310d24664435881d2c923f0401a80bb01720b4416c81a7222216ac436907b035242f476083bb0cee06848a681f9282a40b2436c5ab2ca659247e0803510d6207405d82d922220b44436923701060d24b0796572cb311ac97786d4acaf1e149ac45abaca659247e0803510d6207411e80bb05b2444405c81a705a221a48cc80831d063a1c26c857f0b0a31fc1669147217a0ee40d48d4520f640b41a4805705fa09bc9ab82b5073e04fc2d58424acab08f463f8ec1059a0bf485e83ad032203f407f907b0692078c02b813b23e209bab29c86b103a59247e0803529b643aab28c54f0c5a0dfab27d38903d24b02b26c2f12659592ea0a82fb2abd539ea7392d8ac9303e4276930d25a935162728d44a65311ac994555faabe0c7ab23c0f92c8b0bac066562b80a658aab21c2eb019d590607c80c8ac7f03e48f7563d81da4c32b1bc05305da032ab18c4d70d7958ae17680ce927324e40d143ef88a20fbaaa1c7ef046552262bf959522f611ac89c52d5ac56020c159861b094e43ac27492d529123f02a76c4a72352550aa44c039053e1afca6d91d3103e0bc491b808b00be0184071902ca897450483d95e121794b5627484a7053e1afc8f7963120f64b540b284b92272019ca44902d2c6e512c11981db2281522601c829f09c253b4136881703d221bca44544b82ca58dc11881e903f2081485e91470afa178ca25914f10921b4c45c93eb229958de226963701c6039400e82192bdd58de35f82f1063a21a445a93eb060a453296ac4e92c62129c01c829f0d7e58dc5c2963d205a12e489c8067011a205c408886f116a4fac8a686d3229e4b548a085e3228e0814072963f04614b5696a81db003a08cc071963f889a0bc418e563789d258dab1ec6bf011e205c408886f23320c94a0a914d0da60bac8a78451222158de2538039053e3a0c7438567097244e4033808d102222d49f5914d2c6e40b427095f1160218ec5835637860e56d4abc562b81060accb1590eaac6b0e6c1a8563185a20b4c06681d9222158ae274829f15fd588e1688c7eac3f19dc35e46a58d4a03525c0c54b1701585e03693eaaaef55dc044561583d2582e0b2822cac1307e485e5349803a4d22352c82f12361a92ad2c0270c42128aac2c03929d9555e26f8d48aa8712e489c53e789be4f9c6a45525897601d425154fb96ce197457f54f98bea18baa7bc2c70056068aa73c3850d7953061dd810509b2068aa4fc06f01c5524602480caa903019c2569525236151c617d91cf01790fbe3b583eea8df20a440e95d0a8cb073c9e341f7821207dc0cf543b869209ba9d8d3b105a20b5463f90eaa76302ec05e803f037643ac888938f85ce) (ReplayFast.packedGroup 6 0x11a405d881b103e466491b80d501a6592417881e9216a0aa49ca9415010e1134899816525de4bf40cb822cad4703ccb4e56a18bfe46929f1c54b28424f8c2ef569fa2625a6c7dc552b88d2136c9a9952aad3b12fc276569b806a4e8c9d78d52ad3312fc9d95697895a55bab4ac5ff09095a262c591faaa9316140e29302a85f016425f942ea8bf15d42d45347a68e47baa24c0f91a214d1e07581d3268e40920ccc19928914f1eaa48478a68f4d1c07c93c723ea5a2479b5347a262590402a9115268e22b4b4a5347a68e538479b5347ad2e20ac030803b011205949a380d303d203e41155347909220ac27284e109ce44b488f91332c7e03e4a2f846b29ca41cc893822b216a03fc0f481ad268d5a5e40988ab2d2b46fc98090e2ad270b4416455e9895657a2b48c0550a564ecab47c54b0ad55a3625f929cad1712e42755689895e4452b24c0d1225a5924b43c4e501a55a1607c80cca8bf076cb20805321c64f2479b80612c7e41cc02284af0546517ca0dd41b116554362ba950ca9b7129c25993eb223d51e625693ea9a0f0b8c12280b705de341c2608f3705660a7c57986cd09d2318a683c60d1a0e449c05b824505de0b8c01f84691cd639a4a3c81a7036e06c483990b500b24ecc24487210a524d2c26d858f0df617dc150968510ca208ca6d5685820a39ac734825b06720b34164813b07820bfc9ab54798c1a02dc12282ef05c600fc05f8823121e21bc43282a10d9a095434682350cce51e2683c0b7048a0bbc171803f08d25a0c79b829f25a2208c432860d04aa08d497786770b0a160c68382c8ad071304b40c0fb09d959fea8f9468a93f0b5405f53ff85f60362054c06f25be02a4a4f479988621d341d993ff0f314bc69789640acfb04140ce540788d601fca03567b81f213c2b3cc1b7036a3cba452c747114a568ab3bc74b0ee559d6387833eace706a40d68fd2ace3170c5f4453b823a167429d550b8e4a04cca85566f872a32aab36c52f06a959ae37f873aacd3482449e56678a5e16cab32c15f0425598e8c980bcacc31c2c19f48a5914a1dc2b2fc705067959761cb96598e3e0d4aa60c1dd29812dee3828b7aacaf1d2c93d565588921ecab29c7bd2c9f1d1c3cd5649a04a07b48965603ac064f82b07c42d2c1721d444f8452ac131cec3b995c7919a24ba352c4e70d49566613d885aab230104ac892652a81463e8c78258aa071bfcacc54ed8892565a9aac4a72c4149a62bc935524d202f2a60c7850b6d52463a6879aa91300d40309503011551fe1cc872304ce0d5a9a3d347031951c6034806b10b5052e1ce83548203052c0805425873a1c641a9525389c2494a9d8c895104104060a48101268f13240695321a46e021a96ac96900614b061d187e7248149ae25c84f28153111c05451cd8642473405f4e8581ee5242740c2950615017602e8f3f18cb03ec9954be78e2a1d0a44dc65316cd03660f688f3232a0362302c04d06860ab4137438b863e0e2c19045aba2220b647e044f583ca58aa17ac1cf019d0b0601f94da857f0b4497341398f0a4d1c64a40e78b0a571202ec5ab2c923f0401a86bf0552017488882d9063e0c941788451229e1b4c8a6948105f644e481680f32b59017609c82f105ea59247e080831d0e4b0487592d505660b5402e87870f0a1b545f38677205a039cb2c8b89057e101416440e7855200d489c960d095a138445a8c99291209b4af485c3228d017696086bf2c923f042d590eb10da020c15992d5055200d402e9139095a520464c8ca1229a1f54369914e80bb0bd402e846b09b6161485e857f228e15ccb248fc1258243ac16a803517ce40b40ee81ed0b7649ac297907a80bb13d496092d502720bc415482f52c923f0401a808309ae136433b82c1229a520417d9139205a16dc2d9807b03c6074407384a100ba13ec0af942489eb1afcb248fc10b564b04875886d05aa186c04182b325aa04e417883c705520bd42c98e831d0e3a147408c5b18ce318425687070ca6181489c8c6518be1f548a787790da61cf43f289432b4a31a416382c90e8e0ef433c889b09ea1bea960c13905e20aa417a96491f8200d411e82e7058e0b2426c86770cf2453436a948105f61e1489c902d0b6e16cc03d95ad07fe47cc27493b082730aa417a85ab2c923f0401a86bf1d063a1c191831f089a0b4416a90eb047a04e481692e7229a1b54a408785227201ec960932105920b1cad684d90cf20ffc27485b323e64ec6138918309454c8617a85ab0d7e59247e082a9063e0b4416a90eb027240b497386d50f0a00d48a69481227201ec99093530b6656fc9cec4a50aaa128a990d6491f8216ac15486bf063e04e4816830105fa0bd47438e830646113416882d521d64b9c36a8785006a4534a4091392582069c03d823d010613642b9857f059a5954a3f83ff10921fdc91b928f29da09c48ea84a2a58301ec11e85b7084a13641a182c9106a12e4a9d4139ac923f042d582a90d7e0c7c16a90eb047a0b4417a8e831d0e04e48a6867705920b3476086af06060bfc1d683bd217a077496091470afe56549a7935308da4c163c386faa5830aa401a80831d063a1c6a284e503da15f4414882b04da211c91b84a72986064cb07907b01fa2e949ed4139ac923f042d582a90d7e0c7c1688323089a0bd434a94150daa20a43c28847192a))) (q (ReplayFast.packedGroup 6 0x2202a9bc3370666068a9d8c58526690fb605f93b107d91e460e281f921961e42a88c0412a2154c62538d38aa2707442db54f38b1e5272a74c2cd28ae0b22a6fc02b03392b3602b83491599535e10280e4a9ab189c9f343538e460d4aa5ec6e10dde1872a3bd29b28ed525e39b815f06fd4f1e02393c6914b1ef445254938f76583a948c2e525210a76021829ca9230e1cae1547589ca5562a39c03b28e54fc605a93f08a771c4429d5269836249a2a2dc57d29a905560d48154a8b31bfcacd544185c655a2a1dc04728b519fe268867ea3031b148c052b381624aca9fcc4e12bd14bc607992f0989b0b9462653f3808e524a9f7c461292d08e6196823889f3119427c53cb808a4fe29c5c3892cbd08ee026823aa63f03ac98f5345885a594a954c4e12be1495621894909d830b9c76051fb8b0e53ca8f5c1ad27dd460e9e58478a23f1034b2e4eb980aa4eca759c67929ad0a3e1cd828e9a7b1c7c69e4ea9895211e274dd19503253a262c283b09cc312a49f54c798b0a07142db41fb83f631e2725c84b1042572a719c6c50d45382e0df81fb2cfa10e41164dc78e46185a6cec4bb01f6447a401c46b23d5095e4018dc704ae3a24020846101663674a748eb89b3b01b40308e9b1b3a358625d96808a5300f405c43f18bea460a193c32f065200f40db812484af095c6ce84c1100649546e342579006371c059832f065a0ca4030803525523aa41938e0b2ba206dc411881b103e21943ff883708c6049474d850901de545c2ff805b04ad0c9e02c88031b8e4aa4754803500c202cc197832d07e2131c27084e50ffe3a6c759881b10ba545c25980b90a5212240d883271c6616248fd43f180b24aa475488031b8e00d403080b3065e0cac19683f11046206c43287ff268a133c23181e91d36545c259852909120c9c9f98e33037e52f2193c5ff1ac20c9c196832927f6095e72582a304ad0fc602c88031b8e4aa47548035017206c40dd8e331cc204148938eb30aea0fc423195371d354a269ab95d4901304142e943f19006371c01a806107e202cc197832d0036202446788290cce4b741789288a5534aa4b468e0aa55301844018dc7065e0cac95485730b0a15fc7198eb30352064427281ed28814aa64018dc7006a4c0c0d381dd1cc214ac25f93c1090a392c2ff82df28ea4aa29aec05728754c4602094df2ba14aa61968329007e096292ac487009e3aa49d9832f065214242998e0b2ba200f40db935d103d24668c589192b9524ae230892a912b0bc463f480387e2200c7058051019e200c0e98e0a90c7144caa0480387e25a141f88e851b3a00dc03080b31006118474480f923b1200e197832d1006212419581a703b607049c543f185a20cb4194925505d60ba47308eb91c964aa46ce860d10c6010c0238e0b1d124c44754876f07e20a841294863a4aa3ae41748e4b05a20bac73092a91b3a1834196832904b20fc43b793c91d510fc6431889506560ca41f881a729c14aa6059832f065a018401c829f2552217443288610ffe205c4858461099e022c74484a723b617fc34694558d7e13aa92ac2d10166371c92a8d9d00c2515441192d0a8ab00d41688865112e4aa472582e71cc23ae4a2a94e91d5211842318e891d36016ca8c52a9865a0ca49545255a4aa371aa2ac32b065206ec3b783f0a4ab0b44a2c8e4b009a515474d8075097603ec92a54559d7202cc231806d29d200f4705945500823a22a74c32f065a55cc6a95459807e0cb419480bb104621941508250a71738cc9f78ea8a68b02cc197832d23321ffc26380d2a62f0b5ca8951318afe16ca893c1fd0b16070c0cf40a981e202a279bc8ef104a57423a8c7511e6e13143a896811e6d447e0259316a22b01b4a9850e3a4ca4ff20b9c17301553ee63138904960b0bc49a24751a2621d447dc80f909da2c14033911e960b1d447dc80f909da2c1488a803b239222cc40c938a8ea32c1488a84af0ea142d62719552a0e7466c6a24751960a445401d913111fa438c3a8907328b2069c85a912729d2015c2dd85b50b061e2c38d871f027e050c0b2802b04ee09d4168829b01764ebc04750b5a26251640d38b05222a23f4871875120e6015c0d890b5020a05ec09e94e98a1258baa2cd131160a53a488a4751960a445489894e908c2525c893913111fa438c0d381a9216a16142da85b70a121c74b10878b05a21d44a2c5649825200c288fc4b9223d57be407893d0ee54dee2579132a65f11b49975347894e44ce16e89229cd712bc7355025807612bc9b04e6b8552506c8e44d07839e161407695ef019a007c011937b034513be25984ee960b44cc582911f096613b2582d133160a0aa47358d0700aa11a404184ad268e46c440b886f204a0acca6dc4bf15f54d1e6838037268e41ca899c0f91a0d44b69298810a04b4094b26831ea04b0b44067867725de4c949bb83030ebe065c9c24b05855239ac683808322661b5458290e3225a21a4b24831f05a2479c076902500c2505441588b929b613aab24c2fb2c7a4092896c6d52266341c8cc88b5282a409407684ef0966536c033911e960b091415980f9160939ae36691309a0f44c43668d069cd317fc9d44d07ad3e447c25991311f7211a47358e69225a13ac36a8d0721c64ea402d86132cfe4eca896cfb922620b7489696a3204a13940308fb9006a) (q (ReplayFast.packedGroup 6 0x245e48a8917115622e423c800127d53ee63078fb8afa322b423e548f8f2a3eaa402d48f0c1e2012bdbc1a921595ed6bda81b72f6d5f3e75d8ebf06fd414e82981af0376416285ac6272169544e48d869ea60b1e14a89477f8efe4c12908c6e924215f360d281e6ada70d24b6955d5abaa3c2c0d48ef8ada7015cb6957cbaf9606bc0dd90ccaf9742c40d89122af93104c0a045078a3e141abbcc271295e5de2b69c47908ee17fc28496d2af8f05ec68657c58a5e323abe1c60f21f15f0625c968eaf7f07549435363a91a22bc41c85132ae603fc0f4936302415ef611a87fe897701d425d84a0af77042c0d157b98776106aa7bc3bb29ed5ede0da9122af6b41bc0dd908aaf6722acbd8c11908ed367603a8d9caf5f06c463a57ada7a253a290bc39100c24b74069827f242d5eae2bf81d70b69593602081bb2c9a5e9abd4c84302d55e9e3b5931aa42f05242199216af4b090416757a3820a06fc09d57a189c2139488c579f887e1aeaa63c041298d5e76198833504dd039e0e880e6ae5f0cc4b97579ba4ee1e6abccc4e71a055e5e257979589523d32bc9c0412f1d5e461998335059d5e3e334860b0d82460a9edc1bf27b549969fe926527955e360fe9250aca35944349578b89ca2202bc4d22504e9559eab38692af0f18a47594893912615c2269c4d32f0b47042d457838efe1e1c9dc86fb0a3e1524bc0c507004a1282bbfc40105995bae07f96eaaefb075cba8577b8cd21b04345557780c255dab74c3492dd15de620081a2ade305ec0eb852f2de25d429edc10527b55ba6b74935caeef15fc8bd57758d8619a4bb857738c225b2c8df57718ed206d4955576f836a02fabb6c7310e661feab5ac60b2d695dae0fe81c307764ce2b28c0412acd1e963fe87f90e821e9456284a12ca2128abb4cac510055d9e33486c127a95d96a7981a4aec7188c954520382ee480a948c1bb25215d8611a82ceaebf18443484919903a22ac48c524d8a5a4932baec72b0e5a1a7aa89c5852a255d6e78285131ea55a961a496a4a6fb0b3c99b937ca90706a4b969482aeb317fc566575785124a3abaac1e30b75323e0f18c8e9d5301043058ea8ad3f0714b4f55e38a2615d4af157538cd2472aba8c52f0b755d3e0eb85baa23f05ec0eb85bb045a447c09f570f82f614bcb87574d836e1d9c955574b8afa0552ba4c4ab2351044e089808882ff015c0bf574789ba5562ba2c2a929015d0e488882505815d0616e860b095258a2b9fc46f047e00c2b9ec3bb05dd15ee338857b11015cee14a8634ac271534b0957398e36187ab1dc79b2c76179a8e7d1cf1aa55cde0ee85baae6b0b5487957338cf60b22b98c1f92e515cbe1cb837eae3b0ccc19a92d8a16b02d42be90b4a63f5c7498f572d89c65562b90c5e32e415cae4568b2cae533b041dd9727838613640d04baf807647241548baeae4b14d41a78140ae4719a4aa952b1a5621a4ab90d48d11d65c6ab8fc45b0ac608cab8ec01d01d6575ab8ad1bf0c220b84b8a422981c2009409d839704515c6e2bc8513035a1692b8cc7370e66177ab8bc2db0ede1a4ab8ac76f2d955c4e3b185090b755c4618294d6a5ff07e41dd92feae1f075c09e570d82f607541a4813eae174abc1165709a30e4bf2b83c3ad25795c162bc8ecaae070b3c16482ef2e030fdc20182329013070c40456ff8fc6481ab7ec1ff10695bee21282bb083d5be6a8583550e3e16eab7bc45904655bd621d845eade71cc42b756f1acb204fab77c6692a195bb63b185baadd70eb40c856e9805611fab73c66909be2202aa8c66909be22129e3c03b237e184416b829f11664f1c40c9550a35b144428591acadcb0b6c3b795808f6710fc3d951fb8a4647ea686c52f1a195b8e31684a4a3f7041c8fd56e18e820eaab68d6d110255b7e20a813eadbb08fc2fe56db8c46128ab6cc54728995b5e3c085b2adab19a434752b780a60ba495b56d3828600ac13b411382261ffab68c8ab16590d0e11e82e7068609dab0fc7330e6a0c14b0f56cf8cd21b14b6253f589be189c9fa56cd882609d29fac60b0d8a19a423c9183120a22c418693f4ad9722c4b64c90f0d2551b605a946cad8f109c1e495028213042401856c5808e184416b9182ad870cc419a8274ad83158c2d956bf8c161a4aa47c047291d0ab619883350dce1bdc30b827485570ab4155837ead7b07240d1415382a60dfab5dc23d05ce4d72b5cc1e30b695ade17392e6ad6b19a48c156b38bae1fdab58c02b04dd2b361738acc9a1b0d24686430986124a629cbc2db272d432e10690cb03495abe17895acab0319a43629580a8730eb4a1c4e1d9c3a1a4a0f0c1e126015ab600a8124aa971184aa556a7847a5a9ab55c1cf0b0a16e2b54c0470c224c5c4338254ad4f0eec17382c6a62b243c3484e1dad4e0c920e6c2eb0776073470e9315019d5a9e940886aad4b04140e4847ead3f16140d05559816a5562210c3bb08415a1630882d70d1959fe30b872304dd597e06085b50f0e4ee2060c5b7018216eab2ec06f009a4ab2a57c01f295d594e02081b12c1e59368e180be841f01dc107560f8af206c42d355f18e6a1cdc03d84a4abd357a40d781bb219d57a685981b12249576628995d9291957560d781b51de9570e05f926508ed566e2bc85751e2555cea4688452bc1438e871948caad31cd425255598afa) (ReplayFast.packedGroup 6 0x41e08393fa9f6719a4aa291a49e631bd430c40a5814a3ecc07c8f30a21f0b5c12a4f31a25213b425c969d098a44648878baf1e61437e1748e84814b319479880a5221e12bc9014c63847a015c23584db0ebe53a40829407006201f4a0240a598ca3cc401a80b7014a4484a28912b22520b746a9969b1046446448784b318c64ea42ff943d2c0a1d42631d1290d9a3cc415480a52242437c15982ef0c1a318ca1e86d30ea151468948c651e6200d4ba2911909661b1c16e86691aa6510441190df121e5a849d4541f8cd258029ebc6c705f64aea857c4ab24a541b69d4901fa766184ca344e5b8a121212264c4bf1d7102960528f31098a0294b408f30814b396c052906d27ae42bc07c8fb3035203cc80f803728a220a4a0a912b283e443cae5881b232e22dc03080ff0cee5d441d69187032213242b980d507620bc488c86bd09565d8aba8ce5b01e6407c9eb90af014a41b401b80f91f6651444149415225619dca0f910f0352572c230806101fe02d440d87ff046a0b3416782d105e24b74bd0968b0d7e4742a0fc0a520da4f5c8578e5b01f23ecc0d480f3203e018401b808301fe02d41549751094e12b427591190d7e546429593c122520bbc00e848521be0acc63e84a32882274cc4286a909a2507aba8c1a92911396e052906d006e396c80f84ed2252129c1549611102620744558d5323923ecc8fb910ead1b50544138b309cb7396489580a520da00dcba298889cb34a8433b8305004e00a426d80e503324b62052ce5b1cb258fc7d9968d203e34e425380a51e625d448879203a26644a2052c0f3014905de2849582814b05dc96f9309014a480c0ff8203073e0aacadd5751ad1a407c69c963f1f6612cc88c969b22515a36b1f8fb303ae14bcb4685b5221e5d446328f30aea3160c0eb9751299e1c7cc45881b23325054895809b0f15622e0208d53225154d62739534b113346c88c4bcf89822f3ab48c4bf2d21621635791d4a8cb03dca3253d7838a4f5c0e298851e621e4480f8061221e16142da98878a1258ca3c8c0f30f2162162c285b50b6e07dc6b080fb098a060c28f84f3015a154c9ee856e8b2f182c3348461250222ac44285972ef5620e3b3876f0ea162067e58f811f9a0114bc75363808a4d8ab9ac2dd2e694ba617392e8b0ff0cc41cc929ab0fb2c7c5918683163547160db91c527f961ee36686d1229d61e601f80baac2f585c9f298778d82189c33484df0d4561d620783f905995b36b668272b0e71ac422487aeb0e3144c569586f85aa0b7487c586d85ba0172c35c4470615525e2239496b0d31ee43e08d26b0cf0e7cb7a57d180825f4405f54678082519c23e586580ba0b5c7cf58638c1a3e7ac30c60b0c1e3e9aaafd55f01a9572623581cf0b0a042c26d95c92a5a17e4251585f83da57848ca953eb0bb4b4c00f93c2b0b7022c90b94eaa78b20ac45c9237105222ac25593f923164f14a7557f780fe5fda9abc52f039508a607080e5003a0a4c9ab822928ed072e2c281cb0b691ace35982952fed6166078932a877f163c1df58578aa615b2af1c1b92bc5044e01b8112b0ab17d425158538c463acac28d199236d613e0208461016215e4440881b305d61365fe94213097007403f947b0911612633c8618ac8b0794b22584783b25912c22c1df23d9610e33486c5272d6106284983f82f65a3a601c0f3180560f601a80be8bf70a442fd8632b0770cfc0de885110f160e63f8925686830e1c08d8340b06f015c1a48276b06b572cc17910c9f1b3ec47be81ad1f1960ce7b482fb1f6d57ce2b095f2b06312a488a4d4181c6111c0704d318e9a0eca084c04d04e60e6415580710211314e6988c530b8e3502c17c1b1017160b60d782d9017d056e281815b021960ae07684f0ad0f0184b4352978a124a5ac14c07b0945533e0eb817b299d609e423818cb04b0ccc19b81f9037e0672c11c331066e4922a28c1a928a1608619a833100ae09d2835c335066e11ac835581f838a5ff2c0ec1b1173d606e17882fb3025606694a82ceb0170dbc1b183350662602ab8ec2f12e39605e19d8c58b02b0cd419994b8b0270cd419992d91d756046497873a9c7f0a8471f580f87be31bac06c2e9166d602e15a826e966f0dbc1b6833506660b1c166867706152cbe1998331165e2cdc1ea8b4ab013367c14f8e4cb00f13442d45805a336572aa13c049284d333637b86e70662091419d82e10c22187c666580385e24b62a13c335066e11aca135801839e5ff2865c58b21955ffe03797daaffb1614a9b529983324a62bfdc60d0c163e7aa47d48f1f495fe602080bf2d7b208c4879752891717fc284848a877f04141df96bcafef17e431857f58e461bea085c5490215548ebc797530002548c4835513aa2622f2283c1070285042e0858506adf30e6cb7c57f38a8e55fabe8d7d1103d5fc601a8089275e558aa3cc06728f12f763ca8bdcafdf0414b5e569780ce137cb4b57ed80720a8ca4057eb80ce3984a31d463239150ee033943aafd355cc765558b8c4e1b0425682a30c1a562caab57e7a46e5612a7bc58503a253dabf2c57521d15f8e38f8358afc317fc49457df900e198abeec8670d195f6e234804f25595f6630690f09a2f00fc68b57d78b821a7a054c04f098202a2beac00d27d55f4e4fc824d140d463e0da833b231e02fa2cbc59708e9))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c87197f11e5d2c2e9ca8ef887db0fb40dd81b504174204b4d8efe8337042cbda83ec821362040848bdb0215042687080df9cd63b6a039c227044610e41cd83550dc2505c36f972f2b621c8c38c86e524725be411e950b066201cc012802d295e475c0cd8109051231fc33b86b501be082c5ea8ac9163a2c7cc3e8b0b2f6a1a647ef4bd58cce0874113844d0d7e490c2ee84ed2ec6129c61d8bd51fb24e547ab4bd5a79a4f540208ed6841719dc11196f9043a089c276855d252a4e042788c3b0d7e017405290791e7a45247df913f006e4a4206fc227043a037c111820b17aa4a545e9c55d09d916ae2d582db05ba3eb2105c5bd2ec615a425284a72f1a042c16e8faf1ed23edcc19961680e70874111839b06aa1c8c21c86df2e5e1b84ad88227282e1c6437292392df208f4a8581650662067c26c857300e6162c1058c7f27020bc41448295106a0bfc149827300665d8c2b484a5094e2f4cbc6810b05ba3ec47d78fad1ed23df47db948d0166480c454578d85b20b6c5edcfd31f0e3f040dc987097ab029416c82db1fb12f4e61d80a52f1a2f4c0dd81b91f092f4e5ea8bdb0b362f4abc6d1691e9e5e6481e57638aba128c2a9538188720e5c1988733088a5cbc1208ca9270159260989648850f0a2c14340dd85120374c35575181d647ba261c183098602b2ba3c767263557f605991991102034c2b995fcae5703cc278467f85a219fc0d380ccae4b03e4b4e54cb8076532c96840e9809203a406556d1af7a0b3ab40c261073159b605191f0850f0a1c01856598eae1eb28c0c6112301575e28995f6a6c7178cafb425b85120c2a129c1ad26c5001e12d800704a555be3af94e8aa5b0a841548f20a4031b8490055238dea1bbc2c854d1af0a2432a4bc0611cd700ec735545381ee4caaa14c52f2f554f16257892aa70f162c254917aa60700d4a2992a8a5c7186c5b252c581e6575a902c1d7240934c644e88891a6148160bd94cf2efa4814115840d072e10f422f5195a98646546a2520b8b165e32027c04f28511a06058857509ca1a028c0c2e32fa144be35685fc89ff182cbe844fd89fe13f40d15129b05e06c45f25123ada2584288fc7210a7e1bd48f94779ac4e49ea1ccc3992cb11dd614494968daf1dd436b877899b30e74b364cd3885e482a668c261284930fe3f29872987b0f0c9be4c3b9876334461e85cd19b130ee6698c3b0b8230fa669c5c30b8e334a45ed7df117912de02784b700ea02aa88dc2a905423c6a888c7c330d143862549522a163118cba3506f80ae5c92810c52f223d3ed627391809e670e8cc1c43418e220d02698c4311a6102a6bff80a89cbf02d49624e5d89be55ba23dc4d92a59042e0858d3908f644bc25f84c509724444799911b00765d12631c75709b530ce1548ac688f7042c23d94d11e6511ee619847b223612e46314c69a51e47c42b84c639a72042a619c03b006e4444a17906e88f70aa48d88811116a204c4558847103a12b403380831866029426e84972b9e150423d4c5f897e4f0223dc10b1cbe397407995b5060e51dcabc8c5f08ba11ea62fc10b01e608cc11881a703d207e4858857d031a03fc837963f285e4814c1a8fb488f70e8c8f0856f0ada2c1c25f85090c7611ec8884c33902e21bc154810b1cbe3974079820529ae56d49c3830705e255e43a882310da21134191410b98663ed4b1f906f01f2408408584b92236138425f9111098a3ccc01d84a7055244548d8826d225e204c40881e911564664a4692e3224661748584c33821612fc88884c51e6600ec25c911b20423b0c87093a31026204440e919901760b44ba84441895e4fba134c81b2b95042e81097a1225202947da844105de09a4085911b09da30cc07d8f329867438414f8083056612b462d410b9f6a0294220826905de4384085911108d21394b458d1b0d7e03ec7998061053e557c17882fb225e581497e92ef05660e140cc8c6918be171c619444182164444a17906f00b64f049d991230a1215d4ae895f71036178c8cc87512c0a44bc8f4941522363584799410b89ca02cc72f8e5d08c2010498195cb058202ec0d390e105a25a047998061278a446cb9588290882199c26c8679110a51d42ba90b12246042ca96444188d608f41668c7f09b61104a538c632f695caea0a972b25b94f1602093c52ea14c0e98196811e654c0e40f923700c25d8a894d7a11f6a408427680fb1e66018498191112252207c91b9763855212bc96151299cbe3974ae5912925a2069c2bf82d118fa4d3c2da9353047a1c7428f86fb2a5a4f42981c4ed01f63ccc01a942f20de5d8cae891230afe4c0c9e081a704d202fabb1c4ed01f63ccc01a80611cbe397440f923705524e8c043911b02ca200cb47801d2ec61222c46c1c12c81622e284988980c258cabe5c0ff035a586abd0c0f909d95d8e290853117fa508403f85f528f651a42c4934ca6430a7c01a82c12322207c0069320adcf1d7c37d5129a246572c0db9128ab671e7c35b53798afe56ca971c06101a635140f480a526f24b8cb735751a33a47a4b95c2f125ca44bab73d06f291a448ab00c5c3014952ae03687a30d761adc17886232955528618395b528ed514622e94a0a80b19a42718e32a407118cb73512b88d24bba894d06f2d125f2a890c81b103e22d445692a90c7211e288cd72b103d) (q (ReplayFast.packedGroup 6 0x22442764b15ab8e59da04ec03d01392bae9749323257219dc21d8289106a0c2a12fc40908160fd41e3825f0d122bac0d0819d09b2574a575c0b715e20d243bc425f96de2cfc57587cd0dfe1d2c1da962704bd2c3e039845b24492bc68459673219922462b3889095cf6184c318fc09123089c2ae864f00e6102c206809511223df410e84550bbe2b9c751972e95c33a9c16e8db8912301cc206840b012a1574327840907ea0f1c0b2821d0306033425f84b9161622445708af11daa3f4c7e38baf1f792bc616e8f51207e4504b4692e90cee45b2570cb1716462c3c5908ac9162a2c64570874b0f9a56bcb34967091231de4159952d15e5024e61480928cb7224432d859f0b362ef2448cca7196216745e44779b0de3f4c16b8fa28dbf5fbc1df949c8cb72bc45df464f80e6102c20685bb051e102c20683f50b6e1364974410982b204a204ac0950211190e32181b1035a3e2a321cfd70352423a0acc15906b606241eccad50f9a2b6a1adcb450f9a2cf20accae90f9a2bba094cad916860624576412795aa1f3456c409d836e5744a6e812681273094608859b183101ce0398093013a0a240bd8c212c69027691c839b0252089c039815906b62d14113807316860274113807307b22bda1edc7470b8e10dcb1d43d9844e01cc59e80730736024c1b9845f044e08742d08ae30f6e328c49a88fb0bce171c1cd809306e6117c1138073168e1fa432c8b4086b705641cd809306e6027422f87b7043a089c1ec85a10e120f6c3a5825f128624f44988889076a0d6c10e822715d90ed621783b486b7328c655835b24f6062456f43d9844e2c240bd839b044e0d543918b710caa2dda0acc2272a162d6c111950b0b76089c5ab809d0736024c1b9845f0f6e088c10e80732a16167c0ac8c551a1e10bc0c483db0e9649ec85688912cfa25141aa86fd04bd056604e859f0736024c1b9845f0f6e0874039950b0dfe05641c986550c920f6412f894312621cea1ecd50b073629146848d0b0e462eb41aa43d78b8e10dcb27425f87b659da0accc37190210bc0c483db0e961de4b3b412da6b6179a04ec39b013a04a638c8c2a813b4954111822702b1024e039950b07360cc47be8cbf0dbe0ddc21e8b1f025a04a4611822301261c64912855f296e0d543f6856702fa4e042dd82b504be54e404e83d70cb60f645eb425f856a2f6c60486430c9e2f12049c12d044604a458f8093163502765dd8be1061a2f42049c39b056247c404e80930146099c12f8bc31a6e194c4d780309a6f26a40184bc3934200c258dc223163e2f0c92a8b1b1a6e13a40ac525587361c8c6154bc3963e088c5e1839b02f60d54371968b0c652f6e99b8bdaa47305ec91c4bf595a61c0c56c43d9985a0f645fa4d43a4ee4952651c39319552f6e3198bdb0c61308e111822702f6505cb1a4c2184be09841634c099782302432d8c20981f2c6c69b4c0b9816303a58dcb1b0cae52ea58dcc230cba2f02096c6df087a01cc09684d904460682589cb131642194c58d412d997e01cc6a1812d1945351e4a392549a6f34dc6044d43997e01cc36f843d2cfa328e95e9634985330a42ce859f1a8d30a66a185a11a9d2c7e0d386df087a32fc039822702f62c7c0ce81a100564c4a58fc1a72df258d4986887a812b069c58f809496c73c4476a81af1e5d2bc665185a119612b9e6148b6315e217045734b638b86171c5b146df87361b7a65fc39b08761b7eb9786df18550a4e21d82932e5d04a61cd8129197d56c603f96e2a0a713542da4f8d82f621ee43d8f8d20a606dcbdb4f8d90f63e32a5bc7f1244952be0db906897d317345f44c2b82f60d52614cb6b16ba17345744c27984e4e940854c278ed61da48a04bc39852309c5e186411789309e32c8c2698532f1c615864518514e062ef8b1d0149302e60586470cba2f0a605cbbb0c92302a8ebcbed0c8e2fca7cac4690c2d3df6399843f2e5d356e21d8735052a5cba607cc0f178e192c6144bdb8d761364a5b934a97ab17fc5ed8bd490f7356c43d8f7903663e0a43dc1ab10f5356e0da90529a771ee465943d787ae2edc5e483d917650f5e2ef8f9518760fac1eb8c889a6f2eec32a8c0e993f305c64f4cbf86aa1b940864c71836a41da60bcc170c7a195c3298cbe982f305c323864b1971305e65a865d1ab52eb61488bac982b135c01782ce97b7195432689ee97ab27c455b8651155101ce039817b2c692ec62d0859f14f92eb614b9648975701e40714b1f8b42167c5ab464f8c7e195c69d46438c9e190c322865b1a6d190e3278c9b0c8632d2327c6390ca2193c64e407382f601ca58ecb1d163e30542e68c1e963f171c2e18c16963b2eb45d585c117612c2e03c80e083371d54ad84109812a2b542cd8ad2812b2b6c5ad859d16d101ce113821d08720e6c1aa86df2e5e1b8403982bb04464dd413082d1282e56c437186e52a16113419886b502124a2c0cd8c71004a01e403f819f0ae613c435f805d09da017c253809516163dac7e18fbb01663972585c0b1272a3d041f6ce5d1e710426a85839b06aa1b8436f86e506621ad421c8227044601cc15d826105a2505cad8972f0e321b8c91c96f90672060c21c8227043a088c9ba844d02ca04240cdd28b1a3618ba084cc71004a017c03f819f0b16154c2b4928b075a11143f986bf094e0424020819b07da) (ReplayFast.packedGroup 6 0x189c1678def0cce13643bb90e11bb25f6c5e7805f1b4e02c48d28907116a232c440849b0d3e15042e487930bb2379a567cacf1bde2b3c1b7836d02521afc1b1837115da0aa40308ae92f9d2bb66cb8acf95ca025c1b7836d02520c2c35f8acf15da2bbc6cf84a51aca19a434689071222466441291b7000202ea577c33506660aa40308e6b15d23a2c6e4969b25a23a7441184b3121e128c167801d0cce4d92576cdf51ad61ddc6d392d115d7464c8d24acf8252025c1b7836d0616603409486bf04be2b3c575860d1c9a33e45744aeb82522b3c37386f70c32097c19a833318d60bec1678d9f0cce553c7458b0109d2476a567c6e70dee18646fa8d6b1baa19a4ac5954f1bbe2b3c6ec4ae582521bb2205c1290d7e0cd41998ae51b923934745840b0c22208c48794d90d192b9617d84e70cd21a8c48a881d2502102c6d593171b5d2b8e0ec964695a703e4b1b409782520d8c1b782b505620db41858ad3012e2b92569c36306de0ac45698265166d2b4e35f812905360d8c1b782b50dda54949a18aeb15a62b8cba990e11222377c4388d2c95d74d0c1b7836d06c60dc4be78e8b1d3a182c2548b532c5203dc6e44ae985f6139caaf4ae5866a0ccc19b8b3722f20b3a569cdd915a639ba571cdef15a63a5a570cb6d16521a745b94adfa75e5d22261c04d2d8503d607a84c295b738e414f8d7a83a70f1c37986e70662076c0e9878f1d5638343b7833b18f52b66199833115b20f34c074ad986660cc45da83c9176d2b4e03684e105f6557a0accc93197633043f8863b198904c61998331263a0ccc19883cf07c231ba094c15902621bdc373836f06c60cd419981291b2e1b4c15a925705522b4c30c92d90d5e10342748c9e95a70cc4976412982b204c436980f902512b463068b0082530d8c373925706de0ad4379836d06622b44b1b845f0f1604a41548b0715ea2be458483e10f9e1d42568c6f70dce0dbc12f8619160e2c0420686531aba18cc2598afa959f12cc8ed41299b4604a46bd490992ba557c02f92ac82b31bdc1b78131284e18cc37386d31d0a03dc5e7861721be0bac1b1836f05621b9c92b86f306da117c3c5840d054205640948e388baf1a342ff934282633194098440b9aa661e40208e3a82b30a8472741318da6605435f81311b82365c6f7981b23a104c61b1836f056a05642eb8d651b465c7495d81311aee35ec173840a8baf0cd419989090bae369a484c061066a0ccc15498030c9f557c18f84cb2ada21aa0acc77702b212962ff860d0c1635dc2528d8082b3018419a83330552193c26581588eef17fc306860b1baa12946ec464f8bfe0cc4306860b0c9e09c4b619821094a00cc6ff8daf1d225dc41738e528c9f0cd41998dab0baf600c8e844a580b65b0a206cb07160618ec580440bb02a2cda1dbc64715510d6e0ec91f484bf0aa41508d7682b3600caaf41318ed2114448486928253114459741279046226c48785092dda1a4a084c5d70896057c3d886f10aa5031e219814910f901ce1138072813b2d9c5b487b916d501ce04e80730812102c1cd81092c6e031c0988840821301cc10e864f161e02741cd817b108204a42ac855d28fe116c20583f5081a0f1c09381590212103420483f50816116ca3f83c7024e056412f809506b65ca47c9435b812a0f1c16e835b16ee2d5432e8b0886b70d6c3e68aff0cba2d421adcb4316b21d2c1db87092c4e1dda12fcb23163e2c820acc09502b104a604e817b28fe0e6c420807308b608743278b0f08160fd420683c704be0254093812902b3190cb9490d0825304a45b48b7716c22d14577815915a504a60948b6715fe2cf45748b5d0e520e4c3dc8159065610bc3a5814f16d649ec7be9599111904a63e68b4316be04a45698aec824f2b3c0938ada84bf02740bd947f00e6116c10e864f161e102c1fa840d078e158c252825f15b21974563425f84be2cf45a18b4516762b8c1ad859f0b86190c868933922d5097e12f8adf0cba2bb212fc189085e2b4412f94fa95a32bf432e8b5e894b2ce45a78b5115ca12945684ad3885e097a567c09515a62b1c56d8bf515b22b3cb3b95c71945226e020927108f9224623684690b6e14fa42bc761265d2156234861e89fb10fc3d843d99826306c2cd8c2c851f01b473041239f1e3ef40d68f7e813b22442b28891051e04cc28480730812102c1fa840d078e05941138b410246158c2ac821d08b6027212fc14f0b860f6204ec339013a097c5b48b4515de2d84252c5c3031210bc0a783d983e6215c42a88df1116150c36d83b484bf167c5b2889b16a1027656b8ac915b62b6456a86890f9a426404e8fe0824701cc205840911220a3c1138b410c9e0fd41cd8331094a048c5708aea82471294091807308161024448828f044e2d0409987250c9e0fd4206805b0a7e087422d84fd04be0b741ec425f8816103456c8b7704be2d9a1eccaf107b245ba252c2271625048e59f807308161024448828f044e2d043278db911221c94147850900e6102420583f50736059419c833126464ba421d8d5b052620d465486790cf65cbc7b78fd50df60a2427e84fb25723e4c252803301fe3f1c09191e9233220ca5a0c053018d2cfe113889102660a3c32780730816422c58982dd282e3e0a589c8910ac601cc2048b12963f1f3458c4b1ba28218348734891844e))) (q (ReplayFast.packedGroup 6 0x22525a3c5092d292bbe3348aee968b0b748d289071222466441291b70002354a5a1c2d7053e2bda5a0c7e70f5d0ed63a583b4967f07b46a2857d1d352cf6b0c8d4486170a2418582b4967735140f6857d01fe609c4144b3985920b2c12183bd28d12cbe0f4930f2ae521168f588452795040eb5d810305552cae33d83bd25d1161e2c384da8dbf0eec16682430dbd2ca65948c05180e1f046004b29965230c43e48c1c96531f0c3ed8c1e964f522c13b4b0f80822c3a58fc6c70552592a589c4e505f61e54353430b86ca0c2a316c07f0c5a128a587d2532c192c1e0309611104e46da57ec575287a1d9c2f18af9aaea243257bc6c52c952bd617192d095df1b04a204aeda4c651e2572c067225a022a570c0b32f150f6e2cd87bb07b52b7e08b816b24622dea252c3e9023a129256dc39515b31bfcb044acf871e567246dc70317d2236c39d49098fb624224a7c3a324ad250621f939892130e3c9198caa91c31c0c27b88d091b3052c02b942491af111ca2345d78b824d142eb854482a7111c0a947778e160f8419e46f98682487c5f546f78b12176234fc42d0f9205ac3cd9277107514ee1c187110a760f7c46c880d067d187e0a6816e8c33173421b8be92c9e175e470894e82971c640a543578e320e741ab416182c22e2a2e4c14917d516be0a6816c8a37101caa6425d85160972252c709067e21e440688d7128a146c36d877286e312ac6a443358972128a157c66909ce233a156d19b2d0d074e0f493e2826312fc27940c586de0d8c15a82ac80a3031402882d106de0d8c19a833305ba0b540988e46818b0144168836f06c60cd419980c503a60abc6d58131966e0b3409884d72cba0ad2157c05105b60b4437b86e706de0d8c37c8e85056a04c412f8e390c322cdc07680cd23b261140f28e3b1aba14fc6fd8e410a2632920e9c05105a20dbc1b18e471b8204c474282b4818b014416881d31b820b4c0858b3701da03120e9c2d700a104c637b86e7066a0cc4137827100b6185a094c6bf288103a64a092d0812f1eec9c8405180a203a46e081291d76025c35f86f706de04c431b8e970c4e05646cb80f1261225b4178965d2576391a0acc0352e8904c602880e91b82025c09486bf0dda5494c148d9709d25abc8e840e9812e04a40ac8051026204a463280e906c60dbc04b812900a204c463282b50dce1bdc079969d0c2e1bb435f86f306da074c17894d701c61ed400e82ad1aba2b820e9d1d11b0e43846c0413182521bb404b8dc9026205646d990e12d3a36ba0acc6ed098504c61b7836301e213a46b282b530520aa46d98627095a3272074cd9f2d363a72028c09701da611c02840c583b20332028c36f012e03a41b180ed261a0abc37b86e7066a0ccc06280cb23b20b34028861f0cce04c40ac8adb1c72394c3088c6082b30dbc1b182af02621bdc373861f0d7e05646bb93d51c7505660ac829f1ade33346c041598662318462c8611067637fa098c3311b2e391c0858e07053e605a062c36f012e03a41b180ed261a0abc37b86e7066203148fa91ed0c3e04c46cb8e470216381c02e829f0676183c63b41318252025c074836f06c60abc07691f523da04c435f866902b235ec9ea8e5282b31bdc373861f06de0d8c157825f06da0d8c199833115b22ee422f87ef0dda35740ac8bf107d231da098c6f70dce187c1b7836d06c60dc419898092f9e39347318e0d1d160cec3088c76818b0dbc094809701d20d8c076930d055e1afc379836d0df20dc4062906b0b9200a402f84a501ca0bc415e84db0262113422f931f03b61fa42c88d390bbe097c2538541063a12fc4358869250222d42d785d72f9e074c72645d7892a3a5cba98e6e8b5f398c9f58e56826316bc1b7809701d20d8c15780ed0262175c56d8af88baf025c0768b2e826316bc1b7809701d20d8c15785d704be04c22d7c6f30dce16bc3c745d78252025c0748e631af61a7c08544a58252025c076930d06de031483580e906c60abc10c86f70dce186412f85d715f2097c199833116022bdc57a84a50792398c34fce572b1638e22ebcd971d763a5cbf68e468b9303141b780e906c60abc07692ad04be2562074c0ed0dee1b9cbff806f01d2012495682e90c3e25ac2e48d5d1c8d17266ae860f00b9130e25c9828898312ccc14440b806a2b7c05d40f58c7e584204bc36f06da04a41b1837101ea5f3c07a86bf0252025c5728acf2a4a17243bb836f06da0c2c2058e970c4e31b41508e471b820134156919d1052121ca17881d1d4a5744703440b8d7e04a404b8ae5159e54942e4877706de0db418580f7098603d45728acf2a4a3a5a07ac6bf0252025c5728acf2a4a17243bb836f06da0c2c07a84e70816012407b84c30bae242471f864b055a130459345d781ee2caa261c6271655102e35f86f70dce1a7cba985d70c2e39bc26186270815175e33485d68d3f241c48888cb30a22094c3b8001017636ca07ac36f06da0c2c19a833315da03d4026979d059e199c34f40f5809203d41564aed8dee1b9c30c8e4d05421834635477786de0db4185833506660bec59b82cf1d3a604c333869f179e60347458e4d09525b1234fcdc92882393402684c305ce0ab42ff8e6309821a3495989111d56209494e95631c1917265728acf2a4a025c1b7836d02520c2c35f8335066637d46ef846309be) (q (ReplayFast.packedGroup 6 0xe545ef8cf719de1bfc3e6859f025a1cea063c285018d0a4635583f7087e1fa4611829107120e545c642918d560f1c1fb840f082210fc3f48c2305222b6c6778bef18922fcc5ca4adb878e2b6c5f18bf916fa2e9c3e68b7b125e24d443a880b271656e41228c2581060aca56dc74515b62e345cd87050f9a167c3b9894315bf24c45bd42918eae1d6437787290d56104420783f7078e10fc3f48c2315be0a446898cef17de31245ca8c2906521c1408b827b052a0cfc6708bb7818e21ca148c7570eb21d1437786e10de20f1c3998051176e2b6c5cb8c29052a0a449be4adb95b6314467b8bf382922f7e382925a976f1d5c3ac86ef0e522f8c5fc8b7d17e62e9c19487cd18522dec13d829517be24b256fc7450e721aac208840f07ee0f1c21f87e9184630946158adf0c922eda56fcadf0c922e1a56fc14915be33dc56dc7cd0b3e2b6a615c6ab07ee19246424c25984a30d256fcadf0f9a19246444b5782922d5a355c43f0fd2308c35587590eae1d3c3708225044e4b0426d802d004604ec44884e90ae130a635683b10c6d2f7e0638bde984b192462746ab8fd210fc11298730f5e087c61286ab059e4bf40109640984b1d6c1c291870f5e19dc96b858b2679308e1cb840908bd308639a829506fd307e35b82950d753076a8f93668bf717ec319846f00613066a0a82fb09ce5472609c26518fd30466a188f48baf05342eb4c098bba154a600c56b24fa15ba5d1c7372de523f678a81a7015a3bd447e8f1105ba2e8c78686cd0c1601046a9889b10461684b644ba3815a50bc77a41538512054a47ecc0111fa1afc5d18f0905aa14bcba787631e2a301630897430d2523f678a88fd180350bc78648fd97463c2447e8bf1894e13aa5d1cd751ae65f1c7858bf11e1a0b6478a8ba317eb13ac253892297473c54be38f0b05b235cc6ba8bf11e1a02c4297974f2f56414c2da8f13045615cc5fa8f170da62e8c3c54bf58d7e118433484e3238d2fc69ef91fd258e499a5e8c0411aa508ae2c187530b71060e3b1834905ce4d62057c7b50fed02b605781a9036e043c05b81a717a221ec78880fb1c5a38a40c184c5015a08ac11984f30536113422c843d0d7e01c4053804d21420b549c982c097a302bc0d4803d021e069c5e882dd18ca35ccaea8d7510fe2fc40798d531dc2208c40d881f121e246c4568bf51e2e19cc60084a709d212e49298f0e980313ac35f8c010d261d8c2dd85090a5611f47864c018c1618347868c5f1e112fd633486c505f62d1427386a30bfe614a5f8c4ed094e12fc8998f0c97b746643348881001e46da5e8c1a9015e319478a45f185423ee2088c635242a0a5c07140af835200f40da81a7022202bc2f88ff901e6346c855969b021517c65e88dd11b9e400c43f8d53103e22b4b4d91c91ffa3feca8c84b90a5600742f8848497a303cc276972b1a3601445e895b5060e2f845ed8e3097c351dcabc96f697b75a6c7124bd184721b54b8f9736912b189ca899478825312bcb1040af835206d4088812918be02bc85484af2266042a057c1a7035200f4088812918be02bc03082a917b612bc8998bd10116431c284881109c2102ca009199112a03525edd0b72d3642f25e8c0612c5921fe060965f0a3e1dfa057cbd1095e069c08880af098e5a2c028887f0252018401e96330552142404597372802204c11c88ab0c5211e42ff96dc97a3069c08881a9015e131cb45805110fe04a435f803d18be018485e8d5305ba206c40f9199246e46dc85f862928420aa49ca90bb010e1134b0a968697930bc45e2c2e725c921febc180c0815f129c0d4887f1c5e38c40d381a9007a04440948c5f094e21fc25c8061217a431c27096330552142408c840b2802597c68182d1047e02ba43fc061007a354c40f923725e904a608881a9036a069c43f8bc517922f44859810b097e19a409484ea97a314ac25f84eb192a1b525e7c52b2e6d2f260da8bc9021604445e2912b0afe19dc0d381b5035221fc03082d5053e2f24869852b097e13949d984eb2e6e008435f955f05e20b2420282ce9793069c0da81a9007a044443f829f05aa2f140308af51046207c43292370116021c2538117000e17fca564bc5834e06d40d4803d022221fc0308bc505aa0a7c85e8af51046207c4329237010e045c3068006978b069c0da81a902223b0c43fd09b10fe4274a4b90a290ff386470b852b097e4ecc242965f003a17d485183352d36427a2f8c5f50669131e39b8735093d08e63c286d4822306dc0d4803d02223ffc86680f32d3a42e4a7e8d52822306a40db8111219a5a6cb4590c2822301840d481b71c4e38ac01e810f016e02c40d386bf05522bc416e8d5323a24e5440d881f05e60bdc2269199246e021c0b2816902ce0444116887f03d2034c26384cb0ffe5104ab585f104712efe16a8b1e9773354c5dad19b236d2eb616a93209717355c6ac87cf1a512dde08e833e96e704742ce983a96e35f2409e41df83be58aa593c2e9047a2c9c95b4b6f887210ec96c4b6d87fe0b325b3c8af238222c448781b90ede16a4268868a96cb15d43b394e296c31c7c1aa4b5f81fe15e4289948d115222bc8cb8839238257925aec75325c12d6e1b9836505692d660ab976296af10bc93d81f310b2223a5aac4292a052d4e2bf94c096a315d45704b4f8ece4ac4ba3489585a2) (ReplayFast.packedGroup 6 0x3f3c76e8baf1fc130a623591591eaa019cb194b5f83562d7a4d0c93918ca11bc234802308da11ac7a18fc501f258fcb2092d303b213b429f91450f1a1d442b087210552453c3b78aab157a27cc31d925d156524e62848023005a2684b878c290ea230b463284691e8611ac89e893905b2521a616c02d00465c3c6148751188a24e60d38938985313540ee85b718523194237846d08d630b43bf8ea11b4a3b14255962e985b13540ee85b718523194bfe8da31c2602b49e24c2988de11a42368e911d261dfa4d0cc6508d211ac4d08c29227a3d0c8a28c2d03aa41fc9d695d0985b26846148469228a30b41e3846d188214fc3928717133a26bc5bd892f10ea30d49c54c4188d2008c016817b02760d248778c3598ca11a47a1803508d653fc89e4c2d88d23a4c74884d7034e06dc0d8907f186a4302614c9a1016e142463284d5005200b42358c2d034e310461491590956462c4549199188e190c868819f258a07a4a9f9042988f11ac8ac8023005a05ec09d8349293643f2614c1a7004600b423581b70362311c61490c902f604ec1a4949b214d311e28484d709aa00a4016846b2a6e067c962811f03d2311c8438ff5095654fc937918a988f00b4893846b02f614d4b52932f1d423adc7288df900ce1374a2e80d29883069c26b8f551b4a368c0db81b11e0e3c6461ac535023e4cba616c509278a30d449549a18a1231942358751188e24e46208c2d134245647aa84ab125530b602087511272142469c84a7231622cc4128c2c98831d4449c8c40988f069c2848c41188b01045cb80bf103e22b49e28c3523153106632846908d644f47a18035172e521261bc2e50ede02fc8e185a8986b31942359794985b2e5c05f4b5f808a2d7a615c71b0c2d30a6056905e934324e41e3846908d62e5c61480bd103e48dc4d0913d27463d0a4d0c0bd103e48dc2358041134240ec9b68ef2934302f440f88ad246e008c016846b13423d3403084af27de4cec84349a18952010405e8955134213a489089ac985324e407d895492731354234802d08d606d40d781bb185224e4615819f03d230b48a2915900da1384618c04105b2510c05d4c2d805a13540da81af037630ac0d19537004616dc3aa85b50e3a4cbcb878e149857008c01690d12e1e417a614c1bb035e1354234802901e64b1486090d109da129c2da85092c7124e626a802d20863fd46fc8939200d2fe615184af22452fde3cf87fa97e706d468b45378a5603ba292c57f08d214dc2928c1c97df2f9cae04bed8a2662225f1c2a92911168e2ba85e30b452f7e056925f20ed2ede60f921b0d6d2e9e79b85a89737577c9e54b998e6215a25cbc2d90ea12e563ef921306ca481a5b8c14116e250925c9ceb923b614242ff92b10b512e4636282dd15d20bec00091ce971f0c0c33b82cf05920ee41774b8d8fd61e3219ec8770c1a0cf25c3c4df27d1054e1d2815297071d3c38987df0f15181611e82e70c092df63aa878e96af1c5430b48d5887a10ec07245af829210ac43e451d89ee16bc46a851c96831bfc3e6873a95b70e1c08b870b07d24962567c7ed129d223e2d891fe8df3053437c451b832a110c28d4879882a5a0236cc14f0b861f6c567838f114224c446f86d890a314ac2dd46d98a861b6439d41bdacae06f4428888e8d571fa404c89410ba2089c274856f0ad6179638b894e8417082c7c145c998c64a32148d05f015a3e6a0d0d059015a3e4a04cc43f0fd2308c35583c707ee103c2088099043e068494987e9087e308c355840f078e0fdc2088099043e068463187ae84bb0e1cb3041a1834210fc3f48227089a00b4011813b0b6e4bdc3d987af0dc21d14448825d1316271c4d38aa114fa04640c48bb120b109762de85b7004600b409d81a104ba0a442ce85c9139e25e44dd8119070e1794b3045c98b3a48d40c4897f02324162148c9c3130e0a1e0c48b5684bb25dc998899d1362268c1c385c90236487cb30412d823a04644bf4099843e1aac208840f07ee0f1c21f87e9184604b404c825d19ea293c6278bf71a3a0ca41c381172cc221cc143875918c50a1ec3987af19ca1ab468c80c78e5a031a12ec099087e1fa43558411081e0fdc1e38c2304ba0a4437e86e10e2e1c543d898730b7a21e40a4828717c633dc6778cf119d6167c08c923b19da156c31e8ce8850f052435583f7078e2b6c355840f07ee0a1a56dc38706521cb46848ce324c20a145db4287878e18f4274828690f31c5c37e8c4118922e9c6288c47070e167c93085e590f223ec2f242918fd2253a143c38717da341408b92232ce909763f4843f129e1bf437087170f5e1ab46798c4b1a160e1c930921f0b910266096843f0fd2089c35583f7173202645cb86ad16821b844a740998fd21aac1fb843f044e04b45cc8b9518462e345c1840f16fa10445cd870b0b3e0a445c780990b7a13f437087430c962e1a04cc6ab07ee10fc3f4822718462e345c1812d1732103c5be841117361c2c1d18b950b3e0a443998adb171e2e6c5be8b950b3e26045c680510b7604fc5c8811d211215ac99c854d02b60dfc3258b87050e097404c82b295b71c5c79942918ab615845c98b91029e170c08e923a825b10fc3f482270d56104420783f718460a443d887af0b7a1ab40968b970c8e13a45c7412d878e13a48eb812d0292312c3238c44825b)))) (q (q (ReplayFast.packedGroup 6 0x24e270ac0cf133e24e470a89af1c2f1f6c4d34e15819e267c642893908de11b439889a70fba1f244d689b31bf301443bf8b829bab135438b88909a5324e4011802d0276050c2b287ca98ab00bc011871b18a910ee26b843b2f3d30d63418a0693ab008c6ea436781f24b4a067c93909aa00b40678367186a38546fc89d508120fdc20881a309aa16dc2348023005a346492481229a3326c44d787cd134d27564ea83670daa11a470a80cf186a24e426b802f1a3234a416492e90d620fec3dc4e158746484c1b38e15081e11a44a7871709aa16e40678c35005a0fdc0d18023244a050c09189549c2b253c38a9225019e0d9c61a8469005e008c13b8d1909e234a6c3698649a33033c4ad4bdf88de11ac68c4367819e275436a83670d625bd41d18d2917be0e841cb836b06d2014449c87b90f1a385426a846d08d615b482982191811385626b846f08d200bc01191f3249a231c9e84d299272008c969878d0f710d9e237846b06ce18cc4ea86d517be033c26b86bd258232044b64bdf88de11ac92e8d030da92756067846930f625ba067c46f08d62f7c06783670c6611a4c3d89d5155e135c0178e1530ce34a498c4e159a1631bc5538715129d2756237846b06ce18cc49c8469005e008c35586d52c6203e4681843b2dea0bbc61183a304ea30ac3dc40cf97be11bc234802308d6385406784e906ce0894b2086330b5627544ff864b1411033e5ef8469004661ec1128a0b019e16aa70acbdf09ae00bcc3382c89c2727cc53c865715553116553868915712f565ea8c449bf711bc234802f0046186c30b834b04dd2f7e49c84d508d2008c0168225043e089cc3d819f17be1024208813b0b6e37ec62081229bf713544d689a7136202643dd89b297bf11a4c3d89391c262f7c4d689a70daa135c01782c9059a1ac41fd89b30f7626c25efc023019e00b426a819f08d237ec091cbdf0245384e01184d7005e00b46f3813a9bf7135426b802f0b6e0fec1664df989ae00bcc3a47b99bf237ec55187b9154137ee3e087cd158137e655e8abf0f762a7a6f3c3f505990a1e4e389a7148e0a1c4c54dd5819e08940654dd188de11ac35791849b9f5f4c124824b146932966528a789b57368c6d2cac10f922a826d1c7d50f7a2a8a6c3cd2d1af72af43ed8aa09adf1054bbf4d5d8fba1f244f795a713ed356e55f87bd1579356622592069aaf117c6a4c3fb08220b326a1c7cd14b534b63e787d5153d34a621c82ce9a3b29cc92e89de9a331ab43174d1784ee56ea1b3c36723bd31ae237846b18d6297a689c6570cba2aa2687c46f08d62a9492e89ea99c72ac43268aa498df31bc6718ab69a1718e431f89ee9a131ccc3a7932e9a0b298c31d8a5c8eef0e0c3bb4d03b0ce490cb184ce9955618f453c43b799d20edc5374ce98c7a33a267cca690c7a29fa28eca3514fe263454683870a3933de08d90608a3b046c28e46498c92192c53b4cf58b36269a666cccd13fd3206640895899e711a42358cf19f7633be3138fc299db11a4235910b0c4e444a675c7150c3933a631d8a7697df00bc0118bee99cb2f9c1374ce38c9227ba373c3630dce495a670ca770cb2277a666ca0d0c8e282265fcab30c9627ca64fcc9f15722adc3e78a608f9732fc54f8aa10f962a72660c4d5005a0854be64cbf997e2ae43eb8abc997f1f443e68ab6994f28cc3e48a3e994b02144ca4c9f993e29943e58a62993f1f643e98abc993b1f6454f4c89836242a2642c4d50b6d3206324897098f700d46814c6f8c8219144f84c6d8c72297a635d25d13b118de146863698ab1c7c13a4c4f8caa298a203c4070599312e5b6826e988f541c52b4c45954e27ac32c8aa887a331144fe83d1145531161e583c913f130d601180cb081e03225cbc0232c852686a4493030c7e2e7a128c01504a124e66328c47172e268449c84ed094e312a49ccc4713422e5c27684a7127200bc0118029005a11ac4b292d5189e204c9d1913322c530b6278805108da00a423580e301c255c40ff82fd02a64a3cc2b49a198ca311c5cb84ed094e24e40118c352c7e62349698c410ea21e344d0802f004600a4016846b12ca4b544b9859b22b22ebc8b74b97988e30b40798c47127231942358041188a2e5c2538c6b18aa05645d7917698d73d3477991151ec12e5e6328939188e03cc622846b172e3d3477998311ec12e5e6328939188e03cc622804108d612bc5cb8c55a0764594628c2a9160d2e5e2358c651272311c0798c4508de18bc2578a730c4e526c25784d722120aa44ef840b06164e3c5cb4c49a3365052622c46b18925e5c020846b14d2312c5368c4f10263112627c04109aa207448c8d532b9616748b74c498082135c23584a709d2312c6248813102220746a99163215e4132625d1331ebd3126020846b188b0aa46224c4798ca11a4235913d1e86311c07c8c491f89311e2348c651e86311c7e2846b08d244f4624d69b229d311e234802325a631048a287510f1a453c3b78972988b58448d4903a98531b5427849a19e0e3c645af8f549273268449c8c65004630b46148751186a31060ec9640985b319423580f9185930a61e389a112723194237846909da13c425386bf23e630a461a80232c7e4b4c84790990f1a182cc418aaa985324e42848c65004630d4c4692d3185252345af90d90c162d9a61ac46b185b) (q (ReplayFast.packedGroup 6 0x13540168c9d0346449c1c24bef8f1a093c0d3846900462fbc3c6824f034e135401695c4993b11a40d3802317df590c09147cf849e069c82944138efe41a2176c1a709aa11a4011802d0f862a7c399874f08260144997871d0e3e16d40a18a8514761674158c11d20ed093e5f782b1127211bc234824f0c2e1c6c6c3424f993a2fbc12782b1127200bc011827505da1f6c237846b24ba329c62742ed993a093c017802304ee2fbc15882ed1c2a24e426b87cf0b6210643e18a9f0e9e104cc39957d27411f3e5f787ce99b3361c49c4c9f88de11a46e34c9d92722fbc70a82b1193a361a5f7c24f005e008c5f7978916af11bc2348b568f8f35ec3ee87c715452fbe49c8c9f05620a6c6ad824f1a0a2fba64fc2ed09aa4f7466c4b6d805e008c6728276849f0bb470a824f16da50940f18356993b24e420b8c9c96db093c1588e1512722db43e78c9d8e3e48bc3e14b6d89ae00bc5b647cf9272361c158424f856224e464f824f1b0d1c3e3e7870e849f327c1588939049e104c64e8a9c88271f743ed8ab6849f24e41588c9f1c2a0bb43e187330b62104c237846d00a21dfc69687db1476368c1278a0d03b60bba6d1c7c308d2436c1e48a4f2afa461a696ca9f1a5a19544f34d2d88de11ac92e8ca78c762a6a3e1cca715461f0c54f4ca78fb61f2455f4c9f856224e464f8713194e34b45c1874313ce1f244fb4d5b856224e49238d5a9af72aec3e48a9c9ab727bc3ee89e69a5b1cc4176846f08da1b9c3bf4ca7993e1c4c70a82ed082617fc158893908d232943798e3b0f1610646e74ca58e261cc4237846908da1dfc9978b830eaa329c12690db0792291c3e48a52993f104c2ff8ca51a5a384c64f82ec9a5b0bb426a85610b65329620982b105da24e426a8ca51a0a368c2d9863f0cae2f7c2b08a729a0b1f543e98a9c994b0ac449c87d505da279c64fc4d519b1104e15882ed1272104c2378469083a5ce4627ca990fb62aa220ec46f08da1cc46758a990fba1f245538df91559104e158893907a22aac3ea8a9887a311a430d42b188d2107430d80cf08de11ac52e8c9f056229941e889d924ba4f746828a5e87a3033c52e82b114ca11a464f805d00a210741768e1508de11b41e8841908261dfc6e78e3c87a3033c6278469083a033c1588a651c2a296c6968a2b049a436c389878b0eaa290465283d09a5b033c49c871f284a1e2c531874f18971f0453342b1819e24e41588c4a99ef1124358825a994b45fc4b142b1819e11a464f805d0d1227f449c8769083a0bb470a8ca513b20ac4159840322fe4caa652c1dd08d2436ca12824d1455327e70a80cf1272298464f8a65019e33da64fc4d708de00bc2368a5b0f8a1f5c5338a630e262e0c9068e18883b38540178023083a329464f8d2d082e106413b4c9f9c2a00bc20e8023194a5b340678a5d05da1354234805d082609dc20c8c9f14c633663a187170b65104e20b841314ca1a244fe4ca5819e107452e8469194a2994696805d0d1227f466c8a63193e098432a89d8993f2974237802f004611ac13a925d193d3366652841d05da135401780230b661c5c66c874304e934b60678a6519ef24e453087d114b5329620e80cf1272296c6528a610f8a1f5c5338b8314c532960678a5d005e008c6528a63248e5e22652c0cf12721f045338bdf193f18ec52f441d85da11bc2348c2b08d2135423791f30b650bb670a841d09ae033c1768cf714c90bb6067893908d20bb430d8a5d16361d9c02e8a610c72194463542ed85da24e40678c4b9a86298a176c46908de2d5c49c8469189601743b38c27244a3294067802f00462974b66827705360bb46358fbd0c7a5a6c52a84c51e752db62098b6c9897033c530846930f5107670a8469127210746138c4b1a5a0b9c64f4d2d9a5a24e264fc9390faa1f4c64f8a9c994b11a423591390ece44d264fcceb12721f54234805d0ece2c6c54c42b189ae0e9c15895bb2f49312e49c87d309ae00bc6258c9f194a0e9cadd82c8994b33ac2348ca513de282c5538689049643aa652cceb127211a402e876721ce32946d286891b9e27aa652c46921ce0174675860d140d312e2348939184e135c0178023189611a449c8c2709ae00bc0118c9f17ce2db413b4c9f92721f3c3b180cf09ae00bc64f8ca51ab5107626b841d1c2a33de3c68419005e101a20ec41d0e1d09ceb3f8272994b0b2426b802f30e61d6c1664b718d621b52387cd7b1271107670a8e25083a2fbc387841328491c3e5f78a3d0e1e1d0c6758aab08d2008c0168717150e32944ca8cf716e2046c306907a994b11bc235856724ba29e431e8ab28e1f28f46758aab0e1e11a44f9824d21ce329449c84d508d22a842af85e321d208542ed4ca588d211b44ca8cf70aae1c5c29f8a95021e05342b08ca5292133de4ca8469004600b45438b7119ed33ae237846919d52fbe237846916ae00bc011922504ea2a8449c846f08d61f7455c925d156633a42748972883b00bc011841d17de489413b441d9c2a11bc2348da519d610726d2c4d7005e2db4a12441d9c4a2aac50780cf1272135c234802f147a0f7412790eb21b61a1420e8ab905920ef461f8da49c4b385426b802f0f1a1c4c3c487551c3310641664e1788de3e5270ac0cf1272267c70a8e17135e269c3ea87c9136226cc389874f0f11385e067899f1c2e) (ReplayFast.packedGroup 6 0x104c53e4109821248943878109023e09745ab8a5d019e159452b84730ace295212eca2b16ae2974067898304ba295c2398a550ab6296430786f884bb2d5c52e87170ac21d0c52a81898cae276208fc109049e1354236846b023e0dd41b6843f087a10e41a084551546294c4e885dd0e32154c51f8a9707aa580208fc1090746117c011802d023e06242078c230b72008c620840f0212375401683f709aa068c5ab825d049e135c01782cf050a0e845d882b115e10e8606789c90d5613b2158c46b0ace04b4143cc6504150a165b889b284bb13540ee85b6831304244ea8188837b11a423687170a7d062612784d709aa00bc166811707f21b745b685b713662a8c508859f0ef1047e08483a308be135c26a802f023e0b341fc85b709ae00bc6f389d51272093c0c48109005a108c5b68d29070a33ac6ea9127037a1f4450589ad154e2ec43448af0823f04241d1845f09aa103c61185b71a5237540678939129e1c540de87d1135a047c5538bb10c16422a0deca9d134e0ac454c8bb10d06422a0c4cabb0fa22a8a084c93902121f343878a5b127204243e684d5005e008c014802d037a069c3dc87cb25aa10fc355821f044e28144e3819f13160fac0c48a4706561d2c21783b5050e22342de8b9d0f66567c3588a9b050a286a0dec02f004600a401689a7044a4b520d0c2650c35062636e9186822f10e41cb86028213093c38784d7005e298c55f843f02120e5c6118de708bd042651d870f14c604241f481a082131c3c5318a3b021206244c9825d022e06864d7822512e1062649c87cb153e1c3c531824f157e10fc26a8023005a0e84113821d0446117c4e6819f135e16dc064859f0dba293c21781890342043c0de46dd89ae00bc36e410992721c3c531824f157e1f2c21f84d7005e21cc444810913260e8410e822308be27344d783b5149e1b763ad83f730e60b22084c24f157e11ac36e8149029a27340848a928dbb1c3c5318a3b12e2089456d89ae849f24e43c9824f0f71180e1fa845e8683135c26a83770872215a127c24f0682159c2b089950ab62a849128a87152a28f42e0814d02360e1c45397a911c50d065ab824f107a29e2127cb5712721eec54c874712721eec39580cf0e0e093c2b385611316156c9128a7d15160d04519424f92721eec12786030bca29f2301c9390f76033c2398a6c868313dc194860f0c061b741a0424f8f26093c49c470f927211343878793049d1f66543847315551c3e66c8b5712721c3c3ec8ac117be2acc3969225147a0ca41c1883d14f2158454389c30e86156c2b386e1152a265461f814d144a2fac21482852341270e555863f13e520f655580cf094e11cc54387170e86384a3ecc9390faa33643ec8dab0e1e61cc370874310791f6666c89c30fb128be4f58a1d8c962a924e4ca7b155a11cc54449c392721f54067846f08d636ac50d810908522a2c39789c317ce48943a1925d153228cc38b8a9b06520e0c53e828508e629b42b3898b029a347a4e1c9390e1e20f46d547d999b224e43ea8dab0e1e286c4e387d9107b20f45ab8a98907b279c5ef863f15351f6621489390faa033c237846b17ce48943a1925d153228cc38b8a9b06520e0c53e872d050a11cc5368567131656a40a491a28fa728742398a168f87272423989c2883b0e34237846b0b5e031c13f896d24ba256220dc46f08d63472209c47315310bb6234846d0e4a14fa158ca33023a29f2096c12d145e045c4c3411f9506047451c40cf9272033c158811f049f36ac5338a650f76296a08fc7c305620bb4398824f034e033c49c84d709aa00bc0118713023e16d420985650aae106c99787550f9e4f745ab8275059e1f4c20e8ca51ab91f4e5338a411456260c52c83d3022e20f23e7c7c714ce1f14530441b80a21f1c3ec4413823e1f3c3e182b105da1cc412781a7019e24e426a846f08d211b42da8a5b146615943e383df1316014408b8412823f0bb438987cf0f86093c0d380cf09ae11a43c68789023e1d5420d82eb02451f3e3e182ed049e069c011802d0b710ac6176922505da093c0d38023005a0ac42dcc1430aca04ea158c0cf0f9e16e45158a6505da093c0d3893908de11a42368c85184e107c906871714ae168415847cf85da1c4c373c6e71a1116e6176824f034e24e426a8469004600b43e187cf0aca16e40a18c9d0fa62fbc02e91410b422a0a64ec24f034e008c3e1802d05da1f3c2b2814309aa16e42348a3d150e047483b8c4b8b3a2a823e7c7cf049e069c3e18023005a04ec642893908d21f4c5f7805d20f628e408b899097df093c1f28469194e4e923e7c24f034e1f0c011802d0276033c2348995147a045c1ef9069083e0e14893934f19391f0e91282ec8e1f341455c87dd15410bb649c87c31b0e1f0c127870f05da24e2387c7c30e1e2fbc3e7470f8f861c3c49c47c3819e24e45318d2d019e298c3e189390fb2342438d8a5d0caa18ec6354bef849e069c011802d17de312a3e1c0cf12721f0c9cf4d2d9a8629925f7c0cf12720cc438f8d0917de0cc438f8d090f85312e0a1852f18953396399874f00a24cba625c24f034e008c01681430e3a033c49c87890e9e1f0c5f7cc4b14b51f6623480511d061b3c53047cf927211bc234846d0fb61f643e7871d0a7e1f0c54e87330e9e014492647cf8f9e2fba653c24f034e))) (q (ReplayFast.packedGroup 6 0x8c2368029005a10ec49c87230e661d3c21f86dd25aa1efc4b783170fae1bec3f1c71312e11efe051874f0e660a6c237846d00a21ab437d896d0e26320218bc0a306c60c5c22f841112b51c8e4ba843b12d224e405187c10df225c221dc21d01461fbc3f6896f0cb225c2123c8dd0e450876051895908761b7410e897512da1f8c4b787bf0fda091a3dfc0a312721efc92389708fc7028c36e89750fde4f7449c89710f8225a221dc9590146135c237802f08d610ec92e87ef1a92340a21dc9590d6e10ec1cf80a309ae00bc3f18d568d371a6c4e18aba8d371a6c34e8aae92e725cc2e389b492e716f42e0854313c5251e2de85c10a862a3a2cac5951109028e278846f08d625cc30186d30c5e25b405189590c7e32045ab896a91bb16f42e0854312cd229e54386831505215e920824e8e0b0104a84418b8e0a062a3fac85713e51e9663789ed155e196455847238b8e255a35bc4d7004600a4016846b183e17ec35b46378c82283230ed38b245632aa30cc427281e0eca22bc46f08da0cc4bfa444393fa0f844fc415d821631f40ae43818e621ccc3fa435586aa2adc1aa8aaf0c762a9a1aacce30c72190455442478c8225c210ec46f08d618da051c4f1014625ca0cac369048d062e1c4818b16f5028e27686030da613540ca83a50ace1e94051844316b60acc12296c10aba158c0bd821d0fee0d541e3896312e20e04a2c8b55042a26e21aac4d5004600b41aa82150192115c4cf887b0346579c222445792e20e0630187b7071e1cec49a88fb07022d541f289548703180c3db8a1b142e266c2d085ea86ab13542ed84450f6a1b841aa8619070229645498457146118664df89b9139a26ec5aa43818c061edc0a786190b8617a41c088f9150a295c498838f0e75186652d8a9f1466115e1f094588703180c3db88a711ba237c43a88f90bd2296c3bb8a32843b180c3db84d5005a1fa422d821d04461c8c0cf887b1366268c4cc8619134906560ca838109da0e7c22b454388da11ac0af855288af135c01782cf0512493a1c0c603032a1fc4221845b08ae1fa41cf84ed0da61edc237846b24ba014426b802f00460e042a1861d270a6234164970304ca09844be8a8f152e26245498a190e8e0e544a389d892fb11bc23687370df61554393461d8c061b4c0ca839f08ae116c2a1846f00a211a4017846d0dd21b8430b8c3d0c391b6e26a81fd0bb9187630181950fe2116c3f484ed08de11ac92e84d5005e008c014802d0c3a17642ee82190aaa03242db813d10f626ac4d7863b1a6d18763018195073e0e043f884ed08de11ac92e846d0c3a154c1bc924e8c3b2a3c549863b1519150e26b802f0052096c15d80e1258a55c42a143818c0606543f8844308b6115c3f4839f0da6135c26a802f005215042ec838104b60aec07092c50a8707fc50294e8888711bc23486fd0dfe1c1c30b8aa88703180c0ca87e908de11ac92e87f10702110c4cb85c11315110e22186030f6e0e54496893524ee23ec2a18a9b1546286c3a389d88a87180c3db85c10b8617ac4e8859f043226ca221cabf0b822a7a1c0c02901c6180c0ca87e90fe20e7c3db846f08d6497402889710702263c4cb861d13150e060a68381072b0e5439d4381925a24d493b920911f6150c2f486db15362a8c4ec8a1a832b180c369846f00a2135c017846d005208cc11881950fee1ccc22583810b7a55c43d0825b0df61bf422183c52e020b22221c6030f6e110c38589710e7624d447d85e912d10e0630186d3032a1fdc118868512ce11141c08c148e170e541c68a628887260c4c9898112fa0f3c5aa43818c0611bc23486d3046256243708617088a1ccc235925d00a20a2467b929b30fe0e0430f84431306264c4bf96c71301187e38586ff1475110e0a686030f6e11a423689d70c3e05ac041810f185a14fc2c984430bd6287e54d8a9f0c762a62221c6030f6e23e447a893111121cec4de41958c06014426b84d508de11b439887e516ae06543b092a4832b0e9c39882310466014426b846f005e008c2368443032a287c37d83c50e325c0468b82c8943f0e9c27684d5098a156c15a85d906f228160149211042625e614480e28f2f0edc6878a730ca62ac2391c0230446032230ec6030f6e11bc2348797129a24c45bd863b12fe263413387230c391e5e3a386030f6e0f5c4bc89d912fa1c3c3ba8695131217043cb49d98d3a56da4ebc6030f6e20ec4218889126e59ac4deca63149e0ece3a58427079e0eca387c28930d51a161a9846d08d6057cb59855286a71c3c3018a64849f180c1278ac08497092c5078c351415092e62286870d0a2aaa124c2450492092c4af835312d526ee4de83d5137527562e18a9693871a6455a48e38d2e287a439c3e1079e28a242bc9d707c2276241ecfad0ede3ef2402caa70c8a2a92217c581085d104e02184128fa31364abf43eb85ca0faa3e5c03b16691c463888b768b0f11b42c3453b823a14ea3dcc57f2d710ed601e83b487af1eec1eb47a5851259b237cc713159d1b7621f96fe8c071d8c08445b9897257222bdd76d0f4910f627094aa887300f4a41442f8de25fca209c2df231d0fe6023880487d700f4bb843e9807a5d321dac2e52ee90e86271857a86db118caa8434185ae5aa214ec2d305390ac6237846b24b90a1632389ec84bb2ab432b89f6823f) (q (ReplayFast.packedGroup 6 0x1fdc1c7833d06ba26142b8871d08a6228449883950e02185c537435d94da29ec051835d14d2156453586d9043627021aec38f0f9232ac49b92292b410cf65368a7b02ae29dc1c787c900a21354236846b067a0d745348cab125a48241c98d3d145a0f24521851b0bba27044938be914d50e4e1e384d5005e008c014802d178616d41ef83cd145a290c38f8b7c86bb0f1c0178023005200b4391950b17860f7c516433d88de00bc011846d005200b42b8871d17461bec3aa8a4307920f34516899b1785055e3e489390fd629e40ab83c707c60f841e789ff145a290c66889df06220aec50a41578f9224e43f58a7902ae2544914894b119a1d1c8c68a692b460e342b2898482af4d141eb85bd0b8227042a18a6a80e7028c0398157044e13ac0288d090e3a1c4c2b8415780e629b453d81570fde24e43e086f914ed055e0398a7b14da29d43e289390fda338453a87c512721fb41e5407394f2180c03987e909d501ce53c860300e6277c19e8a730c92055c539433d867a29e4301835d14f629b453585c114f21d1c30187b714ee1fcc1c98dd11682285449684352f350cf653c8a7b0e8e180c3db8a6d067a29cc1ae8a770fe60e4c6e88b41142a24b421a92770f360f5c2de854313810d763f88316867b29e4301864902af1fc43228a7480e729e453d87470c061edc536829b073e0e6453a80510fe2106c53b86ff067a01cc496927713b20f5c50a8775138101ce5bd8395145a26140ab8072867b29dc37f86030f6e29ac2e0833d129a24c446f8b4116f60e541ae83b7145a2614646947f026629a219ec7470c061edc05189d9067a2dfc50a89c10d2a03721ccca790c061afc3f982b116ae0e6453943cb94ee11bc235864124ba29ca1ccc63914dd0cf621b85cd2c9d099e53b89df0caa29ba123ca85043b29dc2398aa881932614239898c814708744b1802f004600a401692d50192028c3ee87db0fc5032606480a3067a16c44b2846f08da24e43c0877b048e257c1c1826707922584199851b241a1bec4ab89750e6e1cc44b388db12e1099e05180c90ef61e043c28266867b032405184d512aa16d438e87cf12721e143bd824712be0f7c133c9091311091e05180c90ef61e043c2846f08da0cc437d836b16c2091c2978114848f135469e923e8317170454840c98146008c0c580cb0192106410e84d5005e11b4014802d08d6258c96a84f1171a26044b887b70fc21ca4133895f048e0ca45bd87550a360aec496888f12ae17744ae920912ca59c420e896712a615744934267831613c405180230192032c4c087e112ea08744b18419171a25c43db802f005a00a496a871f1a7a266c3c7895312ca1d143ce966e834b29743e48aac831713c44c189390f7e028c237846b0fd61f844b7818b24ba069410e80a309aa11b401482470a3608c42ee872316b225c44ba895712ca25644b34247805e008c014802d25aa25c44ba8961048e257c6a38b7a834b028c20b839904ce0692124ca53079628420d2c97112d618ec4b6418b867a028c3df821d09ae00bc0c58d3d0462146c166418b8f7e260c4b7833d03160924017802304de24e405187e10fd6087426b846d0052101c0f3843f0db61b840d283c504620b246e88b5912b605767ce815c92b728345088a01136e280c4acc38f11b5101e01784d7080d10fe3df8983067a062c124893901461f843f581e70db62df40d2c7bf03ce13540168cc1034a150c2b64249867a1efc05184d7005e07540df97ac831724e405187eb043a1c7421f8723021e07541d5897112b6257c4ac824903150cf6051846f08d230ac05187bf08320bbc4b7898312721f843f584d7005e008c19e8c5504ea2df43c782cf0e8a37444cd897112d2265c55689eb14fe1e74651499b826e10fa4cbc6550c7627b23cec42d125a49dc123879a867b028c4c189390fd611bc235925d143e028c43c846f08d649743df841905de09144b7898312721f843f5821d067a1d541e28b7d057647fc11886fd12e200a423684d50bba2d641c7873b125a49dc4b38975071e10b42e089970f3a2a0434e8a16932f170446d879d13961a744dc433d932e0e3c19e8a3514922ab41e495a124324e2a4cbca3b157e293c1c183c91a62568219ec38f0e0218ec55a8a3714960f24ad0810b067a22824c1c21d132e258c4c18968932f028c38987ce930310643c647cf8fba25a23e3c7cf0f8e296a3dfc21d0f7e08ca4b7c21d12c51efe4c087bf1213014427847bf805e00b4011802925aa265c3ee8939043a258c1e380a308de11b43be8d090e6225d44b8842d121225940bd82ed0f7d1f7610e896301461f743e4896f19ca25d24cbc21d12c6028c3c187131272260e3ed89709303087405184d5005e008c014802d1302061ca9b94b512c6255496a898312be0e0c1ef89890dfa1c745b98964931300bc016802300524b5405184d508de11b468486fb12ea4b3412380a4930700bc016802300524b5405184d508de11b4a85871f12ca342437d859d12ea4b341238ea293033e344aa497d94b21704533497392e627da46ec023005a268c09e887a8faf008c01693bc8f7f11a4011846d005a492429f474f8e263422391c12f0e3a10fa36ec71d1a1110fe234846d0b6214fa21dc46f08da1e945ea8735062e1c6c907431788de11ac35b862e843b0874051846f005e) (ReplayFast.packedGroup 6 0x6943e48188826704cc039424983160ca4398846f08da1fac3be836f06c613ac3db84d508d2008c2ad84c5062e1adc15a85d9018a0ddc12f89ef13ee25cc1c9418b86521c4c5c1835d0f6e1fac2758e170ac2156c2b3818b071e299c55d8a530792092451f8879063227da1c7c6b7062e0e3c1ca8a990c722a6a1cac4d50bb20e4c12685c1067e18e4546439387261a5c5258c110bd10e4e3669170871f1cac54e8a4d154e2a0c4c88a91155e0cac3a6870d0bde05342e091aa831713542ec810b014a1b340c54377953a296c18c89e683172a740c58aba86bb24e45c1832901461f1c9ee8b5706ba03e4017802309ae231c166435d8f1a008c016970f02950cfe4a38a9a86530ccc3aa8328867b0dac1bb845e8673416c08581b321150ca63988713265d099e38987df0dcd04ce08f8133188d091e1338a65048e28aa133c267147a0f74507426787c6110a099c7c91391031e237846904ce30ac1948267018e327c0518023005a1fdc11382250265087664f8469005e008c10e432984ce031c12783118e36385a137c2fb04d70104a64426780e611bc2358d13076e1e5c687925d0ca627c2126c24d154627544e8424d849a271c2e089c4849b171c2e68a8a819303244c3424786720f9c221421d84de186a099c13b025e15c2063c0c709d504be26a833c818f01cc02880c70fd2180c0978bdf072a2acc3238abc825f031c3f4860300e604bc55e86531555045e05186ab0fd2135c0178117059904be05180c70d56135c01795a70591031e2038267018e0f841e7812f1476091c527412f80e6099c20380c707c20f3c1f18051079624e43f0846f08d604bc43989f90576284c18887f524ba10da097c07307261ccc23484570eb652f413589fa818f099c0398051080e0f2c49c87e10d7e04cc30f80c7043a0e3c12689a7146604bc5d883293022135443a88cd0eee0cfc3b88611021e2a6419ec72111210ca65d880510e6611bc236874507bd04be1c78b7b094a24bc43a88cd025d0936203807304ce04cc063821d071e01441e5833d126a23ec126835d133909360398051080e0f2c1338133018e08741c7833d125e21d426a89390fc2187c3bb833f021e09342cf859b13460f5c448424d848a0cf449788cd0c3e24e43f080510d7e1ccc237846908da1dcc36b87450e921bec17685090c361c9a10ec4d500a20f2c49c87e10b6e187c35f846b153e26bc51d859f07060874ace8453139a10a43428a231526374455884912df6445a10ec3831142227c43b88cd0e2204be3bb87730dae1d2417640c784ce04cc30f807300a2101c1e58733014611bc236846b043a0e6451d8329070604bc527875b241a1c8455483cd08a6228444e88770eee45f41268a0d13e2100c15d925d078a288c5588221139a031c4c943cd880e028c2158217139904be1c184270e9604bc55483cd0ee21844b058776879b0e0c4a2922908a504be213805108de11a423687210df652f4122877710ea203444f8945083a59dc4c98593025e14fa1ccc2670266187c0398051080e0f2c1c7873b043a099c099861f00e6014420383cb0e6611bc234846d125e24dc43a88cd24520f34390920d0df61d14a5e8773048a164c3bb853f145204bc213841d12fd0bb6aa091e32d09087613381330c3e01cc0288407079624e43f0846f08da0bb423983990e4e047c10e8cfd241a166c19e8b15082d0e66203826702660bb403980510796028c1cc894310ee24c41e895a916f608844c943d1946628ec1c7833c873301cc02884070796099c09982ed17be0e6449c87e10c3e59dc1e8841b147610de3238a36883713542d9877710ea24bc03980a308d612a425791171e8a2dec2b88a4f013e100c6fd43998b360e6454f43d1848a0f42176c073150a2f7c3238a808267099c0398051080e0f2c64f813305da047c21b8a85071e1bfc39d892d126e222491483b3082e1d6c20d443780e60874381838f0e7624b449789371112233491483b3231a105c3a2841b87fe0f14ace87c2882f29142398a4885db1ccc237846d0e4a04dc90686fb05da1d142c98417071e2b6220bc13705da164c55487070ee6105c49e4133993e099c0398051080e0f2c49c87e109aa16dc20d8a9f135e091c527821d1552167c2138a850e0e59dc0998945132648a420ec70b08a5106e0398c9f072504ce09982ec882f22244de426780e6014420383cb12721f841338abc880f01cc5318bdf0c8e297a1efc6fb07af1c841c943cd80e60e4e32e83928797361c68486dd0e36313c2398a7d0fb62a121ccc64715350e5638d8d08848f1ccc237846d0eb6483422b8725048d0e4e5ef8796867b24e43f08b4104cf191c5ef8ab281bb0144133407389d60144039815701ba099e3f2874f06a5037603984eb02ae29545368a770fb60e3c49c87e114f203741338b41126e48a419e89c12b3a0f1c1f0950b14590cf603984eb02ae0cf406e435d8b3e17aa19ec21b0145099e53b8a7914aa0e3c53687db14d2166c655893511f629b4236846b0bce16f45ba40dd8ae229545368a770fb624e43f08a7908de11b406e83e1079e28b45218725241903765368a7714aa1f6c49c87e114f21bfc4c28395126e48a41c780a308de11b4a2c8b5508a6270450a84272546290c06e920d0e42099a0abca5514da11bc2348a7b0f9210b449c815714ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13543f880dd00a21cc406481330e324cbc3b0814b16ae11bc23586d30c5e11a402e89ed154a1a2450483fd19a1047e03980cf09d61fac26b84d50fe2037402887310e324cbc3b086d3023d03262758073019e1fc45ab80dd02ae04bc0a5873100a20f840648108829713ac03980cf16ae1fac237846b0da618bc6748ab2826713ac03980cf0fe203740ab8b5708de11ac369862f146a18f451b40c989d601cc06787f116ae03740ab812f07060322097cc6b0c7a2972064c4eb00e6033c3f880dd0da61fac26b84d50ec2032408fc3bd19d903262758073019e1fc406e846f08d61b4c317815716ae0324234805d153631ac55294930c1a1dda08cc119023e19743248ab0823f0a144f8411989d601cc06787b708d6277c53b86490caa29cc5378dd117be53e450a8a7b0d2a10d41888c9f14f228b4ad58adf1299042639e932e818f1cdc5cc40ab8d36288434d88e3144d026603980cf0f3e1ada042c25f132901ce05180730156021405084ea810b01cc27580ab00e6021404c835309ae0ac43fe85610ab6047cbab811902121ae42cd80c6821301cc084808515722aac31c8ab2823301cc0848a7f150618e454040c7818e021404c835300e61ff42b084d50b6611ac8b69157175e3d4a063c0ab00e6021404c83530ffa5d5c15885610ab6047c23787f908da1cf4906856702121edc097814b0b3604cc12f8119071a4a3c36685eb04f62a440638a4d11fe1cbc0a6832b110d052e5418a810d32285a097c073010a04bc55c4133810a02641a980ab00e61ff42b084d50b660a6c23591551ea200eca40412f95661a64512411f88de0264042807306a61fe423687fd0e7a483408487b715322a7452d8aa1153629f45458a470e0e1a0c39685ef09ee0cac3a583cf2a0104660398109013229843418a5c818f11bc236842d084e2aec9068a4c8157021404c835300e60e04084846f08d61ff43fc873d013e18cc317836f0f3e4cba04fc1a51a162abc32889ec80e7021404c835308de11ac0638119023e158403996050c5e32fc04f89e70c962a6a04fc0ab025e021426b84d50132031c06e80510e62047c38b932f0ec204641a9846f08d6158403996050c5e0624099809f07fe052a0c4c11f018e158403980ab025e046404c80dd021204dc12e809f82320424237846b010a02641a980c7023e1584b02862f00e628bc0c4802f0232008c08482750c161c1c0428099013e028c1c688a5078e5894123412f80a2031c398811f0e2e4cbc3a2809f010a026406e8dd5133e26cc2ab810f071a26940a685c10d3d02ae063811f0232027c0b2808509aa008c014846b034e167c2db856100e602ac25784a91e89047e042809906a613542d98109014611bc23584e90da601cc317811e8233021408484d508de11ac92e81190b66045c039811f823e04bc084808500e61f64051846b095e12a467c859b01f63d12097c109150211cc552411988de11ac92e809f010a026406380dd021215842ab80730952032408c8ab314be2a6c2eb8a8e823301cc254809f010a02640848ce90c7a2a6452e85d715190326556863d1569027e042809906a6031c08480a308de11ac27486d300e618bc04f8565131a18f44c7409f825e0464237846b010a02641a986d30c5e028c2748073018e037408484d51392032404f928f0abe0a242ec87d309523d2c7a3869d067e0932097c0a309d212bc039411988de11ac042809906a61b4c31780a309d201cc06381190aca25ec325898e823311bc235808501320d4c369862f014613a40398109145e11cc32b89e0818f031c08bc4e901450426051810909d2045c04280990ffa0d4a08bc08501320d4c39e8e168213021404c835308de11a4063873d0c2d026605180990c0604243f884e9018d04260518225021213ac2b180850132180c08b87f309ae11bc017802308da00b408c8721025e483409d87d7049254e4166424988de0d2442a411989d605b408bc56102110266084808502322af404c856109d5026604281090e2e0e8c39880a309aa01443f8932f049e215c3ad8099044a045c211411981461ce406384e9010a2ae4124808515720ac408c4267934604b44bb811b1339097e4c886831319092632c89f2833f0a2435c418b83162a1c62589b083172ec467a89a2827b1b34363916c823319045594109810a028c26a8023005a11ac11382250b6604f4084845b0c062a1c4ca89b1154204642ce908b172e0a1a084c0a3044a1354016821f033e008c113813d010a16cc0c5844d0212099c43d8d19266225dc4d7893902921fa412489ad0c9a327c4d441098146089426a802d043e067c8c38023044e04f43f3814b0212097a133c0f90145097e26a802d033e16cc54389b114a22a844e79235147909264d7897713462ffc4ce41bd8e62028c26b84d5004600b41988719265e1d841fa814b044a04f20d2c80513d5062e04284d50b66093c05184d5004600b407c822708b6089410f813d033e21ec46e8999134e26cc1ed89b0810b021405180c709d20c440b6c46f08d60d5492e8bd4810b1be41338249127202143e3413393ee192c55a4085849224e40c583290e62028c237846d00a213a49ee8b570efe01cc09985650aae06f4087825d0e5606945238a5b1516262c4f3832b086202141c6814d02da20ec43e827f0502286c6e88a9a834b) (q (ReplayFast.packedGroup 6 0x2b44944427830a05d49da4423879e186220ec76f300e4aca20dd28111ce1dbc9cb81b9300d105e0ee90a8882b1f54192440783765e9a1ffc67726650ff61d696d0845701b48cc88b501aa08aca9f417988ba05e4119437786ee08ca050c2a901410fd62f9921c87e70b5c16d8f1a87cf19cc92643e381d639621f0c67310fd0f3615483cc87bf0a1c33b824887bb3c743068f3e87b70c1cada83d7aaf2352a1e8c36506a10f361508ef684bb01b412e43cba99e1054bbe43c9a0424a14b7843b783824d021d7c2d705a6042a1ccc60d21d90e566139144872719dc760438f8776432a1c4c585050d0e0633b827e86ef0e5c1a8436f839a40221b1c2eb02150d760e6810a86ab0a1c13d91bc86a71cb43978492867f5874966433185a60cec3b583f2865f02d4ab2432b88064b620c8d19700160642115c1e905e2502a011c02304550ca60118c1c8633008c2e4431780462d72188c02328890ac601188d682c3008c0b0415180460542144c0232cb90a1e01192ee850b008ca72428180461d4a13fc0232b2909ee011951e84ef008c8da426780464a4a132c02309b500c6011803084c70bc4aaf425fabbe11d212ed6192929030606082630ef649342da42558032133cbee8254849f19dc21e424da3fe15c2125c76f17250926ab782cc82db1834150816c848f0a84a1b4227808e17c210ec1ab167506f601c8bf8834b1e8c5db41a188a20c920c5d3f327b256120c4c1bb277d05b6349800707c20c920abc571022e15ba0a6c1bf2cf9052e196832f0ffd050641b96ac825b07b427281b129dd04662c7934c822f1c849b84109897654949a1804f07e2156425b40dd807611f2067c6690d8a3062064c0232732318c3d840c3871a16bc49040ab807a02b405f40a38bfe396c2d440a185423c9a04fc02309b64d4c966847a81330eec16740858776070c039d4df059d00be25984a13096127a016c5252a0900a625c83ae8047028c06484e900461bf40148e17005a1b34553402d8052182401140298052008c37e80dd0e6201cc2348e8301324cba014c07308d2453401680dd00e6033c3ef846f08d618bc055802901921314bab809e805b008c06e80c900e611bc234846b22721584317862715661c24540402980461bf470b402381ba01cc067802300521f7c3f687eb0622298452e831718d900a606e80c900e6033c0518029005e1f9c2b081bd044a00b2017c02314ca00bc06e8731019201cc06784d508de11a4236846b0ac21cf42ad85b314ae296c3fc8a5909ee166c906872f0a3244d473b8e751482234c997874b101e0264312862f14bd00be06e80c900e6033c26a84690fe21f9452d8a650ac2156c2d98a5712fa17642cd913e805303742b380c88047008c06e83290192028c26b802f0052028408b402981ba01cc06787df0fd60c5c188809e8047032405184e900460cc406e87310e324cbc04c80c901ba158426a85b3094e01cc05184690052450c0c581a7098a03e40798f411f862f8c8174029819203742b0846f08d618bc26a85b300e611a40148627226a062c0d380c9094e01cc051846908d6131407c80f31e7233cc5f19026805313542d9807308d22acc5578a9b15021b040a6402381ba032403980a309ae11a4017802308d60214061810900522d5c08c824b04ee0284bab91391e7e43ac35c97ed2299030e06480a309d203745ab82d101ba032405181190ace15840168141034e030c096414181ba03242ad86cd15210466014809e810b113406e80c900e6033c051846f08da0214274873d0ff2483408c412d80e611a40968fc08233037403980cf0192020c39e80a309d2385c014809f01ba135c0178117aeae0b3a042c109010900b60168023028213542d9807308d20462084c117019102162a080290212052c06480dd0dc2385c03980a308d2008c016846b0ac2159c0a0851d013e028479f8f411e723bec04288a70c4e046c51b414b80e6033c26b95b28213037439880c900e6033c05184690e7a385c9978d810142027a014c0dd0e6201cc067846f004600a4016846b062e17ec317836f0f3e042206ec0c9014613a406e41198232062c83b40dd8296037410e8bd481bb052c06e807309aa11bc234846b24ba2abc5048a9b02da0c448f98ab30b662a04343814d8b3645020a5c46d08d6052c18b8073019e11bc31787a3004600b401485fb06f2154c1b784690562028c0b6843b23e61ff4113856c82970d540a587a482671b349ca412d88d211ac03991390192129c051829b01423cfc0338035250660f208cc12d04cd037606480a309d2046409980dd141631bc0a5c469034104ce08c80dd08d231bc30d82650c6d04be01a8ae481bb037408c411f85ae0b6c86d41198c46032408b835481bb0b440648073019e028c26b84690622186c10e811701421ff41cf82b50512304a064c073019e028c26b846f08d211ac27586d300ba18bc064811905361e5c0d0861b199a037416e8cf301ee03b4185932481bb11a42758073019e0324237846b0da618bc08c829b0f2e186c12281a1199a47cc64f83110f6e2acc5588a3715020e241f3861c819311bc23584eb00e6033c369862f0fe203745ab81570192195c50e40c989d601cc06787f101ba055c5ab846900ba0324099812f0c7a047c4f583c705b63344503412f80e6033c27587eb09ae) (ReplayFast.packedGroup 6 0x208c410890f23821072446d2b309a21d3243cc60d0539122e3b788231042243c8e09807272d10760dd97170916107243bc7c70425050601e814082b724fc1e0815a8fcf0b8c3f3439785b20b7408540af86b250941a883970dc202ba43ac2dd113521ce3b78af9272d1f668aa8d531046246c3ec915490af0b743e380ba90ab478cb8b4827a60e042c16e8fae8e5f4abc3fb46e785b60cec150860d0e5d185e37086ef0c2e1b9a406c5ff28cd11ce2399716900b183c98842278952089a3fec2d926fe02f23fcc60d28790cae178832a8feb1d9c3b4901c8fe716ac0d047ef99522f123f6c1b70ece4ff41f4882109a25e123f4c1dd0b0a0eec3868ec10cf211ea3f3c611024d1f8e0568e4b29850efe3c683bf0f110f5609283d50fbb15e407f95e123d616a4090812519a60e1c446883f2b71115622c845506fd18de0d89269000a18da3ecc72d22ad1a7625095a50d39189630586248c434f9435340318c4200c23ebc1c3045d1f4e30587048f9f1b3430587168f8f1e6c41143e585f61b1416c8829105e4a04437941f07ca0c823e2c4630e311f0e36686928457138411547bfadb24d2a34bc67719fe4bf21a6c34d0d2d1ec62bc857521891eb601f949e8c071ce430147a98f5231c488647a9837652ba329c653221a06bc85c4653837632221aec65306b91e96a0986908f3f12b4ae74127824e33ea3ced07326d11e6e48d872c85570c14b8492fa84270b74ab14173855605ca0a3c14704251e5e16b82dd1f3d1c8e2be81ed0e451e3e5d4881b18990bb633482ec8f0b5b2caa0416d8d9a05b23c0c5ff1d651dfe305889a8efb05ecb52810a82c315c40b0856e8ef7578c475948c870b0e14166416189f6058238cc71923d11ddeaf680848b97172c38147478d9a1d1a3bac81b10422b848e087738cfa517a1d7c061053e0ebc574416d85b605b22e5cfb50b9654d23b8c60d201d1d863068ee281d701ec02a80eb263e5d448ec95ad12920af40ff82b9021b0434132475b8542183488747538c1a4692083c05b020d1d3e93698428e7f06ec39f474d83764b3c0c446e58dca3cc23a4c28123fd1d1e3068c82813308d404c47458cda23420a0c1b5028112f601584bc8e871454407473fae2e10742ff929685870b0c15d929904c91cf616e82a12b1d1cbeb8b8867000d1cb6362866905f6139c5a28b910c7e1a8a395c88d0765026e04d82868e4f19a436692b28e4754d438cc831055d1c5e02082dd2acd12363c791ff0c2a123236dc7170db63e2238bc0ad1faa06b47cc4713acb21eb43ac82648e235d9401586f6855b0ab496846d98ed61b62386c1c32f751c2e2a4849e8db742340d8905c8a07140c36d80ad2101172616c85c889ab02dc26a44d7acf2135a1efc28507bd027e2bf809e8e13137c44a46f78de21bda25ec01f09790fee03e9460822f1cdc08b424989b209220cdc3fb03351c1e29797548e0702cc5ed4701af222ce237fc72f23591bf625689a0808f011c5d046f78dd230f2373c053164d16be1c685ae8dbb1ca447046c98d922c4a157c0b3055d0c4618882128db7140c0d880ad20ad1b660dd881486f70dac1bd82b488af115c23f45039f8e3e040d68f90897b140c0b0c1610aa505ce03a819f097a18b40b946d7807601140208ec88d7718b435bc4c70d6d190e9c887bb0f9a331a138d2250e8609c2148c64305211ade562953b06fd0e7e00f96b0832b2d6c1cf81948d3f12bca65469d82b600c234dd3911a7632ba225c44b01911a6602095c28d2f14d409f468780ae0414a0393da8d0b2e2c8888d550f7a34920cfc7372ad106560ca819f0569111e22584470d75067e8c4819e8d070eb442245ef8c1e17ba339c4af2919197603084e52c22209c06a4659840e1eac2ef46558faa0f3c3a846498c923242329c1b92bb1194622595968c9b2f94c16464999621ef4659464783aa4a22322c17b2bb919062bc8e5e8c7b1cfc37d463b83725e9a31cd0b7226e4f4c83a45ef8bde4f2a31bc00b29dd18be16c964c8c4b144c5cd461facca08b230ecbe52b99186616a82d92011180e311866284a30cec0da825082e3015c1a481d502e2315a2fdc5e30aea5762209c1bb03623fe20a0c33b17e6104c0a0881e8be7183c38245f1836623ca1fcc2a105a60cec1fc425184a20492198c1b908a21dac98d889906610fbebd3889907dd17be8dc829c8bcf00f4bb745d787824dd22e6c1f9029917260dd83ee8b1f143c28b88d08abf12a49f74143a66a1b7c1df858b0a6a050a2aed3af3079046e08d8b848a7f1bc4370853e8ab70aa41508ecc82871b941a68591020a07240a14505820a00c20d0c6d103410436018850502191566012819c8a87144c25495df2919147625585198076506c23c44f78a2658ca26dd1712d12435a26bcef903763bfa26ac8fd03622d8a25bc1b111f90ee62ff983682a708bc0a98232847705ecb5241638692596a0a8c2d125c9040e0d395ca80e30d2402b823d0cee0b9c9748605271e08ec1dc8ca9056201c4081815102c2058a083c23d16562b340838030894b09ec37d4493a8d21ea437b44919ef207b47c2446fa2f611b6408936c88d7461c9b544699d965cc47674457803e2b0a221d5f5116d10fe0528fe72d123fe221ed061213a5a24874420182ea0804b09443b83ba21fa21bc1e927e110d6bb590bc8863))) (q (ReplayFast.packedGroup 6 0x182c34193ca80eb013403a8f3b128a3b4203ac04d00ea05ce07c8d1a82b713aca1086af265901d625c8ed50dae3b2476c968b2c0a3b7403a8ed70afe099c5c040758c16358c6b38461016613941c48193050e3b2c42688491096213c2b981ed10de22b441688cf08fa035c069866b0cda0bc417982f700d2163c5e2880113923b3c15381a0809b12ec2a78075033e0134b45805102e619dc181815b25790a2e3059310820f03e407d8eda810305c4b5d8107051602020ced4f3066606724bacf5f1e2a3c0cb908f5686370acc30d83dd1e1a3bec150831a8b47427486d8f1d20c20874874442381f20704066988d003e25d21c1c7670b45060616e96051eaa3c6425b80bd1046206c487886f10ca465c33b827b0b0e26d4794860d05421cf40038693064a00541c184230301191e00e80250c8e2b124fdc4e108c602cc440866724a527e68799735294527de259805b2752545c2ff850915f927ce3fc91a723751fe616b87f893e30acc57f49ef8d962d3a4f6d201249510d601a92d1305e10d41cb49eb896e3ce416e80bd0cee279e115881a93c700f407f815528721ffa4f0c3891e19234e76882a91f823e7cc31861b05661d1c58084e91935040e08188b30076018404594891026069c40e89df25a1040e412810311a5277e16896d3072d234e01d882510324b44b0894eb05a2234c1cb49d9a2f6136485749d78cee42ba4eacd4507123e5a4e8c7470da63b72341c6770c161b345b38ecf07264ba43418eca832719dc1c4828704fe3b2c2b98ed701fe07b4479819303560eb49748ece86870d0c3f741df806a4da415493af2c21071e0ef81c6939f1d9c365868a8f4b00d43b787a5256527362c28264939745b416e8fd4838f0ba411e9301050e071c12449c985ba0b6c76749c785422f024e2c6d31f89093e369824e9387581414290c885bf0a0416f49c1807200dc7bd45518aa200ba4dfc2d71f5526f6465848c8aa312cc2a889b4937751e48aa49b9898e53cc29249b795d602f2359c2cd0d660b1a4dad3fb275126ce16c983c93630b6c58f49af932200f477d49ad967e26ae1d692e893533c0c5af8f14934f610c3b794d0924f0bec33486c51f6a1a3c1c583212b4649e49a249178cd238ca469c16511a51f762bc806d1cb91ad60d687dc8b971cdc35a448d89ce172a16fc05b0919094616f82508187052406148e789524fd2114d825045122660c389268fd30b8444c46e78d9a1b9a386d81f0fd1046637881188b7360042dc46f78952245a379c6f30ded1ba601d88e68b1b163438641579746055a128c03d04a1050e9d8814282331ba408c470389ce1c0a4b9c6c7044d1c6623187190ae625ca4d2c2810f1122f631388bc90133c0c404810a93470b5c57e49a18d8e0a8427380b305ae18344cfcfb304ab002412a499d9a660a0492587890e3a12124a5c4a728a904f6a968695027a252c01f899b05aa592a4cdc8571ea1252e87c894b1e4126663b3907e932f454c6ce8f4e932b4b449fe8ef68d2319a401c84e70166183436082a30d220954aa247838f064d424c9c8571e91264642b8f3e9303246445b48779aa6208c40d891b2332139c7da85cb2a6a1e4c4c08876931f215c832498d83ba2eea4c5c8571e49262617280be8e4b0d6438f87252d55261e363866905b64f524c2c03b130712bc628498183d24baa318c3790c622e924bfc2fb23d2546cc3b497d8cd24f348e5800130a2241a139c23d04e525ee3b480a492ef1b0476c460585421b1c16b860500022ba2302c2a105f61b1c16b860485db1b141764975aaf610144b1496d92da176a4b9c6c50cd20bec03691e90d4a20ac3c988b91c0a17624b8cd35247a34ca4b7cfc508a23eb2292d351076100b60288525042e00b2292c05125d614943f091308c0b2ba418f800d0c0a21aa293c1d72a0a149c04f496d9ab217624b5d3c925a6014c79249178c16245a4b4d5f11b69258e2c2896292cf0b8428981b91131181642f875a8563013411e82fd0c0a0ac24b2c2db1ed1258e0e785b692c31a2cb89847c92bf14b4b6b43df847a0ba41ef495d83865ee24add83707e24d724acc7210651255e159861b07ba0a8465648779dda21dc78045cba332172a4aac60d1e35254e77282fb1e692546178894d8cee539a4a5c7c726d1251e1548037160d251627a8677050e08f41748e890491250e9808f26927b24f4796493f82f608c2114c1f9029a06fc1e08228927b073478749398f462e0247ec1af11f924de0df9286924f2d8c0d881b31d9d1e1616b86110f091efe0eb817b2a85050e0a183bb1a010c5e0ed934f26f21c742bf827f259a1efc18b4909ac8a3962475c1dd2a09179e17285e691cf00e401b906091c707745f0489b83ba226a470d1952199226e063985510fd1ad602d86b527f615542444493892612d23aec75d11352376377943091b7090c16448d7a9e65042210c1c3084112d625a984c911b0b9444646db9f321b6c59d4493892612d4263474d85ca1d32249c4b50c5a152ca1086590c5255e4249968e91a70a6cb7448d1896a2ff48ed942100fe51ea252c6150c26148425248cd9ff606b47f448a788ca49ca452c07d0d0d227e26c933491371d7c13248998ede1844aa088991162134498a4899abbe55023ecc7d9206522560f6863691234764447c2d1172510760dd82d9017a) (q (ReplayFast.packedGroup 6 0x76c980430d8956138401d80ff1a8a07b412e88292f6655da0c9c4ab09c200ec0308d2112c614243b18477116222a4459890f2332206406a9611061a5afa0c4cc792afa273414083e6809b013463281931e7e3bec79c81891e7a0e0479d835d1da200f46a986771046206c4878897233208ac1a1919d0f4608f41788f4325b22f141d685c91e550d7607c8ae3261a3cac3738f1c8313013463281931e7201b42708efb1e7e0d7479d857507063b4401e8d53036e617c33b881b104253bc7869199116a47040f4919d2e8e0bc47a180850da63cac35c81890c4650ca1c1c0f925163d0c571930d1e560cc478e435d98ca064c77d8f3f06ba3b4416e87de86bb31940c98d811b0a067c0ed93011e3a0c6c5718f2a854f241c4e7419398ca01340c98f49054e3c0c02284a907023d44289948d115222bc8cb88b5107247046af85412bce3c544d486b4854f319402681931e923c0c7ab82a71db21dcc1c4855f1ea10a9e0c98c651eae01347a48f03054e3d442ba80f925163d7c25485e306ba25d2153cd9b1b2e067c78a80f912d6076ca0b82a10c1e186c1598bc1051706ac571810a833f2734690867507cd064e632804d0326067cba08efd07020a2c7a2419f832601042308c65009a354c16e97411dfa3d1ca2d8f0f0712145c7a2419398ca01340c9819f054e3bf402286cd0c160e047a28513279622a44578b67232e20e48e086b512790a9e0cf819318ca0a9c36684a90cee09fc77f80f90ca90a9e0cf819318ca0a9c02284a9049e0a1414384810ae6144ca4688a9115e465c41c91c1070616a43b3876f0d6a3c621c1c1b9035a2b8c78542a78702067e0c98c65009a067c77e8f47008a0a9c7a2851301f24a2c2768f4d094e0e0a153c0f903b613b498084a71e3e0fe45718f2c833f064c63282a71e02067c77f80f909e212a435f865595c64c3477c97151ded067e63281930c160e2477a81ed2ab612a49f984791dee00cc0cf42a78326319415384a90caa3d3c289948d0d9a182c5718b670149195625486770902144cc2f877b291a22a4457919924a64704a9f919d0da62d940f482f11e3202143a84481895203e4571930d1e5e0fe479042a7832631942548045071203e40ed92d315c6026c27684f11a224c3424082b30d7e0b443058ad7160211e488d88b10356243c15396be8327319402686d71da63b240c983811daa144c34141939dae064c32a8ed48d0712a4a4688b10d06243c766861b05661fe44e846558a263b5c33b84a9291a22a4457925323821b4c5b28edc832735946b484a90c1611e41c488a91d96465c45a80ff03264aa4479861b0c46069c0d58eb310fe3b3a1f0cbf122f50c5e0ed831707c209fa30bc4a724a5145e0db8513262215d43ba450fa70e433211bc7410ae1067e27a867705d24cb49bb82f50c2e515a026c04d033e319432a82371e7e3bec78e8f3b05c64ff4411890f06873c7479f861b05661fe43a386d31e8508de32a8c65033e013411b8f031e4a20147a84237833e1954632804d0c1608dc77b8eff05c62f44411890f287a3c1c3698ef70c360acc3a342378c160d0c17192652b26208c432886f121e564428785171b12363430d82a1056646443e786cd286a05b411b83250cda57bc3ea8cac86870d0c790465598ca01340cf86551e7e3bec78e932905c63cf43efd45b13c11956632819f0caa3c0c99487e31ead1956632819f009a12e427596050d7e186c32a8ef71e0e1f9c3e7876903ba3be232acd1b016e12e4275860b0d7e58143ef82e30fce564cb2881a703ba0714112881b12520bbc153919709a23354667865527d91f7e9948f2305ba516c1c48f088687144c43a419f98ca067c0b98ed0833f31940cf81731db1067e0b9804d18ca3b346b28ec90c2212e416b819f1daa4f2c4b388b11d9e243ca1e8edd0da6116c2bd87630f85067e76682d70c2235946b4861b05660a8463082ef03ba5e1c43f407590ba1d6a026c075009a067c79f8efb1b0a360425c82dd0c5a0d0c2a593291e761b34b028f430fda142432c95792d1d0d0e77d803d1aa620848e084b905ba360c6bf848f1e7a516c786839307123cac3d48f3b0ede18eca2f8f430a12143428a86d309e61b343b792b30cd619b440788c1096234fc60682170442314c3ef8570833f12e4263819f1e06365c3f18f5710064ca400e807d1ea24c449f795d10bfe195c411886f2c0a3d7c1a183970342042a3f1c4b90ee60e247a885752bae178cb028f5e8ee71f8c78a419f8972067c401932900be58143b9828b1e0e1d9c3e7477397a2206c8cc8823121e0b747aa91cb0f9e132c3b480d517923cba199c6cf0fd9067e5e8881b033e3c041998eff2f5e3bd41c98ef909771dbc3e74333833e3c045e8881b05ba5a2c1c486bf1dea31d430581a7024d067e199819f05163d3a0cfcbd11042470440d8461033e0b74a2d83331e220e4c79796791b1236346c58bd11046243c16e84b90c161b348e588750e2e19ac33687630ed2163c7aa88f70da615ec2f584f3044a306a199c2dd09725a2cb0283890d7e182c38b812703ba0a9ca2d897b1eb50a9e78c87691e15067e0db851326221dcc5a8415b8c16519a03ac04d00ea067c77d8ed102b619dc996937726020a1c79e82f1032e5f2c786419f82e6067a0adc4b902b5099e47488ad289d067e7648ed90a26) (ReplayFast.packedGroup 6 0x154a0a3c04d03aa31940bd80d12d4a05c40b1802b066e2f14b5d814705fe0dec22a822c882f05ec0b18337004a05c41a496a503aa0d3463284b9098e128c316922708aa115c116928505690ec61d88ed488171384256826c87df14bc3dc43e78106618430d82b307c30aa458043df88c250221d8d4971fa50e06a4b8fca854f2d44153427589523c3a08fc03b090211b2039c4c509d501360268073023e017483d827507620e047e0805d06c220449d143819f823a1c02e8e83228e465485e81892282574440d838107635a2c89c4381a28e3a1c7418189228215d402e84ad13f509d6039811f02a30174b3d411f80e601340a8811f1c0637fc13a8f7f006a0e0483b83b120ea12e42a5920b100618b432c812320aa2b14abc80b90af25a3c2b788210a121d048e089990b510ec6039811f009a09d4b4d8f7e87030e040a8427582a201cc08f8dff009a0184205967b2f4241dc36984a720fe27cc1ca9060823f013408f803702a201cc03080830702354c411881f100e48dcb4d83b10972152c401862d2842581400e80270c4661ec154808702ca5a3c2b78509223e1ce4912928f0cbe09d430690e7049a43ba1e0c5092d1d0ec601b8d53103e48dc411886f121e01847388e6d226a0b7415481df0d9a021c18f84a72c0a059c0b482f705e644f4400824d2846143428a866b0e890d861f084eb09b2185a08fc04d006e0544039806106c259ecbd080f902e64a2c02884a70816047c1d8913d13e60e5487243b1af42129c07c928b010602cc23184e115c60e543c682b30552186c57f8b011612584433e85951025047e07c928b226a4514154936d102e21bc5718395221a047c0d0439595a60f7a1b0c151009a01cc6d88daf07023ef41b08fbb0972152cad8968b28421964abc86b70d5218a42b7827b0b0e18f21b0c037010612b49b681a911a6204c40884d90b16211c11592531f1e47ac3589706835312b4237415180e6013403081511c0237f483c81a91efe00d49b482dd05521b349ca881b103e47448cc923705e65a1c0f9c0c3010d06a60398151009a020c07c82a9261a4184159861b15a10546026803700e6018405981511cf239f40d48fbf03be5a6c9b482dd05521b349ca84a7226e208c40d881f23a210a44879199246e0bc4179808702ce05a4400887d06c2222c44e8859072a44fc1c181f301a6132c3d283e908a50e0e2bc815513c60ecc1c143958cee0b7473f8e7b031258141d890bb229615cc492815508a2278c6698383899e4ad20d4c0f902e644dc9b68813102e4a0442f886f15c64c34052816d21d10546026803700e601842728151016e46540d4936905ba0aa4366881b103e20840749395233248dc8e082f105e61134b43808703d205940b4822d034e0e0c85c8e1b1c3e079cba385af078e2274ace43838cee021497e819704c906a601b8061035202b405c960305ba0aa43669395103e07a422692370136021c860816508a2105c11641a98106607c0c4957d0e6a1bac398837b23e6305c0ef4151809a01cc0418151070603e49458ae3261a0acc30d878d035207041548ac716122bfc2cf839487070544039804d01063ef415486cd037a0e0c0918b3b1f1d0e0e33b82a91f7a36bc6d884e5006e01847608fad0b5606e4aaf82f125fa0eb41e083c307de3f14369814f1f7612b4896936c837b3e7cc3182b30c3632b43a385e31389054602680730106054407c835d0566186c57183890353020c1548ad10b45054627280371b6236bc15481891f1e03fc0f6821d0cee2cf459f826d1f5a069c1d684ad10fe4ba41c18fba80e7013403083e700e6054425782a903523b0c961948920ca204c0d39889103a14249689505072e422c1c995cd20b506a67c380f9037a4c34832415180e60f9c026803b00c212bc0a893ef0a2e0aa40459489102202b40d4920b0a1e455228bc151062f12bc2af4151895e00ec0a8831702e600ec28b948d116620649b045178076118403080b322aa4db440988112332143c8bd919d030e03fc26c82f1003608ac571823527410c5e01d84af02a22fb47e941518afe4ca496681512cf6014418b41519f965ddc236407387ce013401d806100e6424425782a90a2e3e1c76192c30cba419440982f1103a05449684517807612bc15484e5010603e40b990832c221974136881105e222d49fc932d0b8627c2039c3e7009a01cc28b857b1d5e3ac425793ef0552459ca448189015915ee8ca84af27de157c8668ec3055243e4a4483932f69157e154988929121424abe80ac80e700ec07c928b00e605cc257915b09c20aa49b6826d102620440f488ab233222d4a46919d06e2459c178862303b619dc14386bd128208ba039c03b095e157c5f680f909ca4a2c154826d0cba07a40f682f1219a070433b8ae30bae01ca2afc0f902e612bc272803b01060d74159861b05522c0457f961104da183c2e1881121e622d49fc451780763f6425782a92c22204c40888ab233252344ea8fd2890312ac4ec440b8afe4b3418b43338ece1b2c4e7867f0d2509ae17889e2849b0b74199414f8da612e431695790d7611743a0824d0af5044e01d8d53103e48dc40d88b523320b7403080b309c209aca9f93f905ee0bcc0a7803b08c2052c45a82dd0956526c20594cb2c420d4c08982a50c0d0f9ea4b804c870718a430d8eb286bb)))) (q (q (ReplayFast.packedGroup 6 0x341788bc52a5a182c8c88f20832b034425c81bd0c5a131c6ce817b1c1606540d286bb1eae3d441b486871e4a0b0441091c103e6042c2038f5f0da64abc0a7874117ed07ce0bd8e0b097206fc0d284c70d760da4343862d1b3a191c22c8345027e0accaf983aa832b12e40ca81a580a213aa0cac17b1c1606fc25c86bb0c1621d42849275027e15c41a288d88313607c0c4412f8da613ca081c11f009a043c068812f0d7e040c02e86d318ca06f40ca8f391ce239b489e913500c200d4154936905ba1d9c40d881f272a474448f9199246e0bcc0f980d2832b047c097810318ca034402681bd0da6017435f82dd034a5a6c1278f0d096e065405e8f3d104627ac48786b106862f14235424f9e861d9c0bd9689037e3cf42f1888d1e5608ec1a6861b07ba0efc6a741a5ad363cea0cac1b100da04b4002825c820704bc08f804d01a2040c3698c65037a065402082dd1aa6208c487860b2266525c0d2943d1e99040e097804d023e040cb4480d1037a3194270825f0952533412782832b9a06c4c27881b0dfa24ac3338f250a1208ac11e970d0d62576a081c0d1037a31940bd86d300da1384020846100a202ccba084a9299a093c19686fd29324db41549889034e06c42cc82d1072e204c0818283069a221472486670dbd0cb6a6680411eae3d7c7928575025a178c14186d90ef9093ea6690f9049e3d42141d4cd1e2a093c851425fae82047a097c11f009a043c068825f18ca06f40978f39227244d47388e6d0d9a018401a936905520b748e893951046206c40f82f105e6243c8cc9237010e030c9c49687099644dca1183ff227904be08f825f18ca0a0c79f84ad025d0a0e08f82dd01a2013412f8c65037a5a6c79d867709d6129c929890710360d0c05e84b7037608ec795425f823e0134632825f032a12a4a668283025f0aa433b812e85070104792867724a62c3c454839703aa277a0dec52f285206f40e58337079106f60bd8d0d0379097e9a384ea832b06547a4806113f2093e154810283d712ec05241a5895e3d120cac4af1e91051e05b8cfb05821de4ae690a2823f01340bd814723f6047c0aec4b9098e5a3ca1086290a6a05742c484eb00a21bea0aec4b910060074012817b0a9615bc68d9251289a085c912813a823f065408f8c65009a58fc17782b30ab6186c0ae8ae718c1065608f804d028e50a4632963f02f607541a681a50da6186c0ca81eb11a612b47dd41eb8ab60accc3083b1178232b42cf89a51975069602681d5023e051ca148c652c7e0acc30d8195034a3f043a38f9e834b31942ad8c2f30c211b20cac61b1da23b6422b8ed4823f051c026817b023e1b4c0ca84b90a965a3ca1088030ade300429a9227244a09f20cac11f0da61afc026814728525a242de8c652c7e30bc0ca81a503d63eec4b785ab05521384aaf832505e221a433b823d059e461c11541eb870208f401d94971fc2042c15481a926da1144124881705a255720d2c0b31da23b646b189c91d9e3b4c7658ed508c2620c3058693036613842548579120e242c12f9197116a22044568d5f0cd619b423c86ff000a07aa0cac11f0da60144026814728523194b1f817b03aa0d341a48171034a093c6d88194849f05ec0b180fd2e1a14246178245016600ec1c084e1095651cc23b88a9116622d440c83710506138445a835323320cb48ce953f01125844219814907220fd20d2c04d02e20d240ea8d69032b2cac3f782e70f121164212411f809a015c0a38c652c7e05ec19f811f0972152cb47862d2842200c32c856f0a6a489c06286472ed20e741d388c72691047e0268057028e50a4632963f018a047c7688fbb06c20aa42568869049e3f140ca87f31f59065633b817b03aa0d340ca411fac7e06941f3811f07010f9e632963f1db23b3c769860b0d9a149c1d8971706c2241a0d2c33f23f631940bd81d507de0d349a5819586925aec5668bc5165606540d2834f8f125bea0a3c04d2c7e051c7e0834f18ca0134b1f855b0566051c76c98611f4e186c03083e7095e326c8dd84b909d220444eb8380869f051c026963f1f82013402b814718ca58fc0bd8fd91db2139401d82a9095e09b40f68f97311649d20a3cc65009a58fc0a3834f1f5a3b4416d846f05de3e7c14f861b0566618c630446f809a58fc1a78fbf09ca31947688061028e3eb416d817b037a3ef441e86cd0552557c178846f0da61e344b78fc50bc632c48f08d2688df4b9402b8697037e0414a5a92752f4647fc1308cc2869f051c632804d2c7e0d3c1778f9d0c360accc30855b18c10d3e0a3804d292e58fc63281bd0762015c0bd8ed713923b3c30586cd0ede5c5c483890b121a465c45691c1047a0d3c25384eb0da61e3476e84510bc65d1c57e8d2719ae069c2848b6f184604fa1a7c47908ea001428485f124ea3b2a0dec1d7299e14bcbbe834f0046026c3c5414798ca0134b1f81471da23efc2378f9f053e0cdc0de8fbc88df0134b1f81471f7e31947688daf1b6205ec0ea834d2d4a5c340b18f8f0a4603f49a589ac828f01340ea8c652c7e051c30d82b330c20cdc1d8846f0972156c6568c9b095e0acc76b8ecd0bc62742237d861185e115c154846d8a3a0e0222bd86105663b3476982d705421b342548bc1195a167cbb9433783aa05eca67852f25f24084be292250b0215b42b8815f0972) (q (ReplayFast.packedGroup 6 0x15cc35f80b31e423d1478892bb05ba183412a806d04d507aea9682b30d7e3b547eb8fa31f8e27043bc860d095a4db464c8c9b102e492c43784151941050625f969d0a5644c4a8288eb090a1c6c10b933e8237013425f969d0186036c275805100b64ea425293b281b72e8c10d97188187036c16e804d285e126463284bf2d3a13ac35f80db018619dc89580c70a12046c0a082630a5603e4188882310de07aa0a0c2dd0281098e8cf8243285507ae33b82a9063e0bc40bac2c925b20bbc1de83bb27750506188882123820c0c7ad8f071e5205d495d945b02821cf41788f190ea208d43bb41758c1a3ca208dc0db05ba046c02680c3018e14ac06d84bf09d61afc24c942f02ea17fc241942b02ba1e9c2fb895082eb036c08d92d11036319402684bf0186031c295952d093214c44d28521225615cc15984eb0d7e5a7407c919f171e4e640ba815d05e207aa0bac1750c1a43f20bac1970cfa098c4f287bb13e9046e632804d097e030c063852b2a5a14c4290912b0566036c27580510d7e5a7407c8499285e3c8495d82dd0c1a4644178811b046a07ac2fa894c818f19dc25f84eb00a25a7407c84992766031c1278021030a05d41108ca9034a0b2496c85bb080a0bba188d59313290c0e3f68b651e01098e570944121ed093e25f93b3090a15c42b5801d0dca1c5492b93f706d20cd42a940c381b6013425f84eb00a21afc6328499285e016c62f93a9276617fc30a86130a121484895814f05ba04a4178815d0236030c3f6841d0ea10576ab584cb01d104a633b837d2dce4af208dcd8f1dfe3d3ca79945b1e21030e0618f0081b70134b4e80f9097e319424c811b02520acc2ad86772256093c06d85210a6226940ae82d11f3a098c16f8cbb240250ac2c885f71aa10b7e3b389be84c70b442ff8689032a467c1c2819682bb013424c84bf02365a7407c812918ca0acc2ad84eb02ba19dc895824f01b614c44d280610d7e50bc131848328561e9c2fb894d05e21ac41388fdd09ca557a131c04d093212fc08d969d01f204a463282b30ab613ac0ae86772256093c06d8531134a148403086bf233e2e3c9cc82711fba0654272826303d509c63b38197a722332465885e50f92324a06dd3b3090a008490086e52496164432d81c3032e036a127c04d093212fcb4e80f9023604a463282b30ab613ac0ae80610d7e50bc7e88fa309ca1de4aaf860d05e2069429081eb090650ac3d385f7129907ae895919f18c24b6417783bd077616420d2d12b0cee4ecc242802124021b9416492d92e7a16420cac60d1f55057676a8ed71d9a3b7430687670bc632b44f68cb08253046c02684bf09d60144b4e80f918ca1264a1780d100b64ea49d985ff0c2a184c2908129225608f40a782df02ba065439887331b7a373419e85e30d090656028946929e61d7c43d81e704924bf49d5830305fe1abc1889579045a1794605415d9b723f447c18fb129e608747c9414f96560e4c2c841298a123b5476b8d691dba51a457e8b2b1391046e02684bf09d6014435f969d01f2319424c942f01a255242958c5f090a4ecc159855b003a00cc010812902363e142488f7b09ca0b5c1369561095a0bc433b8f810592226c177411b8a5612149008051029e3e7492282ef298a16ec62e8c590442046a0a7c52b090a031caa48bcf03ba1e1c43f85f5171e253417f95790ae215ac4a7861e8253013425f852b27660084242969d01f2319462f855b018e552427580510d7e126476b8ecd1d9613940f682d72ac20bc433b912b129a2e3c96c82c90bea529c201887e823f0bc426789e2820707a4b0140c395fa3c1a026c04d020605ec0ae8129020612e4061810180ba13aa061c11f029e00d403080d1009a06f4094810f032a069473c8e7d217644fc0d88579305e0b74411881b103e0aa4366886f2332465c91b831f010e0c9417b82f30202030c1c69603031e216c3958d4c834b065408f814f006a0184068804d037a04a408781a526d204b4411881b103e386c70f886f233248dc16e94b32d0e0bcc15486cd010e030c19241a58f3a42e20cac14f009a040c25c811f0252131c0bd80b7021e061c0df81f31c1606949b488930d76208c40d85230a6a0da4487886f10ca46649a5868705de0654052816d08790656a59968705e207a446d88d6829f03440268103037a047c6ce81291e7a3cfc79d84e505ba053c44a8f0c829f367479d857509723cfc6c084c702f606fc08281f31c1652d4795814f0e9a178c7a14129809a05ec081812902bb47ec0ae40c5aa66015c062854b02f660fca1088030ade5da429a92270c8e4a3c3a0839d118e09c2094c11f020601346ce8195025207ac127825d050706c412fc4af17c509762578282849f03440de9167219a35144159237204907aea4b8194825312e4263817b037e382c0f981a50d760da43438c7d11261424094419581a2013408181bd1b3a047c0ca81eb1eae3d4478a84b70c3907ae026811f0206065406881bd1b3a2f4440d824f03d63644bd78d7283d7013408f8103032a367406881bd049e12dc12e81eb1b3a075420b860b0566186c4e38f2284bb06546ce84b901a206f412784b717a220848e0881b08c205ecbd78b512e8e199c78c86d304ba57ec25d8f0a84bb4a1422386ba849f36745e8881b23320b742478f11132e1e3ca4a94d31e5e) (ReplayFast.packedGroup 6 0xf46cd80691e9205d413781b7015a0e5c386899a80d300f40938c651b36065c25c815d00d20e5c0358829103a5744ae5899b0e1a02b2035c12718ca0bec27380d52a6a017c0f488032e521dcc7ab4069897236646ca82fb09ce118401e80b319f6208c40d881f10de246c8cc883706420e2c06a9535085651c402f800b00d601a445083351006200443e86231eae20ec35186a707421b240b7866f2b42163c0da8120832f049c63293d71e4906063058b4482eb60148f4412788e201340ba8c651ea600f47ae8d5305ba208c48786cd0c16472c0938667038a077413f8f171e6a1e3c7ac417588e201349888c650c163d720aec6bf2d1504960058069024204941c3816e829305240a7c4bf275105266328f2a823700fc08cc2e30c1a2bac05f4059869201645958acd2d760b9c30a861330160dec37d853d0a0d030e89581a504c604a2010c04d097e50bcb4e84eb00a2008406181190cee046c08f849301b6053c0a482d1072e0b54b9a870120ca1ac44f395d08293046402684bf2d3a03e427580210186053c1318b8f0236047c06d827b00a251a40a4942f09260a14154803500c219dc2c986bf25a2208c40d881f10de46648cb9237063e0c9404382f1089a059416492d911ba100c11681e92a7e4e248418503099a431a0a7c1490232013425f969d0042030c08d84eb00a2126408f8493055200d413d912b0cee319415985930d7e1214925865b034e088405c85710ad6206c9fb85d10d7a08ac17891d321e5052602684bf09d6008406181190236047c1428051092644ac2b986bf18ca50bc0598f031e4a3d2478a95d105420b548e9846300da09ac40d411fa25615cc2c984bf09d61afcb4e80f918ca1264a1780c70a12098c08f82a902520bc48e9906521fe4d8c88341298cee05d208fcf031ebe4d8c7ab411b809a5a7425f84eb0042030c08c912b0ae619dc02880f918ca50bc0598f871db23e9c03089c10236124c1428fcb1f2e118cac281ad01fe204c40887ff108e08ac11a93ed0d624b6a08dd69d01f2319425f855b09323f8489582b30b263f6406385e30a62098c4d28b8f27321a6c2f286488233030c010804d097e13ac02886bf2d3a319424c942f00b64ea49d986150c261484895812905e2046408d80db06a9046e2c9814f02165ed41cb87fd08a247447af4119809a12fc275805100b64ecc29093a90c2a184c895812905e20084b4e80f91b8a1bec1aa8fd9009a12fc010942f2d3a03e47c38c651db200dc15480c309d60144be5865d1f2e12b408c8fca8187008402684bf09d60144b4e80f918ca50bc061811f0cee046c87c908b1ea21de40a4849304ee4554056814b8aba56120a4c021009a12fc63280c302363d44030969d01f21de4a96942f211644ac33b811f09d61afc8b380c709ca4654131955f219a0bc4af682c9010a0bba0a0c89b16e9047e02680c300425a7407c8fd3023714ac0a080c68187008402684bf09d60144b4e80f918ca50bc02d8c5f27524ecc7e9908b1ea23a9c30a86130a421bec895827b29e623848b3402180420b740108181006a018408f80c3009a0a140a0811b097e13ac35f969d01f2319424c942f01660c44411881b103e243c4379237032e0574349868d05e21d9c3b784cb099e0a44a77814b05520c9417b82f3010e0e34ace81491142227441f885b111205ac1c18e36832f465c0c0811f009a44ac2b980c3050a19dc0a08c65097e046c159969d01b613ac028849301f21264a1785ff233e12142448b8f0a620d5410089a50bfa1abc356862b25b20b2446e822b2af211541d684030a0608b415481e904e2063c4e141818042047c026912b0ae6030c142811b097e13ac35f8c65285e12dc0c0876705ba065618888231042243c8e080a381461a4a0c0c021018601341428141097e5a7406d84eb00a21afc63281808043047c02680c304f619dc0a08c65097e046c159969d01b613ac07c84990ab606541688f9d004214c438089a50d6209c44df402181f20b7c27593b3090a008492596930cb632c4358822505ae332464987c91f550656026969d01f2030c25f80db023631941598141023e156c0ca81eb09d601442498c2f050a44ac35f8499285e065c2988263134a082c7c58fab05223f3c37384e1095a1d44aaf8c5b06562eea105c6bf0ece09c46338cb11c3a1ac42ea86ab05de1f6c96c8cc5080615941164197809a5a7407c80c3097e036c08d8c650566050408f855b032a13ac0288493185e09ec89586770d7e1264242924b0cb608842b8856b27ee174435e82f10c9d065633b84bf09d6014424c85ff032a467c24287670a620d544d285fd0d5a065a0f5c04d2d3a03e4632811b097e156c27580510186124c617811f050a1afc24c942f01663b247668edd1da63b2c02182d70ff2118c27080ff120e1ffcaaf9197046a0bc496d91ea823f01348958573018609ec1428141023612fc275805109261afcb4e80f918ca1264a17820b03d600f405680b910360c0c196833705ba0184059815d023e55aa19bd69b21850cb602684bf285e126463284eb2d3a03e402880c30926046c0a0827b03d6082c01e8285015a02e440d867701b617fcbec919f090a08ac298912f06a90c0e02684bf285e126463284eb2d3a03e402880c30926046c0a0827b03d6082c01e8285015a02e440d952d2256))) (q (ReplayFast.packedGroup 6 0x208c48782dd01061dbc39f819482030084105825702020244026802d00c200f48b48eb522e2574416e881f246e0aa436691d1272a021c17b82f302ce05a4443887d09d623fc44e86d50f6e17a44468452827b1b8437941038c2a1bca080c02d042e139c0808103009a074c27580512d3a036c10b8091005a018404182250b1204f2112c1d32d3a008402684eb0daa014406d8217012200b403080830bba1e8409ec21f027a2ed4ae8420189d60144249969d01b6579c2c585470a9a302436a87e50402007c96b82212a5615c2100c48912b24eca080c217036e04020e9c201009a074a10bc201009a085c0e9c1d309d5085e010804d09d6014424982251d3e1afcb4e80db005a00f40488201042e574440f9237104621bc487825700c20aa4043827b02ce05a410f90f510da4aec21482f310fa22748b087f90dce114a112c02d007a0244100821726e6574210fc05b20d9085e01091431d56124c8ab969b22d90806100820b805a0404a37941484030244010802d00c213dc0f5ce6b22d9074e35f8021005a074c0f592a7229907ae01684e725ba20a440e95d10201074e01082f10d7e0244026802d007a01746a988231036246c8cb816d036e07ac90588030a96009c0e990bf23d657841d681e93031074e273866903a6580a0f5c03d0042017401681eb03f75a6c89d41eb80c22ee20b6c8572285024602680910afe4b342758051004205b429681df8a3e0ca20b6c4ed2a0a44c410b822125d62e542b8414b8afe14ac62f848522621c6c089d84904c902460488113004200b40b6954918be02b40ef915d22020b540a541df8b2604020b6c1df0226164c010810122910246048804d00425a2c68d84c7034a077c08985930daa04041099149104614ac62f890f10de219464a910102da0292048c593020202420efc31700590696028893b28422e040ba820711925da20bac93b1702152c10d927e822705d4c0f85930202044a0bac02d232a05d42c9810103bd05d601691950b2600840268101034a5cdc8598175104621940f590bf18be121485285ff053907ae0168593020200848598175103e22b48e48090834b1d8c026802d232a164c010810109d61afc048821305ba208c48786930bfe12140d24113812255f428f852d038a552463c85bd004200b410982dd10364664b4381e92d3e4f0c222875503d62c7461d81b5080a399c889811326a23a2488e41eb804a1cdc25e924d139a17e419a41df804200b4284852b311242fa0d2d497217d04962a485812f010246010804d005a018475d8ebf034a042c0da8175103646648cb812521ae4654a7a917103d213b42bf827b1276176c9a991610a8e4934bbb86fb012216ca0d2c02d024a008475f8ebb03ba21fc37a802d21ae465404f9170824b0084abe95490a1262248a64101805a018401e84e7177246dc17d8829103a22ac0ef81a525a20774010802d007a034416882d502020494ae584ab015a607c63c957d03f61e1c284851f08fa17fc0f58e492e6a4d4474441eb8b0a5de412d94f6820307ac026810083d700b4aa4852b18be23ac87f91952145077e01681df00c246dc414881d015a14a20efc03d005a01845dc804d034a077c8a08ea51d4e020c1dd858d032e04f20efc03d005a01845dc8ea51d4e06948db8829103a0bec2738021016e034409292d109560b443bc83bb0fb25ca4760858d1a36087c9a8834b12b906960168061236e20a440e8175007a2ee4085408587765c9c042404d834a129c01681df128e12fc026914c834b129c01681a50abe00b20d2c4a727de11c402681a5226645b20d2c4a7128d05d60da89b2824b00f496e8c7b1052207445597b12b9504661288b47000d02660108f3480d306dc5d3402d824a0084034811918ca3d0425f8da1007a0b7404c81752a9214ac78b802d09090266010806918ca3d0425f8098824b0464632816e82330694273812500d200f46328d971e7e12fc08c8175036e0becae888231036208448d9199238247a48db95351e92017c249968b066a3d5c35f86230aea1a9c2e38ce70b4a621472d41a580d200f40878c65135e12fc08c81eb02e904966328124832f2cac4da4125894e01a4092811902de00847a08da12a924f042958f171e4e1214171802da8b600b47ac411980d200f40878197135e55249e080ad0231065e0348f3f2a9202b478a80ff0a561214aa48f151b360becb0d8f57005b13b447584eb226209ec0169244824b129c034803d021e02cc0ba81b7034a26bc0f58d951b32365c05c881b103e466441b91e9236e3d24258800f092623044618f5710862d441d081250cde065a0f5c10f00d226bc16e86c10cd206dc01e89290bfe4ea408cc1191315069601e84a702ea02640b741978a1a1d0a04cc03d1aa620848e08823121e206c16e806900423d040db86cd032e3d6463a8f17034a199c0f58f2725761b9c39e82f101323cd20f5cec10e7e3cd20d2d441125239a479341978d9a00f46a9881b233200840348f411b3e06dc05984931e96118c270806d233a0bc413d8197288257f479385470b95065e8cb84d10cce09dc78b80ff07fa4fb20bac99b00423d4a0b7c0211eb9049e9d4805b1656407a035ce610952110a034cc65024e00f408780d100d2354c16e8823103621dc487886f1236266c2469843124d01a60cb812718ca) (q (ReplayFast.packedGroup 6 0x263a01fc023001a5054414881d00c200d45dc92d105820b6401f80d3021608ec1688e491c8e041644f814281a70034011802b007e018401a8bb904b900fe2388061006a2ee401680d68057008c01a800d005600fc0529415233660b201fc02b033a008a015c00d004631240118035305e0184006802d007e00ac5dc908a805700340118035305e00fca0a88291156061c030942f177245040bd802325a2034c168970d02c6142401583b901b9034e5e88146807f008c01a800d005a00fc62f97c701a6035e4c1907a81a7008c01a80611772003201fc1dd0046003408a8061006a2ee40168bbf20c9008e0828f57004604147a4812d020a00fc006817b09722e8c02084e70d2a00b405b80d105f6034c79282c105aa206c8cc94d301aa035c78a805f03d24d5c0df8e0b066a05344048f511d020eec0dd82ef1799034e6cb817b047a051478a80d32252042c6868f50828b015c70588a50a0904b6082802d1e0504160068181007f04b4a178f3d020a00344c8803f1e3a0024000817b0cd251d43e38b4505ba46dc78680bd0bfe5a941f28148825b0414006802d1df612fc42b8b45006650b2082c02d0259008e0168023020a04b679f942f1e0504160118105285e3cf4006866900da118c0968f3b26ae51d4786412d8cd2118c27380b3025904160068669004601b423184e7005a02cc7808efb020a3bfc096c575110a24543964105805a5524a3a8ef4804760c4006c145001a0084030812d02ba008c8a18eab22d2059c892819505b24b4408294b121f5065627290cf2bd207b4b014167816e059c86781ed13960ab20b3c0b7077605344e581d2804700340108145025a05742979357032a066c86a81e3014a06bc0b3817b03ae533cbbe857100461c7c27587eb0f15078e0068021028a04b40f1815c8337066c0f1c1e3022b4be438387870a5e078ca00817b299e04545c48d6e8337066c0cec1ed072e0ab20cdc4e526ae14bc85990d7033a0b940f480e9204205ec0eb977d05e208f4116940103360b3a0cec061186106569ab8035229242fc6a28829103a0654c169112832b3a2c747852f03c61c1c43f9401048635bca67415d805a424c846907d005a388c0168e111c1a00d496882ad103e07b4456905d18f255f438e85090a3e11dc9a884ab1d124212096c145001a0084016812d20fa525c84b412d828a0034010812d032a07c40ae949721ad05760068021028a04b40ca81f1006a06740ae8d53058244120aec1bf02f6208c40d881f10de4664456968703d208b422691c9220a526c436815d22c106760068021028a04b40ca81f100ae06fc11d9823020a0e5c9684105820a06fc0bd847f068e41bc11d8e0b00ae018440d881f233248dc4569687267607a425391f9045a2e8c0ce845f09d65cfc11f87f1158a05820f8c0350aea453485f817b03e243b402b823b24ea444c28481bb186d07c60df817b00c22bd4411881b10de4664b4381e9045a1134a52894b10d907ae284970c83a707a41564195828a0034010806122920654096802121aa04140e981bb014a05ec0b141d3801a00840a2825f229104b60068021006a01840968145050645220cad4b1220105b601a982f103e48dc40d9199005a13843e592172e91059e25c86fd22b905160068021006a0184016814502ce04b4a17909282cf0034010942f028a00b4849908d1a8a317c4149067103a564c84b4145805a059c0a2942f2a9242320b3d42f20b9051601a802d285e424c25f84eb028a20a440e8e94828b1afc0168575097e5a1ca5981e905e2021483881bb02ce425a006c00d02dd034e47e864c801b00b40108f591e0a1394a178f4108c201040068f1703da1e3c04c8d5305ba206c31b91992ab23d4ca698667299e5df41e582f108020b2a006c021005a3c14a178f41008213946a9881f115a00347548f4a801b00840168f05285e3d040208d5310364664411886502f6382c0df93571ea604146d08d9f01a212e400680d301aa07a4178808507f6224c4a986870a1206ec3f48f26801b12e4a178f4105ba05ec70581bf008236846cf800d00be12842a786871e4e564430882590a1205120b4c2dd2ff1052ea9484a0827b12e4ad284c7005e016c10f85492a2e1b843778b2b2a5626e41244119897e087a081c669054d040625f814a8123508440197f704fd013637086ef07861c42016c20b01220084026802d007a02dc08084e5232a040c8b690d7036e5744b01881b103e07a48cc923729660bc4042839700423afc75d808305524db4b089161095e56948a6813d043e0acc17789d30592199c5a84103805a04048ca84e50042082c12b806126d20b74411881b103e2084074890f233248dc8e082f105ee0bccb4381e903e2040c08c81b70d0242fc746808522261dbca2f85150a1a1b349ca87a5089e09e208cc103005a0084105809100c200f40f5816c820700b4080936910364664b4381e909ca0b7407482f1232a082c0488021009a05a47568eab219e0214892811921f64ea410f823d020504669b4881f106e208c43282dd053e0cec08c4169820200b49b4881b23325a1c0f881e909ca0b7407482f305ee0bc441091c1232a06dc2ba9747036e00b49b4881f246e0b74010820b04ae0134030803d021e0aa43669395010e05a40b384531142216c73280851c69059e9b488212382) (ReplayFast.packedGroup 6 0x8476d801b009a01847ed968b005e152425f95a50d7e13940b681670a621c6c0c0416782da0034010942f1f12372c6e484bf1372184c0b3416d801a0084a178f891b96372425f80ef275214c40b3cfa905ae1b9caaf8fb705e20eec9be404d801a0084a178f891fb63f34c2f804d1f310216298937c809b0034a178f89006e372c6e484bf055212b49b6840b0cba204c0f482f110be0134042821f1f6e21e47d4402d803612fc0b684c702ce15d4a178021001a03440168d651d920becbe587031d96241cc218ecf134200ac766402d82da00b40b341818a9e1524b4e84bf2766121400e805b066a156c15993f7093a088432d402d897e131c2ba8669001a1b145a180cf005a1c0c31187930f2a241c24f8335174a1c2cc21968b003a01fc02895170912155c2ff868b0ec61cbca4781970ea105b60b38575001a05b47698db31b6a2d0c3818fa1120e046459598431f5d05b60068c2f02ce15d4059836d105246da0b3c00d1dae059c4bf8fc882cf00346de8dbb0cd212fc010968b0d7e2d0c067802d1f4a188c3c9811900b6127c19a8ba50daa545c03f855705021cba0aed521282905360068fc51da21e54016414b95da50520a4c46309ce02cca9e828e828f52a4a3c41278aea1184334812681b71184aa280da828b1bdcc3b41438c165dea093d5272bc504569a888db0df5036e170975e8037006c0108c6501b65e840b980f9094e035c08a803b024e314409bc0612c7e39ac84b4127af42129c07c80d717da045608a8513008a523445488af232e20e48e08137024e3c5a09bd48d115222d4096828f1e1d04b6a4688af238220e44549197008a144c093cb5f0d690456b1f8f051dfa0becb0b8f0281b7045400d898501b50456010800d1fbe036ca4b801a820f165c45b40db98ca00340108edb00361184363810724165c1406d4107801a3b6c17d8ed30952585c76c40db801a008476d82fb09ce02cc25c94210c465c8c76c401b8042003400d9683097e4d7cb4e97a100a2124c617803f01b63b4c0838ecb08c615e48db8831055e3b6206dc021003600fc25f97a1001a5a0c9af8051092630bc06d942f0042003408a8fcd16863f2a08ac021022a5f9c4154115822a118c00682a9007202cc8ce82f12fda46c47c48f99102203fc8f581a90ffe0eb426c9760822b5f9c4244113897e1214089857081b7006c25f97a126be0144249969d01b60454093821b025a4ecc242857100b6044e38a8112825b0144a954115a6be014425f942f004200342c48114824f4d7c02884932d3a12fc06d97a1004200342ee935f00a212fca1786d50f42045610f8fa905522704a408fa0807f12fc0fe8200805b018417d86a48037008400680b318ca006c7e18ed100c23f04334802d094e12e47dd86c11cba00fc384402d801a008400d8fc31f8219a46328ed100c213ac35f82fb005a1a9401fc5730af21e4c2ee81fd1f1d006e632803f004205cc07c80d7003503a63b782e10d21006ebd084a72cf60174074801b217e1c6485b401b80c259ec02e97a1094e02cc2bc811520fa44ec01b80ff08c613849b681a91026204426c8847003646648f58235160a035208ac7c5128e41d2074c0b31e823c343ee8f3881af0704af583b6807f0034010803f2c7e3f0a01fcc652d120034b1f8ed11f1e15e47e0802d801a033c3e286231f76008e25c9420801b00fc01184e718ca003406882fb005a0b7407480d7020221dc02089ae81af00b40118c65001a00fc2bf82dd25f2599c0d38763017a464ca0f402d807e3194006802d01ae50a478140d7806a00fc0118c65001a00b408a810101ad045601194151052207401f8c65001a4b441f78396807f008c01f8061006a0454a0a8bb9105648dca178127204a4502093c11518ca0034011803f006a01845dc941510522074a17982f2d12097421a4115807e00d4011869500c200b45dc8e0701ae2efc0ac8b1f131e420c062c2d1027900fe0118c65005a00fc7818b45172206042ff83cd029e26ba01fc02318ca50bc01f8001008246dc79f879b105d00fea1780230d2a3194006899130624f5c4c9898b0972200ca10805f00fe51ec8db8acd10520e5ca6340238042008c632800d005a3c14a178f412d1250a47a984b71eba44cca78860b094e3d2cc2094668047008c632800d005a00fc84b942f229900fe01a80b7007e12e42a5920b01a6200ca10814b098e00bc85f914300fe188c37685f520fa60bc36682a902f6208c2b788070e724a3c32f807d073100fe0fd942f2d364212011c03f18ca0034905802d00c2045401a8257018a0ea4707905d004660ba062cc65001a12e4401807f2842152c0bd856f28f6131c23880b70dda4a3c03e94971d86441203ec54b02f615bcc1f880300fa01fc062827d040e04dcb859224822b12e4069908d310e60fa069c4b9012100fe016803f210a045484b403f807e034c12b8c65001a16f408a916d09b63af40b64115895644ca069d49722c100fe6329429001900ae0e197292d4e0eec1738ec10e1e163426c935103460d2c1cf4023903a12bc01a8061005a204c414985a801b00ac011800d007e018401a8bb9005a034c85e942f20b5034ea0a8829103a018401a8bb9016e034ca178e871d064b4416881050b55034ea0a8829103a018401a8bb9005a41ec7048e07097e4b441608397024e))))) (q (q (q (ReplayFast.packedGroup 6 0x31940628149829225fc06c414981b2003476983811f762d0c0a4414d81b200840068fc30cd2053209ccc65018a5a2c2de80d90042003436a81391db6525c7e1852b2a9232540ae413981b219a463280c52d161afc00682fb0272188c0679405122a24743029281115620c476691b729a6317c0008ecb1da20714305896082730bec06c866900420314b4586d518ca014435f84b9098e13940598335093e2e94385801d00be01fca8c86a5236e4abc3c98829027205bc23088850ae6257c292416f81b2003476889b11f59031606c8021003600347ea8db702de3f1c6328ed516863e8c1d88b1f018a3ef20b7c0d90042006c006897f1fa9052662f8fa08207003406c802102063e240b7819b02923dfa0cdc00d01b2040c63294971d91040e0b78021033603e41ae8d110206419a0cdc1a302de0d7406c8b43130a066a0d1c16f01f24f241ae8d111dee040e168810282df0364010801b001a3e0c846816f1dfe332c4bf908082df006c06c8021211a00347c18b4302dd052662f848702923dea0cec05305e9066eb48906082ef317c29584bf06ae12142b8839b108105be68a9062820705bc06c802102ee31940b9969102063c120bbc16f09ca036405986690d8a2d0cb48819b1df6076c230817705d9066e9e4816f81b200840068c651f1205265a18ec881b3066c00d802101b245b46328f51282a20ac45c8173137503660cd8173033a066c0108149048a068c632963f01f2052c1b381db1a2205bc7818f57003e0bec06c8f150b0a108cabe985d03ee55eca5a810b0e4a147cac4855305760cec66d8cdf0b82337206cc19b01fe03640d58362834706740cd94531e9106760cd96910042067489c898522c106760a48039035206740d141a9afda05220d1c149053e138401c819b2d2200848a69171095609b40f481ed01f2617486b419d8afe06a20cdc00d00423f7c00d8fd302921b1c0cd8fcb044e3f04a1784871f0e3b64021974483373194006801b1fa65a2c0108fdf0d8e052476c83af130a077411c88511f8105760068fb71db63e247cc821d1fb505260ae8148832b10bc2c34181847a0604139830b16b60b1cb99938483031bbc33c94e882bb34540ae416d8b72058e25c84c682bb003400d8fd318be3f040108fdf130a319476c414b8afe03e4276967b03b64de49a785550ac6550c4b64149801a3e9c00d90f900425a44882963f01f205cc4b581438dd22614ba290e4826319a43608708824f39ac8a441079cd6444a074c7d10bb201b62c4806b8eae0992016c4a9020e398200dc02d18ca05cc035806d003603a40a58985227103a601680f923b20b4458f401b80da01ac016817301f2006c0748055097e12248ec85ff05a20572074c669005a03e4059816d01d2118402691c90ede22a4a8680a481d300b498680b3024e44dc88590e50aea03a2093d58b2fca5a5a036c02d15c601ac01681732c7e006c010806d0262049c0529113028604de02a988c826301ac154806d005a05cc07c801b0042058c8b0914d056612b4a6d412780d60aa4036802d01f258fc00d80210ede1b3416d8131024e4762098c02d20fa1b9c98690ec824f05cc07c8055097e12248fa988d2756069c57d8b93095a1ec2036c021005a6224289813680d706042ba802d02e603e4b1f802100d63c147a58f5d15c63cd40dc876f0a863d0425f813123b21afc447406b830215d4016817301f258fc093814900da0654781810b00d60d6c79f41958c4e118c2ba84e501661b0417d9722829300b47a48f2d15a6268478f4127830215d4272802d02e603e4b1f80b302923d2477e86c10ede06e40938f39097e22420a4c57509ca00b407c963f016601b40ca8f030cd2060c0a481a723ea3bea0cac06d09ca00b4059806b0372060c79f8055311a3c5407f93fe8307189c2ba86690d821dbc901836d11ca22dc48a85a72fae126a0c0c02d02e603e4b1f801b00423d1c7808f5900da01ac79e805506b612fc09891d923ea623405286bf05a2069cacd824b1ead05b6571802c82c700b4b1f8053311a425c8b0917130be435a0a1d11d20e2617c8594103a10a46cc83e40d18aea554a016cc65005901360a191e3239100b6026802d00420034059801b01a23b6c7688ed709ce19a430584610aea231444181031f66552c456890f1dba272476693cb0286060c76440d1809a00b401094970302018400d816d0972131c026802d0042003405980d11f8636bc7df85ab09ce19a4067941505f60aa43cb85750056188c414882b1f1e0cd444292372f96009400480871efe05940b14181801a2c7c7e1416d809a00b4006816d03020e047dd4181805a01340b6800d00420604a4b8cee830300340c080cf1f850606270946306e105b6010800d1db63b4c768897709ce19a437b82fb281903d645a9199001a00eca0a8fcd09c212ac07a8370809b00b4010800d1fbe3b644c28fc0805b0134006802d1db200840b6968b0daa5a2c35f800d00423f7c6e084bf2b4a00bc58f854905a2060409e8fa6830300340108fdf05f65054417886f05520c8c2268b1f05a237046e283af077610843c182cc82db00340108fdf285e3e1c01b8167ae8a3f2a026c00d005a3b64a178f870b263e5c07f967300362cf47ec402da85e00842c9800d005a3b6c7c4801b1fb61b6c0168021001a3b6c154802d001a) (q (ReplayFast.packedGroup 6 0x346ef426d801a3ba2135c00d2065098e0068eea84bf0034772425d801a35b212dc00d20150966006900884af00347714251801a3f92125c00d1ee909260068ec6848700347bb423f801a36a211cc00d200508d60069042845700347b54227801a3fa2112c00d1fe5087e0068f72843b00347b8421b801a411a10bc00d209d082e0069040840f003480d4201801a40620fec00d206107de006902e83e3003477341ed801a40d20f2c00d1dd9078e006902a83bf003481e41d3801a41120d7c00d209106a60069026834b003481d41a3801a412a0cec00d1dbd066e0068f668327003480a416f801a404a0b6c00d202d0536006900c829300348074147801a41320a1c00d1de504ee0069028827300348084127801a35aa083c00d1bc5040e0068df681d300346f540df801a378206cc00d1bad03560068dd2819f00346d340c5801a37d205ec2dd2cc61a4a034c0ff0af206b402285132ba201a440d881f1042465c41b91c107aa4fb2059c025003a04ea04cc50b0a22203a030c02729710166006900f28823dba00dcc6500361b1c030401b801a3bac79d86c7003601647a88ed521c203b468d8f4480c3003402c8ed51dd603b427880591daa003477580ed0d2a13b42598f450222189c986952d05662c0a02ccf510cd20164a208f2080b33d4400d80591046243c8d285ff00c2053c79d40619ea2006cb5e805984262f4405e8eff1e7600340d38d8f1dd6016426a802181e608a200dc00d05a2006c0108e851ede0b7481f402185a23a1496f93090ef20a24010839705ba3a9c158402185a23a143bc828926124b7c7e98db905b60ac47d8401b9ea2003477582d105ba0b5c76a930b1e41003606c8099292e026400d8021001a02cc0308f53306205cc7a2409981660184006809901b2008400d80c51ea63cec7a788d112fe3d12062c061001a008400d80c52e4a450a062c061001a026406c802100360bec5a18147018a43dc87888d121cd031606c80cf0c460bec00680990036051c062913f004644d2062c06105f6051c58f800d0346018402980b305a2602c010813c8167514c030c0c5001b0364010800d00c203a406a80b3020630bc08380de8207040c2bf92cd004212e468d81a52d15041e0598061029102ce262810309d601442bf92cd2a66036407480d500c2008400686d512be02cc7e6860b09525ddc454832908f247ec0228f888167040ca9980e901aa018406c8107016625fc4134107820615fc01084c509d61b544af8051259a08e40ef91308207319404c800d00c2036407480d5292e3b5a074c06101320364010800d090e04047ed8ed718be2d0c7d240d5801a018404c8fbf01b200847e18c651da2033c311802319e10186010814b0132008403080d518ca3d6206ac0610132036427386690d8a5a4406a80a503ca13d4a708f231e7a0b5c0d440d5ad22018404c80d518ca3cf206ac0d905b602ce06c82fb09ce19a48e589071196245c48888710d8a25f4325831e80c3026406c80b3014a26c406c809900c20084b4881268167026406c802109ea02cc8809691229246cc0b9915c816713d40f2809901b219a43629415019e2d0c41486231c8a390c94088ab2d2243a443f803b0f022582050c0e904c9026604c963f014203640308e6b0142020c04c80d901661b14a1780c5029a5f140b740b380420034a178fc281430264a17809901b2008400680a1018a4d5c6328ed11db63b2c2308722814358fc04cc0d9020603540cd81af013251946908963260a1c74059969101423cac1ae83590c360acc78e833b0c1a0a8463b40a181aa066cb4880a10336035406c8b4301f20d7468d8142814302cc0cd809901aa519408180212d2205b47a0913b006e03e41ae985d014207a420540b38336035404c816d035e258c3b1930528ca036405986c5020e064c09c82d1033a0fca083c19b035e035404c8d210a12036417686c512c61d8c982813905a20b6c17a805321b902ce06a819b0132258c3b18d210a1251940e780d90042525c36687851285026663280d503365a4404c80f925a634441ae817300660b4415980b301b2186c01082a915ee2c0485f8611214902ce06c80211e1a3c5c13a978e8133139408180d5033606bc2be81072d22008407c8d1106ba076c0b981bf05a2074c0598f2701323d2c25483f883a73c7418d8f2a816703640598461038b182c7d94107820600dc07f81ed01aa066c0d79687167a087441581a7246e041c07c81a7019a505c168964501b2446c57b41bfabba32542b184ec820f5a4407c835d00c20364010810701424c9caee41af81aa03e427880210da906a606c861108c202ccac185090d1a478caa0419b81aa040c0d4819b035e06fc0b980d90086006c07c8c651e8a0bec47398771e7624541ad885f10f23cba0dfcb4301b106be06c8021003603e4632817301423d4c1599157292e12b4a6d91428353345406a41a381b2006c4d88ad3222d066e010801b21f631940b98f2121e212b44a3415d90ce1a4a09cc0d92daa26f448340f5808a239a06ac139018a040c010800d18ca30bc0ae8fcd1db600dc06a8fc318be55247d48f99053e07b420540d5806e003406c80211f9a372c27284ab23660c347d48f992afa31e438685090ec63edc23b82db116222a4459890f2332206406a80f52c220c4c349415d8272) (ReplayFast.packedGroup 6 0x1449af80732d16096409382f304de2ebc19b425980a25caa039c05100e5081e0a181f104921d9ca1788231042067448791c1036e0fa426880a282d70b749b4969b23a24e5441181a505e2114448782070ff22f140a64065a266019407dcc652d3a346c0b5406581f644cc0328253897212fc0b5c36d03e1019616e87b72c0a05ac9b4969b00ca208c0d482af121e4694734819082d71b3416e821f03e219a4577942f04ae06749d481b72fc1019636682dd006a4da415491d1272a208c40f8429100e48dc41b808b011e017c032806302ca0e3419a86230cc2198c30487390e521cec2b8892d126a142443e880b064e05aa125c159000d092663281f1285e0b74121d3fd033908fe632826c84575a6c157421f98ca0c4210ec36f308e0ab20f0c4ab27dd06fe0ee81bf0da9066e2ff934306a9065e0fb83432349064615787530299062e22480c882e356243da81378892039208bc01b1ea5033ea8a9478819b09d41698148812315e423c8519032222a200bc091026e03e404881c1019a0b44c46805301ae58fc03f9453019e067400b8227059e0a7c1a0861108c2138c2ba8380819f6234029807f019e096c57186e70401033ec46805301f2035c03f80cf00fe144cc46805305da0d12067c5130372259c1b18138812301fca298091051203e4067829d06b60a9cc218907116a51e40b98284819f514c144898715c60a9a048c09100fe06b4a2980f9019e045c12f86e702db4c3412b4117ac6e04741508256819f03e403f81ad0af202d4a2982a92d2e033c08e816d134e1424264811682db05cc103411dac6e07641ad83430566186c5e040cf81f201fc4c39767095e013416882d704a61d9c8f3825908b605b2048d63f00fe15e405a9453033a5a5c0b9827080ff01fc0488d15029102460ed969100fe0244980825a81230244a2482d12ecd024603f945304ae4c04a29969103e201fc12b81e1033a011427a825f05b611843348695039e0a24bc7975321c2129c483826d2e5a02440f2407f8d8219a403f9691019e562c08b82d727a9045e0b981a8819f514c0f8897302e609b203fc01b2b1605cc13540398c36326a00bd63f04a100360338518800f3194124807f00720034125800704e6137c231821f0cd2005c17b94792fd622dc115832f007e0a4203fc00704e60034125821f097e5fac1154039802e0bdc10e8575000e09cc632824900ce0034125821f0c4e12b472e82a914e20adc4ed4007843e00341258669002e0bdc00380cf047e047401c822b00b612cca8b93a9005e17fc30986c1022e18c408484b50aae092410e81710aea138c0c5807f05520cd431183f10cc227744ed8881120105c610e800d0496087c00b82f704861d9c3ca85e312e104760068c65049205c4017811c82e3066c0b8800700b6545c006824b043e1b04284823f019e129c00b82f70a9608742ba85490cd221cc0cb8278833705c4003805b2a2e5a2c2ab8531094e0034ad2942f047e033c08c93a9002e0bdc2a5821d0a9e178c121818b00fe0cd4c4286f30d39062e95782810fee01ae3ac806a82e33194124811d895e08aa006cc650492062c115800d0f6e0dec25c811d04e500366328249043e062c11591c91162243c305801705ee001c067823f04861d9c36589cf0d26199c168823d05920b3400682ff075a2cac1c98291108a0ca4566970d069207540b8872108aa0d3a0c5cc650492087c00b82f7000e033c11f805b0932046425f82430de24ea49d985ff0a12062c25682730926087457e81970019062e10f801705ee090c3b3899d0bc609ec10e41258dea34aa00bc007002e09cc632824918be08ac08ecbaf043d005e00b8d610491005e0038c5f0972005c1154007831608ac09282f70a5650bc0bb819b18ca092414f8329097e001c13982b3095a31cc64b833b023a263413c412583363194124829f031608aca178329008612fc00382732fda46c4125881306f64a04092418b800e09cc0cd8c6503160922092c7f9043d001e003822b0073319412484b9002f0dc410f4007800e12cc080852b2a32346c29b8125003a128419a854f27ee17d424e950f04422142008c01700225bba003c19b18ca092415182f70072033ca178329043e18341be849904861b2c16b87f9121621840038385092608721c2cafd023a2d3a1bec24b096a08742ba84e306fa242c43083838d82183416b875b04aa0e060098fb286fb092c30682d723490deeb02824286e31b341548e6b175e244c02f96db04e50dbe30591c90d9a21521b6c2dd293206a21b1c575134d0d86254812c801b00344b24359801a23321abc00d0fe90d56006876086a700343b8434d801a104a1a5c00d0c310d1e006843e868b00341b74343801a310a19fc00d1be10cf60068dec866f00346f7432d801a37ca195c00d1bb90ca60068f62864700346f24317801a401a189c00d1ddd0c460068ef0861b003481f430b801a37a20fac00d03e90c0e006903685f7003481642f7801a3dba17ac00d1bb50bce0068dd885c700347fa42e1801a3fc216fc00d1fd90b3e0068fee859700347f142b1801a3f9a157c00d20710ab60069022854f00347fc429d801a3fea148c00d1ec90a3e0069004851300347704285801a3ff2141c00d1fed09fe006900084f300347b44275801a4072139c00d1ed909c60068fea84df))) (q (ReplayFast.packedGroup 6 0x67204fc0050af200fc0d68c650032144c02286250c161dbc23e88a9115e465c41c91c10d6900fe102803f01035c94003403fad0611c40028205007e0204039935f097e124c24c86bf02d60b741034081ad06081419b8313013e00d405c881f246e4e8c2498302807f081401f803501020cdc0d184932e8a0c0a04fc005040a06c40db82392d120b82040c03f0102081406284930455020601f820500e6124c25f82dd26d2208c48791a50bfe4ea49b48823121e0b7401a9745032100feb418005040a049c1898311007e124c1448579096e0b7412e8127016209b423184df24065b9440d825f0f5a4ff412b8081033901669b48006800b016406f8205000a001c2bf81db0b6e59ec13280510fc219e404f85d8800b0814069800501f73194189400598ca034c06f805916a60e5c102825f285204040ce8005036a1f4cbfc84a72c0a087a069c0df00b22d4c1cb820501f65264181893901a503ee06f810126f6020c06f8059040a03ec129969b09d605d40d440df8296081402c8107000e0c3406f82dd17ea04ea0a5c20500b2041c00386d3061a082c16e801b2ece037c09d4107acf60c3436980170415037e102968304c6016413d830d020e037c0a5969b2c0a09ac105855115de05220a5c4b32d3609aa050c041006a006204fc57f259a541427d847a80b301642bf8287029605742bf828701421504132866704f64b349a98205032a01cca148c6508764934080854b013e16cc0d3876304220c4c17d830300ce12ac4c084948423085c0fe86c50421085e3618211044e0ed4100421180820b74955414b840a052a0aec57f04ca199c1439353040a085c0d180c50a4e05740a5c14b000d05761028225018a15fc96686cf07d610ec15640cd978a09d202cc211040a08d418686cb04f6041c06f80cd04161b54334801709d6001c25382dd2d36248c02c826b0aa204ea066c20501be033400393692d36207c13588ad2392124c09d40cd840a1b2c1ca963f15c605241a980cd05be0d5c13a815d10f108461028c6504c508160798205042230a2102c073040a5c6407994d71a9609dc2248bd30bbd09de07982052e322c2c1eb4247aaf24a7a108c0f32e21022601a92d11046207c437923706425074044420f9a46051a0c3c60d0c1e453a0a2cae30ea102a60d780a91fba03b40c39103028a3d6c0b9969d22be452ca1d9175041b611c1f140a9830e440c0a28f5b035e0b5407980a92d3a452c25785f2815302a484a81af036e02b43c8916a841317fc0774187835e03cc0a28f5b035e061cb1e8fdd041a13bc8a584af226645ca0c3c20f028a3d6c1048186841f58f40d7420d8daa08260a28f5b035e0c149db86772d6e4b9c95e96231fba5264161915e828b61640d740a9835e3adc104915f22e608347ad930901520bc48a58305028a45d2106d63f1fba45cc104969b22bd082669181ae830f45d48af81591fb9026e1898017062101d6b5b8ecc8087026c188401980865cac0f8400583e203cc00280191e81010e0028f4103e201d42748e5900863cf40028f410da63d0c1048f3b0bc6061c02e87670aea07c403a84e91b0a3604b1b8ed1057e52848e281791df508260028f4103e201d427483071b0a3604ada88e303e201d427480051cb23d020c3c9571e3905e622c80f32f7d01d669c81f0808707c407981f1000a5c447a040199cb207c2002cf3f02f2006c00281f100ea3b440768019041a3c342bc80b53086010c483401980ea3b440f880ed000a05e400d8f3d09c63cfc3349843120e4c7c2768f0d003206cc21b40759e7e05e400d8727000b07c407980048087480c6018f38800b13b479f8f2b03e2082479e80051e1a07e400cc4a70d8a19a40f880e5129203841788f3900be189c5c3400582f2006c2ba84a703e202d400281e904ee0382002c187016a05e400d857509c619a400c8ed105ba12dc9f8881b017e0014004946a8033138c0bc801b0cd207c410898451e3a3bec02181ad28da4fc400c80748413129c79f86c502f2006c0f8838f1e1a15e41048ed10422611478e8efb035a03fc10781e9031a213460188071e72189c123420f83e2038400e922c84130b7405881f1041e05e400d8d851b0215e41028c0316163ce422a9203045e206c0ea93fd1df505e60bc8ed103e203b49868f1d04124774140818703b60c6a140c1f102f23b4407696451e5508260f881791da2341c786417983e205e43c88f0c82f307c40bc85e11e7905e679f828303e236146c080f309da0a44140820901c2038c0f493d31df6075c0bc8834852307c4b9586950da90a1607981bf2e550a0e16e8f3e8503129c05881f11b0a360402f807b04ee3ce42b993eb04ca22dc33c867b25024934ac3941e84133cfc33486c703e236146c0836906f201dc07080e304120bc47868d1b1e72118c85a427783e2017c03d83ec841b08348658277058a0392108c0ed2c6d04de3d78211026d09e6411890f239509ce5f08e5884df12a4a66913304de4fbc189816f05c2019ca4c963303d60e5a137c4a9226601041379745062509be25494cd226609bcae58cfb072e05bc0d1830d065a06f438680ad05c109be2549133103e48dc9d1831284b316f425494cd2266019c9d194992c66204c16c8509103a572c0d39505061a573412c93ef2ed60d1a12cc0ad069a0b2cb86828280e7) (q (ReplayFast.packedGroup 6 0x12fc0ce892901d717fc9d4835480eb00b403480192d460c42034c02d0a12008c0348f5d1db60b7427f831101e636840118edb022e06dc07584b680d300b408b802300ea3b641898d9b00d2052c034802300ea3b6428480ff072e0b54792880d159903fe034802d022e001403a8f570aea0c4c0118ed90082366c6cb85090d325f4405f8115103620848cb91c1045205ec2d28f150bc63d7c6a584a903d2183c7a495f91e4a01ec26195ad01fa015cb9f95bc80d300b408b80750626008c76c84710a12049478181b700d21a6408a84a91e92130cade95ac80d301d401681171e0603fc33380231db20e5c16a8f251d8201a478a40ff80463b640db80051eae02c4230950d04d101d60888169004601d436b81110cd21424176802d022e001476b8ecd1d9215d427189a71d9e008c0038073005a045c28480f301fe5cc476540ff800a008c76b85751ad2001c23080b52ab203fca3684d3106604840f4876702ca352c76e4075822219a4284802d022e001401180751dae15d427189a71d9e001c0ea802d022e00140118ed70aea35a4230850901e608a476580b509a61d9c3228edc80eb0444362850905da00b408b800500820b7403a92912fa23c8cbac80a482231424176802d022e0014011812902223b5c0f28d930297008425b4129805a045c011812702523b3476481ad037211a2094c117024e06dc25b84d72e623bda093c023000e06dc0ce411189c600b408b857508c2008c088800701620b740e2411181e6138c3348111004635a4016811708c214241148ecb113255644728b651dba047622d97be822300b408b84610a1202c4020950d115254c423b40758aea138c33480b108c201041ef96ef09a6209445480bf0d1211f2016c509005a01d408e8499003204443bf411d893200643698111022a4d54279411581e60c4a088c2d105ba0c4c97382d51e4901d6016850900e601d4189825d02860b7408882630a5614bc296851f003206749a5860b139a02b4be8411186260b7400281e516ca23bc4128cfb049101d603980052c3e0c1403a852d050e16b49dc8b89129a18ac07995b504e501d6002802300ea044401380f32541044618286770252099203ad6b701e63962016c509000a008c0038d691aca044400c802d1daa12fc24c85210a623b749a5807504ca17fc9d4919f060a04a2088c0231db21b34011802d1daa3b64284860b00ea3b740888ecf00461b4c76a8d651ad2001c07994a107b613cc0bc81e903f2129cbf48ec88223008c03a8edd1db2001cb8b890b115a11d425380f3025d01d601180051dae3b6457e89c90046001476b8ed9000e268c03a402d8046001c6b28d690a5a147c9a589cd04ca160c9dc8305266e03cc69c95b5022a23742b197008003137c4738001000600b2083d1d5098103d6a17801881d708a478240db8a560062057c3d1015d034e6918ed281371b1c307862709521984481890110be22d4bea91ae80fb588400c402381f24c3403e91dd0046095c77b96911a36006478f8f2501ea2424793407d804605b40b991ef00465a8c98f8019261a3c8477b8f1f06c23c22011c0232d2201f41898023121201f47ae801906260914c158d1b0566186c7a481110c4e0a843078cb480fb13b401184a70136034c00c91bf2d9e22c443280db2c8a21e403e40dba3ba242478240d3ad22008a04dc4a70046026c8fb80188137008c8ee819d07f2591412f403988e212a401c407dad9e396479a4023804601f404d984704bd026eb1f931f01363c0c78a810b06b6076400c8b2f25e1026e002931f2b3658fc12282d7308e3be478580a5016a06b404d87510d9e25545a7409b800a029416b82452cf61b4c35f8f3512aa446c271899e80fb008cc238f2e80470f1c01182631cb2045a011c02300fa58fc78185ef2d463cfa03ec00500464c7cacd82d3078e58fc3b7807d1e023bd472c80b51e0a19a4271958101b6118c00c80eb1df901f64b3803fad460062011d63f000a026c0f2819d25160cc40a14005840a008c03e80072d1200fc0028c652416035c17d80d305c1035e16e80df01ae22cc41293690485037e1b6810081af182c8e493cb0339034e07d809f83c20c0a03ec0f901ad008e1028023047201f4632828880fb081401f829d000a0dbc8e480d3054d008e0838205013e58fc00380df26d2208c4038083007e0474179832b02f6094c36682a92d3606a42a58023307e200c2b786230a6a0a5c39c928f0cbe489c03e8342823b081404f963f000e4dec06f4107840a027cb1f800701be0b7400281b1007e040402080bf103e22b40bd860b0fa63aa4be884a7078208fa080cc6503e1037e102803f05f6037c25780fa81bf081401f82fb000a027cb1f80070362037c28480fb02f60964be0830281bf0becb1f892b000d027e01f8005040a027c17d82e10a2601140d680ff01be001cbd080f9094e52345af9573115e042c0f4883903b24f3c09040df840a027c002803f05f60b8422080fa813f027c06f8005035a020c2bc803f040a0aa408080072cf603e400b811d020e189410e86d33105041e10086e7261a096a080c6cd000a020c2bc803f040a5a6c9b482dd23a20554492881f05e20eb40f488ad239206a4129854b10064a5491040df813e00fc0028205044e0dbc8e482b101a722cc571882500b1027e102809f18ca) (ReplayFast.packedGroup 6 0x1c00f80190286031c1c482892e6e1d8c14385730cee0c4c36782dd0156055441183ad121e4ba4349861104ad031e00f801908c20004012825f0626050c3678023000e0b74058800503ca00b4188866909c60774ac1401f80020c4c06383110cd2009412f81430d9e008c00382dd005a50bc25f819d276612141f4801f0bfe098c0738430818f00b40028069897e4ecc02d80c6804b00041898143004a19a418887690d9e008c00382dd000a079403480190142593430582630d260e2448888fd104a2622034c00102860c4c3b486cf0046001c16e802d285e06742f38823121e1a4c2ff85ed0335009600083130d9e008c00383eb033a50bc0008023000e0c4c3b482dd0d9e1a3c4888825004900fe24296a10621009667d8018802b0004011800706260b7413c93fc802707e43eb400381e64a1c07180e108b25bf2000c023007e000476480691daa35946b48015005a5c3408380031db5000600081a7004601a401f8ed5002a06b40128eca8007008c76c8ecd05ae001476b84e30d8a15d42ad860d04aa46947d9890b0026000caaa4001800a008c01f8ed701a23b6c2718ed900d23b542ba802d0002006425f8485276617fc019805b1d9a0b5c8d2890b10c2156c1c14001804600fc0688edb00d23b54069801505ce08f4011803f1db601a476a8ed90002182c769807b066a256c3598ec9075a0eec4228eca81a700140118ed709c63b642ba8ecd2a96004c2ad834081a3008c034803f1daa001400a96b701a6008c76c8ecd0032184416b80051dae0acc30d89ef13a100fe00a8069004600fc6c58d8f01d6045a01fc015007e12dc97f80da807f00fc07e82dd01a2006423080a1016200540028023017e206c07f8f231af235dcb7780eb1e4d03fe01f80d101420b7405f881f115a208c487801900d2184498b918110c646fca1e80ff094e3c1cb02975a81ff005400280ff1b22364c0838f5881ff005407f98152c3e041e0798179294103fe01f80d101420b7405f882123825d1c00a8f6101e6047207ec015005a5c3400a96b701b6034400c803f02d20054b5b80db00d2034400c803f2eb6056a068c03f00d203f408b80ff05e2036c06886cd005a12fc9d9805b25763c9a068c6c50cd20bc4058802d020e046c068805b2d3103460028f1f1e46118c26e862701a1036e03480db022d041e08380ee81ff00b407980e3003a5a6207ec023000a01a400a96b701a70c14069403f802a008c6cb8d9b007e3d74075c0f300e9034e25f80c280eb5adc9508307004e01dc9c194b9171e0dfc0c29700807f01a47a88015007e366c0798229096e075434a80051eae00b4b86817b2f7e3c94aee813f0f660b547af840917b900fe0348f51002a3c0cb5180191a72129c871812d05aa3c54b988f24802b005401f40098ede19a4948868f0012241a00ac06900ea006c002802308c2005476c8d691dae3b3c2ba84e330865b9448680b523823b2c07995e304523b2200ac06900ea006c34a80b1072e010400a80d3017e036e25b81bb022203fa069c461000a208c40d890f2dde610c0524015872e01a403a801b005a008c08581bb002a3c0c28990e324ca129c25486571e9201ec19a92c501a6079c5de401580d201d400d80051eae042c0dd8397008202fc3178f5f01e602c4230881b2a1a199c8cb85751b36365c0168023045205ec78a8d4b03d207fc0c7818d075a03f400a92bf2a2220d40bf8f2480eb008c03a807d1eb901d601f806900ea008c03e40d3805a0a34634407d860a4bf407992cb060e03940fc893280eb11c401181171e6a3b6c16d876f0376028405f8823121e182c3e14069ad46006403480751a721e44253807d072e034c79a8f5d11fa1f4a069d6a3003201a403a879100fa0284079800501a63d5c0858f1511fa15f405f881b232e22d46918f491cc2017c005952f01c1034e3c8807d1a72129cbc9407d88c200140118ed91dae3b6c76589c909c602d42be81c480eb01a40168005004619dc18282870712396434b92fd0b0213a43699187294e066435e837506e60d9418486330aa61b8c92b856880d300b403481dd0b7616d43c38b89050a4e0c20294b880d301a4b51801908c200b400280231ad2366cb0f8da11b2635c405886690d8a138c16e9583087207446ba4069805a323c0799204805b01d42848115003201a416e9621005a0454254801880d301d408a8019014200b42848069095211da034c0690a5e3c0c28f852d0626366c6cb8075115222cc8cb882500fa0e5c16a93511e4a09944e692e90ae63c5405696ea80fb01d40348791015500b603480db00ea00b40698f48805b03ac25380750a1212cc00c918b11662094034802d00fa2f441cb8285062503ae0348075005a001469c84eb0626079418886bf0cd20b740758019014211845e892b510361d8cb968c79051103ae03a80691a720c4c16e802d062219a427586bf0a7206741098823121e03ac346407d80ea142425384b300f90456295806881a71424305887480eb008c00380d3004601a4297852b00321b5c0168edb11ce3b62004c00300125bba034c02300ea001c034803e822303cc2e68229077635f207fc117096e069c09384d7004b4b140fc80250ba501d6016811700ea01a400c96a30a66049a03ac069003201d4b51831280eb01d403480190cd21b1416e96a30a66)))) (q (q (ReplayFast.packedGroup 6 0xae012800700560b849e4835d000205bc14f802d034605cc04d8302805b0d749e481db065a0cdc1a1861b05662f040cf828b047100ae012801706ce03e49e481db06ba00cc000801f251613c427683430c360acc15486bf094e32b45e0918308f2199c45889cd121e5afc3b185bb0ac232e43e682e3062e06acc238750804b0b440129449000d0096230800505ba0e5c16a81d3065a0b840b7870d047202b42be80250346572c40d91972e5a4fb433389aa804b0cb438680ad0472010433b92e9075a2fec9f6401b8036082a011c00503c5003e00f80250046001c5778025003e1b14011800705ba19a400093691046243c346800f005a1804015402d800a0c2a015c01f0046001c000802505ba1b149ca8023000e00940009369003e0b74362882310de19a4487868d123600ac214842d063e18fc350402b805e007c012800f0046001c36286690086228c47d802d256600ac01f4043801e007c01286690d8a008c0038001256600fc9b4881b016215dc90182dd1046243c34685ff103e48dc4378035256a1d9c412845306be0e34152838b010e023c178800b094e010c47c88f511be214c2a281f509f249a4284850b0a1a011c2428196808f5a9c56682ca805f007c011800f000e000401282dd0cd21b140178035256a1d943b6880f11ea010e0118007004a007c36286692566003c01f802b005900fe00280a48057009400f86c50046001c16e866900024da4411890f0d1a17fc41091c1006a4ad43b3800f05ce2cac5668b37000a17a407482cf023200ac0f1971b04fd00be0028322801f007c01286690046001c00080350162138c9b482dd0d8a4acc95a88231036207c412876d0eca1d9c487891b2a1a48dc1ef868d2eba119c00784650bfe2bbc01780d9029e0352017c035101e2274154947d272a021c17c838d08a500b60028138804b008c0038001004a05bc160881f115a00b459682fa805b000400f8023000e00940b7803f005a0b5419683370b2612cc15995a5005e51f41788005285e0b840db854900860074251804701de17fc90093f70bea2eb40b28156808f14c42ab848326a24df460784030e01010e2599517091214c4a95942b26fa0eeca91402d803e008c0038001005a00fe0ac8302805b008c003810b03760094177801f02de000414f82d5065a0cdc01682fb09660accad2947d17662bcc178822105925ccc26c867928d2044a016c023000e0004012816f22320b02012c23d004a008c0038001066e00d400f9745060600b409e82fb095e4fbc1709837047617fcc0e8238805b00d4ba28303066e02c41cb80bb28fa2094178800518fe074c33384e307be04f417d4025865a0cdc0118007003e0004168823d004a0bec02d947d29320bc418184b32a2e00bc244872109f6184c37d875d26f900960118007000200d416880bb103e48dc411886f067e0cf400f947d05521b1c2578b3105f20c949f792c3071a018c59989208047008c01280552c81009600f801705f600040118017260205cc0b7943b0605008e00f801700020764085963f03820b8411c972505f62d7c25581730605007e00f8015000e000401181a7041600940ec82ac804b068c3b786cd05b60dbc0fb942f097e3ae45c982250a1215d401b841b0436204c468936d055d008e00f820b002a001c01282ad01f2008a012c01515c6001a011c1a3282e47b48fa8193044a259c0fb401f803e08940008015000e008c0c984f500a65a4498082e9039e0602011c02315c60ab2011c1a32d2207dc30882d7053e0cec2578046803f005400cd63f000d005600a80010daa5a2c157969b034500560d18001002a4da441091c1103e22b44118807121e0b74002821b003208949bd81f7097e55241058575036e1b34154969b23a24e5405182af089a1d8c3b7802f055a2d540e180230aae1fdc5e38bd9088a0acc130841e802b4da440f88ad002a4da440f88ad051e006411280ad045612fc16e8005043615f40aa83ad27a607bc9b488212382208c4038865121e040c062968b0d7e00bcad282a923a24e542a482f1003e082c051876f2a060214011c0ef2a2e17fc00e96db0cbd007e2958c5f192a064c43c82ac803350bc00ad1c903ed0006011802d00020c4c003801f002a00640ce8c8f039650bc12f88fd01422624411890f2e9e1d8c0de941f0621006600f8015000200b4abe804300460004003831305ba02ac411890f103600140f282890afa02c40168669234a480c21c85ff04da11840778018802b000418986cd0002098c00a800503ca007c011800706260b74058802d004a12dc03280190142118401f80bf04be206cb7781d506221b4c1ec8bd702f65b7a032d42f002900960008263002a009412f80f5007f008c00080070376007c18980411312208c245890f08e6019200ac0230002001c18982dd000a07940ce812727fa20848e0803f0032144c932945f0cfa005201fc0230002001c18982dd27fa208c487801f005a12fc24c803e804b08ec0e480f50002095c189802d08e2184401287630c36024a012c001062618440118717000d007e0008023000e0c4c16e800503ca050c367802504be007c00c80c704c615d43b385e32ca64714144819d0476301412b40c78002009412f825d005a031c33b82872e6e1e1c5c48d6f01a2533c0ce40d18002009412f802d0046) (q (ReplayFast.packedGroup 6 0x3cc003407f81ca001a03dc0e1000d01d6071800680e307e4003406983fe001a032c203000d018e076800680b701ec0034059ad46001a02bc2a92b1a51e202ac0072e762eac31a405385521032027c8bd28f1011e3ae83c4808b001c03c897880870afc003403f800e112c0c580e4807b4e0c003402d800e0b749e981e925be0384072800100be0bc4044402b8c4e1882012c10b067206e40d590cc804742c4b968fcc803f0e941d3856c803712b4a6a40199636182cbe14017802e061c88340178c1618348774015800e003c0768908801f001cb0f981501e601d403e400d8556001e00f8043003e01cc00a800f004a001c020800d002e0cb400c801b05a20b540b78acd0cee041403892e92d7617fc11c8001075a0a6c0d884af0121006e0078025000e003400b8019002a50bc07d84af0d3e58840f583428033007c1cb810b2c9a00140e94017801a003c01280070d96182c00f87670e2d00360078025000e003400a942f028e005c01f400f802a006400f8015285e003400d81fd05f6008c63280df005615d42f180a110421b648e082012c1e07cc14e400d802a50bc00782fb003e010cb03800f0da60004022800f055212bc3698015285e001cb458303001a071c1a1400f801e001c012d63f0029003e632801f001e5814253913304a5007e00a802518ca58fcbbe8001000e1d8c01e81bd003e0b749b49193005900f601e8025002a58fc003977d299e3194a1792250fd60bec022d68b04de0c0a01ec025002a075c97c858102f60014297856d0ae212e425e85532e1e057c02b9020805b19a4aff402b802a3194b1f8059000100960198015285e04ec2578025005a0c349e381c7029100960038015285e009409d4015800a005200dc02b05f5005e0a3860b03f9005600a804505f6005400b8045044e011c02781e30036014c003803d017220848e0974703fa5814262825280a703e4023404f836e03e40034047802a01140f1804f002e15d4113801b008e001c17d928b03fa178c3b380530b4e18ec1ac81cd0401014e00a801b002e01140278047000e4a2c0fe82fb11da243c98687f904b5011e63280d705f501160198017008a001c0278015008e020c06b809e808b013c00b801b002a011416781ed09525234458890f01f2074c305928b066606ba022c04504e212a4170805301ee2ebc000405385c24a2c171876705c21b2c170930d04a20b5cbb940458a2601141818053094e523445791c101f24a2c5b281a480a70c0c2899605034a099c5b24045a8a6144c02280010956506445791c1000203e49458053028e178c2fd81a726020acc30d8343055232b2029c5130ef62d940a2404f82e6319400380012d16006c3698017002a011c0db95d1103e208445691c10ce6078c02e974703f9011e113937b05c100ae3b381fc802f00ac00a801702760c340b9802f000d00fe16e803e8057005400b813b05be09ac632800117960c3200dc015002e010c09d801b005a001c012c4af22660c3200ac017002a077c0218015004a126425f801703be3194b9284eb0002001c35f816b03a5009624c81af059e005c0ef81732d16001c35f81b703a61d9c12680bd0a12082200ac025002a00ac0198047097e5c9424c84eb000e1afc0b58302808f009400a802b006605cc003968b0d7e12ccb028575002e011c171820f036e574416e88231042474448791c105e2028cc418bc50185011e0b980072d161afc2598575002e178c02382e105ba47444fb82f10185011e0b98007006a06dcafb88150a121d9ca8b805b023d00ae0078083021208fa00ac025002e0b7c135817318ca001c0158015061a12cc16e82131046243c8d285ff27520d4a015cc65000205cc003968b0d7e12cc24c8235061a0b748e8939505e2114406680c2804b005c0128c652e4a0004003969b06190096012802b0aea12fc24c8509091e020463284eb00021afc0b5814726c60b82012c025000e005c016804398ca003a016c20b00fe0c32012c01718ca0004007801f004a02c425f848f27520c34a7c8627095a5a5c09885bf1a5d00ae00b804f00d20004007820b097e4ecc02d8025afda052200bc005002e00940398c5f093214ac25f84ed090a4ecc12792010dca0074110818510a2484c0a09244804b005c012802b003e0424157402b804a005c25f852b2766007424285ff2d22001caa48c5f00e600ac0a68251113602b41a589b702dd00ae00b848700020aa462f82b32d22001c57782d50606005c25f852b2766007424281772d22317c039889b02160bbcc0b82e0804b005c01284872d22092c000402598ca007a00bc02505f60094113800503c6005c003803d01b20bd416e802b03ee19a4362802d00024da49ca92b510461d8c4878c79234a0a7430486012e9610e43a588a7076500b60418100805700940028227002e001c0f18c650d9a0b7419582f300024da4a4c82a9272a208c0d4844d10de062425c829d015a581431693d303fa07a40d0820103ba10ec11686e30c5206148f892571815005e19582f32792076c1ae82fb0002096c00b829f03ee0d0c30d82b31782067c14e81ab15c60802012c02b005a0094305803f8d3e00ce6328000805f31949bd8000805b009407d804125a212bc15494991046207cb108303100e48dc2848b310116059402f84b92d1615c425186bf0c05) (ReplayFast.packedGroup 6 0x7403a82bb23ba076c5718d15004a016430d8005009a011401080a70f6e182c154807718ee321c5e08cbd07a61e62011c01b005e0086011801b003e02ac25380c70d7e0204002807301160134022802b0e6e02c41b48d1b01ca154c1cb85011232204c4358020808b01ac94580c880570204026808b0046006c00f80ab094e031c039802b008a020c68d807701f2015436a839728a2532c05885ff0e62014a041c0230036007c05584a7018e1afc04081a703ba572c1cb80419046207c437923700430aa4010402b8046006c00f80ab094e031c35f8081000a00ac0d381dd2b960e5c1778823103e2c5c5928b1910de48dc2e08021053e43fa015c01f01de008c00f802b018e003c07c402b8046006c05584a7018e1afc0408397004a0bbcb108b1715922c64586853b272900961a8839b06ed008e00f94490102022c06b8d15018e0b44047806503b601cc36a802328a202c2011c0f11c92026c75f401f806612bc0158081000a008c6128083074a0e9c03b8d15034e010449595cb0a12207c2b8801f246e12e425e93a302fe45549f79082804700cc15484af0056020457d84b9004a014402094cd173e572c2ff881f246e4e8c59892c322aa03c4879816500be008c03d90c703d21902028c03b00b2345402880d70c1e4b24ba290f2804b00cc0158085003658fc0568ae3004902160408033095e0aa457d84b915fe00ac05b808522aa0564007916c810b02dc257859d037658ccb10810b00ce5cd405d96bb0a0501de0408083074a4e6a037d5bf0daa049411b4049815a58fc040806f010a012403d80cb00d20ae415e810c80a3186c023cc2507c1011668a80db00f900ae01580331a2a4dec020c01b006500ae01580410c160204002846100b200cc01d801b01ae05ccb3d806b01562b8c35f861b0552309425389e9197a32b423c88b11152243c45a9717014a17142e096ef2b9e4472020c04101a201bc02f8e6a8083182c01582dd0082011438297d1094e020402c84f30d7e02f42cd92e2808b00ac16e81b1036e00cc82886110d3d0106020860b00560b740408033299621d425385a109e61afcb28404180560b7402080bf103e22b4019860b01ba532c253850905ba02dc04084f30d7e02f43b1859b012a2c640ea82ee805700cc017801b15c6345404080d72c7e00ec0028059015659ec36680190c360aa461284a70daa32b423c87b7015e22c42f58c77100e23e44988b7b0cc9008e04080d100e209f403f80f50461008618f92c305e2017c03a401b800a011c178803b008a1a5402880e7010201cc25782a90d8e008c7e58fd91b8636fc00d806709ba0084015947909a219bc3388795116e22ec45f8fe1115623c440c8477011a59bc0b2892d125e24d406680990dba23ec0f485eb0b9d008e257803b2d9e239cbb380231f4202ec41340478076011434a8051008d008e34a803b08c219a447391c91f923e4401188a880a3038c6e24047810201d403b802700fe013404580450d2a01cc058804708aa03540288087014f1b5406340878e8203ca028c51b08320b1a026c08700ca01fa023c0810116011434a80e7007601ccabc837f009a01d403f801d004e031c36a874128a205842538047257e0b1c33382d1014e059a026c2f1018e0204045807306fe011434a86d500a21d0402680f380d61fda026c081008a1a5436a945101ce01cc02680fd0b621d22026c7630d7e154c28082650cce013400dc01b1f95029e35f91e4808b003c0408dcb018e3f7c36a860b00d60112050c62301d1022e03c808b00e90146069845d0161011623886cd01ee472425782a90c4622c402288070cca1ce402887fb08b6034c22e80a70161014625782a9239222cc40c803b01420142071c0e311ce372a028c6cd01ee188c0228051095e0aa48e488b1100e199439c80cd00d2040c39740458116011412080f282074724458890f0d9a1d8caa1851b009a1a2c349866705a20b5c166823d1f5102860288165011a017c03380750186038c04595788107011404140938102028404980e4814f36bc6d68dc1130e3722042c06f010a01d2041c0830569000605380008203131400040ff82fa0002024c0490001012e0258000810b0214000406f80de000207ec36b048d03ee26e8182800701cc001402b89be00aa07cc081037d02bebf180ae81370a8404d400985ca0022036c06d0e2503de154891281eb01dc14940f380f20a62053c06f014d03c60b18e988197018c06540ef818e020407740ed80b2058c73940eb80b23a3a035c06b01d901b603680ea81df48143df977c805700ac73040579916595403f403180b600c402d939c809f1b1c02b40218552013a003c021000d004e009800681db05c400340eb826e001a074c4c3000d039e69180068007000c003406180c2001a03ec07d000d0396471800681c725a400340e1a942001a06fc427000d036eb5b800681b30f8c00340298052001a06bc20d000d03565f0800681a7235400340d1a58a001a066cd4b000d031eb958006818b1e4400340c39a82001a05dd731000d02e69508006816351dc00340ada63e001a055cd39000d028ead68006814356d4003409f9292001a049c307000d024694d8006811f4bcc003407980f2001a03bc077000d022e17e800681130c1400340878602001a042c0f1000d01be03780068103))) (q (ReplayFast.packedGroup 6 0x1b34033801510d621a494088b5272e132c3338497011252fa003c00b01d2188c0b9800700060082003c163000d009600582a90d9a0092010c00b2a8e003200fc003001500560058003002a002c010803b0052007c15486cd0c1612bc0508904802b018c68a802f002a011a010c029004205cc0058003005500a60058003095a00b401580631a2a035c00a804f005100b60338e6b0015000e001802c80630164678401980b25fea00ac059002a006200bc0590b55000602c8001002d00be02c861a8057005402c8fbc8053005402c9142804f01647c7402580060c92011c0011f9d008600a80592269007e00a8fc6803701647cf401380b23eea008c0591f85003e02c8fac801b01640008fc48017007400080591d0e453c00580072271002e02c800b016e0564a4c914d00860112005c00b00c6346c028802e8017016400d8fc08013000c612938c800b19a49f34003802a0004226805900e6020400f8003001645147498005001a41fc0db800f062a0c3c56381531595001600a800100b2007c0058003002241fc0ea80150002016400f8751228a001405480b7229e01f48a886c50011004600a80010006007c02c800b001e0b748a7400f802a000400f8059228a4ff440d881f0066465c91b800f274644f2007c0150002007c02c9145000a02a42ba808100b6027c06881e9287e4302005c033089a003c005800d81024a1a005c015089a0164040801f0006003c49f81e9126e069c0ea93e1072e207c91b800d217a01748a0926909d6002c25393a6801b005400280590102007c226800f126e000c49f81e9034e07549f08823121e206c8cb8013002242e4886857d031e0f3ca0f800d2285004600a80590102007c226800f126e000c0d381d527c2208c48780b7002242a4c21807d217d004600a800500b2020400f844d001e24dc001893f03d2069c0ea839727c2208c487881b232e004c9348011001a03ac00381fa801b000c00781d5089a020449b80b70019004e00a913f228e42ec052940330860eb40309148801f0054001801f01020164226802100e2004c11887a9001d008600a8003016e007c0408059089a048c9f0881b232e003c11881e92896005400f800305ba016405b844d0102048c007823103d24f84411886f000a0aa43669499063e0bc40518638801f000c9f0881f246e00d40408165004a085403d805f26dd000e00a801f010201cc02c844d000605cc02480d7001e08c4986802f006e013406f400f802a0004040963f015a035c024801f00b207a401090c1002a0004007914480430054032808101ae0124b1f801f00e60164002802f1a2a00dc0458ae3184a0244abc80af2dc1003e000907f227a454406795e08007000400a801f00b23f146d88003000f0054040809f00d2016c06180a300e6016400284b901d200a4935812f052a30842a495790e825144037849d026a04ac0184003802a007c02c802f000a3efc6d88fbd010211347dd80031efe001c7c780b50066019cbdf806b1f5a03ec0078fc280070054087801f00b200cc0078020800302043db800105a2009c05340018f6e00f40158041000210440424001805600f43db80d31846008c0bd800100960754059803f0e62000a01fc077007d012e01587b701a6008c000845f26320e8c01fc2a90c861a6a015c0230f6e5efc01f400182020002011c7b7004600ac01fc0850082012a015c0150046007c002803d00b21edc1758013024600fc041841900562b743e48ad4805701cc119822f00ca2ca4398957900f201d4178856709e61afc0c28033180e00ac036403f804600143db803f0095008e00a801f006600f402c802300ae0fdc17580530246009202bc7b701a6117c98c80850746010404e80330552190a011c01501a6113400f8033000a00f402c87b7081e086422f9319010a027c03f83a305e2015c89f913509ba0aa4368831d10d222d43cf803f0046025c34d4057800a08643db80d3007a103c22f83a300fe021498c8033010e178c052876b05521b449c88cc30d62015a043c015000a086411187b701a600f4207845f0746027c1b48085263200cc02c80870ada14fc27e809c810f1edc2a986f109fa0aa434d4085802a1e32041d4ed0ca201fa025c04b169a2d2c3dd8b488097012c5bc87d516d5012e3de87c916d1000607f804b000101b600a801f000a01cc02c8db11f7e03843ca8fc280d700543298fbd1f1e06cc7d64041807e01b43d584f106321ac42ea807e807b1edc002803d007e2c9201ec7930081009e01e80270171014e038855900a5018603080b880a701c403d402b806a473200ac01500561edc053404196322c943e087c90f762c8458886f9164500ae02c801d018a00aa01bc0ed01d6562c71e402b81de00ac040805300664a2c68d84f109da1afc02e84a7008200867bf80370041014e039803300c6591468a80d71a360aa430d8c2500aa3acc0ed80c1158e380c71081ab1ca900ae748914f1d2603bc06380ab01021afc36a84a70126036401540458f2e3f0416a90ea80834da416e8040801b1b4c006402f80b205447e0402d85ba04ca015c005015243047e2802d20fd009603b80811865008e65985c31871008602c8fbb2e8a3f0a00ec0330102007406b800e803b008401d801f0156129c06386bf0046512416896b5003e008ca24808106ce) (q (ReplayFast.packedGroup 3 0x2ebc0114001800e002c3668003055200140178c2500022c0465b806309d2003401c8022800b001468a8c25000e0aa4017806301ae0154b3d80090fe21032002c01f003a001c00580150026118c36684ad001e005c36980310022555c002866909be013c45b82f1065e008400c4017801e001c00f801d002612b400586cd08c6005400b801b00620044aab80050cd2137c45b82f1065e0086b5380268037005c06d800e802f007c00e801b0015003e00f801d001e008436980168037006c0178c250e8d0086003801f003a004c2568015001600c4008874f2aad005e00e8017003e003c0128007003e007400984ad0016) (ReplayFast.packedGroup 0 0xcc00280070016000c0008d15001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41790 : (runProg 6 (evenMask 217) (s41790,get4 s41790 0) p41790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h80 h85 h88 h102 h103 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7063,(R u1 Z3 1)⟩,⟨(R u80 Z757 80),Z4336,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1533,(R Z5141 u112 112),Z1533,Z1533⟩,⟨(R u52 Z2542 52),Z6195,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨Z139,Z3575,Z7259,Z139⟩,⟨(R u27 Z945 27),Z4604,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1754,Z5354,Z1754,Z1754⟩,⟨Z2762,(R Z6557 u118 118),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z417 1),Z3793,Z7559,(R u1 Z417 1)⟩,⟨(R u85 Z1188 85),(R Z4793 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2102 121),Z5639,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z6759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4076,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1394,Z4918,Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z5990,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3196,Z6908,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3376,(R Z7125 u118 118),(R u65 Z22 65)⟩,⟨(R u80 Z814 80),Z4408,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1550,Z5179,Z1550,Z1550⟩,⟨(R (R Z2593 u116 116) u118 118),Z6256,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z186,Z3616,Z7314,Z186⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4668 u112 112),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R Z1813 u103 103),Z5380,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2828,Z6600,Z2828,Z2828⟩⟩,⟨⟨Z481,Z3833,Z7718,Z481⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z4810 u8 8),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2145 108),(R Z5732 u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z6800,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4152,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5038 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z6024,Z2348,Z2348⟩,⟨Z3240,Z6950,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,Z7161,(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4472,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1590 91),Z5235,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2652 52),Z6378,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z285,Z3652,Z7361,Z285⟩,⟨(R u85 Z1075 85),Z4732,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u104 Z1857 104),Z5410,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2860 52),(R Z6705 u118 118),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z509,Z3875,(R Z7756 u118 118),Z509⟩,⟨Z1331,(R Z4845 u8 8),Z1331,Z1331⟩,⟨Z2170,Z5785,Z2170,Z2170⟩,⟨(R u108 Z3097 108),Z6846,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 Z699 80),Z4216,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u85 Z1487 85),Z5082,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,(R Z6090 u118 118),Z2388,Z2388⟩,⟨Z3270,(R Z6998 u118 118),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7205,(R u1 Z89 1)⟩,⟨Z920,Z4540,Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5321,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2670 52),Z6525,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3722,(R Z7519 u118 118),(R (R Z348 u69 69) u103 103)⟩,⟨Z1113,(R Z4769 u8 8),Z1113,Z1113⟩,⟨(R u37 Z1971 37),(R Z5525 u112 112),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),Z6732,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4004 u8 8),(R Z7794 u118 118),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),(R Z4881 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),Z5946,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3155,Z6883,Z3155,Z3155⟩⟩,⟨⟨Z715,Z4280,Z715,Z715⟩,⟨Z1513,Z5105,Z1513,Z1513⟩,⟨(R Z2434 u103 103),Z6146,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3292,(R Z7035 u118 118),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3327,Z7084,(R u1 Z7 1)⟩,⟨Z761,Z4352,Z761,Z761⟩,⟨Z1537,Z5151,Z1537,Z1537⟩,⟨(R u52 Z2552 52),(R Z6224 u118 118),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R Z163 u8 8),Z3589,Z7278,(R Z163 u8 8)⟩,⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1761 u102 102),Z5361,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2771,Z6561,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),Z3811,Z7566,(R u65 Z443 65)⟩,⟨Z1194,(R Z4797 u8 8),Z1194,Z1194⟩,⟨Z2117,Z5674,Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z6765,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z4945 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z6005,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3205 u118 118),Z6915,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3384,Z7131,(R u65 Z27 65)⟩,⟨(R u80 Z824 80),Z4424,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1558 27),Z5184,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z6270,Z2632,Z2632⟩⟩,⟨⟨Z190,Z3632,Z7343,Z190⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4684,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u52 Z1821 52),Z5389,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2833,Z6665,Z2833,Z2833⟩⟩,⟨⟨Z488,Z3841,(R Z7724 u118 118),Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4820 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2152,(R Z5737 u112 112),Z2152,Z2152⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6805,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R u91 Z1430 91),Z5062,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),Z6032,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3251,Z6957,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3445,Z7166,(R u65 Z62 65)⟩,⟨Z894,Z4492,Z894,Z894⟩,⟨(R u91 Z1597 91),(R Z5251 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2656 52),(R Z6392 u118 118),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3665,Z7369,(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4753 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5417,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u24 Z2868 24),Z6714,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u27 Z518 27),Z3881,Z7761,(R u27 Z518 27)⟩,⟨Z1350,(R (R Z4852 u8 8) u112 112),Z1350,Z1350⟩,⟨(R u108 Z2198 108),Z5806,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3110 57),(R Z6853 u118 118),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z703,Z4232,Z703,Z703⟩,⟨Z1501,Z5086,Z1501,Z1501⟩,⟨Z2394,Z6094,Z2394,Z2394⟩,⟨Z3274,Z7004,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,Z7238,(R u1 Z99 1)⟩,⟨Z926,Z4556,Z926,Z926⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5326,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),Z6530,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z380,Z3745,Z7526,Z380⟩,⟨(R u85 Z1127 85),(R (R Z4777 u8 8) u112 112),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 Z2056 104),Z5588,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u121 Z2935 121),Z6739,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z579,(R (R Z4024 u8 8) u112 112),Z7835,Z579⟩,⟨(R u91 Z1381 91),(R (R Z4887 u8 8) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5956,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3173,Z6890,Z3173,Z3173⟩⟩,⟨⟨Z724,Z4289,Z724,Z724⟩,⟨Z1519,Z5121,Z1519,Z1519⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6151,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3299,Z7043,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7090,(R u1 Z12 1)⟩,⟨Z770,Z4368,Z770,Z770⟩,⟨Z1541,Z5159,Z1541,Z1541⟩,⟨Z2560,Z6228,Z2560,Z2560⟩⟩,⟨⟨(R Z167 u8 8),Z3596,(R Z7284 u118 118),(R Z167 u8 8)⟩,⟨(R u91 Z977 91),Z4636,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,(R Z5366 u112 112),Z1773,Z1773⟩,⟨(R Z2778 u38 38),Z6566,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z460,Z3817,(R Z7694 u118 118),Z460⟩,⟨(R u24 Z1206 24),(R Z4802 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2134,Z5683,Z2134,Z2134⟩,⟨(R u57 Z2956 57),Z6773,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z643,Z4108,Z643,Z643⟩,⟨(R u27 Z1402 27),Z4993,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z6010,Z2325,Z2325⟩,⟨(R Z3210 u118 118),Z6923,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,Z7136,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u80 Z828 80) u112 112),Z4440,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u27 Z1566 27),Z5191,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2642 u116 116),(R Z6284 u118 118),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3639,(R Z7350 u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4700,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5401 u112 112),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2841,(R Z6680 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z499,Z3860,(R Z7731 u118 118),Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4829 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),(R Z5770 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6834,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,Z4184,Z680,Z680⟩,⟨Z1457,Z5072,Z1457,Z1457⟩,⟨Z2374,Z6064,Z2374,Z2374⟩,⟨Z3260,Z6986,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7174,(R u65 Z66 65)⟩,⟨Z904,Z4508,Z904,Z904⟩,⟨(R u24 Z1621 24),Z5256,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2660 52),Z6400,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z300,Z3706,Z7387,Z300⟩,⟨Z1095,(R Z4758 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R Z5481 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6721,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3886,Z7768,(R u91 Z541 91)⟩,⟨Z1354,(R (R Z4861 u8 8) u112 112),Z1354,Z1354⟩,⟨Z2207,(R Z5842 u112 112),Z2207,Z2207⟩,⟨(R u121 Z3136 121),(R Z6871 u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z707,Z4252,Z707,Z707⟩,⟨Z1505,Z5092,Z1505,Z1505⟩,⟨Z2420,Z6108,Z2420,Z2420⟩,⟨Z3278,Z7022,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z7246,(R u65 Z116 65)⟩,⟨Z931,Z4569,Z931,Z931⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨(R u37 Z2714 37),Z6535,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u104 Z386 104),Z3754,Z7533,(R u104 Z386 104)⟩,⟨Z1148,(R Z4783 u8 8),Z1148,Z1148⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),Z5592,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112)⟩,⟨(R u121 Z2940 121),Z6746,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4040 u8 8),(R Z7846 u118 118),(R u80 Z592 80)⟩,⟨(R u91 Z1385 91),(R Z4892 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z5964,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3180,Z6896,Z3180,Z3180⟩⟩,⟨⟨Z742,Z4304,Z742,Z742⟩,⟨Z1525,Z5132,Z1525,Z1525⟩,⟨(R u57 Z2497 57),(R Z6159 u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3308,(R Z7050 u118 118),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,Z7118,(R u1 Z17 1)⟩,⟨(R u80 Z806 80),Z4392,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1546,(R Z5172 u112 112),Z1546,Z1546⟩,⟨(R (R Z2589 u116 116) u118 118),Z6240,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨Z179,Z3604,(R Z7291 u118 118),Z179⟩,⟨Z985,(R Z4652 u112 112),Z985,Z985⟩,⟨Z1789,(R Z5375 u112 112),Z1789,Z1789⟩,⟨Z2813,(R Z6592 u118 118),Z2813,Z2813⟩⟩,⟨⟨Z472,Z3823,Z7700,Z472⟩,⟨(R u24 Z1219 24),(R (R Z4806 u8 8) u112 112),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2138 u44 44),Z5699,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2976 121),Z6778,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,⟨(R u91 Z1422 91),Z4999,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2336,(R Z6019 u118 118),Z2336,Z2336⟩,⟨Z3233,Z6930,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7143,(R u1 Z38 1)⟩,⟨(R Z852 u21 21),Z4456,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1580 91),Z5207,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2648 52),Z6358,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,Z7356,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),Z4716,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5405,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2855 u103 103),(R Z6701 u118 118),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z505,Z3866,(R Z7738 u118 118),Z505⟩,⟨Z1307,(R Z4839 u8 8),Z1307,Z1307⟩,⟨Z2161,Z5776,Z2161,Z2161⟩,⟨Z3052,Z6839,Z3052,Z3052⟩⟩,⟨⟨Z690,Z4200,Z690,Z690⟩,⟨(R u85 Z1475 85),Z5077,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2380 u102 102),Z6080,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3265,Z6991,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,Z7182,(R u65 Z70 65)⟩,⟨Z908,Z4524,Z908,Z908⟩,⟨(R u80 Z1644 80),Z5314,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2665 52),Z6514,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z326,Z3715,(R Z7396 u118 118),Z326⟩,⟨(R u24 Z1109 24),(R Z4765 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1901 101),(R Z5493 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2917 57),(R Z6728 u118 118),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3988 u8 8),Z7786,(R u91 Z550 91)⟩,⟨Z1358,(R Z4873 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2253 108),(R Z5852 u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3143 121),Z6876,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4272,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1509,Z5099,Z1509,Z1509⟩,⟨(R (R Z2429 u103 103) u112 112),Z6130,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3282,(R Z7028 u118 118),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,Z7252,(R u65 Z126 65)⟩,⟨Z935,Z4584,Z935,Z935⟩,⟨(R Z1735 u38 38),Z5348,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6549,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3760,(R Z7554 u118 118),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u24 Z1157 24),(R Z4788 u8 8),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2086,Z5599,Z2086,Z2086⟩,⟨(R u121 Z2944 121),Z6753,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4056,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1390 91),(R Z4903 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z5976,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3184,Z6901,Z3184,Z3184⟩⟩,⟨⟨(R u80 Z752 80),Z4320,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1529,Z5136,Z1529,Z1529⟩,⟨(R u121 Z2525 121),Z6168,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3314 u112 112),Z7057,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7065 u118 118),(R u1 Z4 1)⟩,⟨(R u80 Z758 80),Z4340,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1534,Z5142,Z1534,Z1534⟩,⟨(R u52 Z2544 52),Z6196,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z141,Z3577,(R Z7262 u118 118),Z141⟩,⟨(R u27 Z951 27),Z4608,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1758,Z5355,Z1758,Z1758⟩,⟨Z2764,(R Z6558 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7560,(R u65 Z434 65)⟩,⟨(R u85 Z1189 85),(R Z4794 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2106 121),Z5649,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R Z6761 u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4080,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1395 27),Z4925,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z5991,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3197,Z6911,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3378,Z7126,(R u65 Z23 65)⟩,⟨(R u80 Z815 80),Z4412,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1551,Z5180,Z1551,Z1551⟩,⟨Z2594,Z6258,Z2594,Z2594⟩⟩,⟨⟨Z187,Z3618,(R Z7317 u118 118),Z187⟩,⟨(R u52 Z1005 52),(R Z4672 u112 112),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1814 u103 103),(R Z5383 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2829,Z6656,Z2829,Z2829⟩⟩,⟨⟨Z483,Z3835,(R Z7720 u118 118),Z483⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4811 u8 8),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2147 108),(R Z5734 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2981 121),Z6801,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5057,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),Z6026,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3245,Z6953,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z7162,(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4476,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1591 91),Z5243,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2653 52),Z6382,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z287,Z3660,Z7364,Z287⟩,⟨(R u85 Z1077 85),(R Z4733 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z1859 108),Z5413,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2861,(R Z6707 u118 118),Z2861,Z2861⟩⟩,⟨⟨Z510,Z3876,Z7757,Z510⟩,⟨Z1344,(R Z4846 u8 8),Z1344,Z1344⟩,⟨(R Z2193 u44 44),(R Z5796 u112 112),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3100 u116 116),Z6847,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z700 80),Z4220,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u85 Z1493 85),Z5083,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,(R Z6091 u118 118),Z2389,Z2389⟩,⟨Z3271,Z6999,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,Z7209,(R u1 Z90 1)⟩,⟨Z921,Z4544,Z921,Z921⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5323,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2672 52),Z6526,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3724,Z7521,(R (R Z349 u69 69) u103 103)⟩,⟨Z1114,(R Z4772 u8 8),Z1114,Z1114⟩,⟨(R u37 Z1972 37),Z5526,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),Z6734,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,(R Z4008 u8 8),(R Z7795 u118 118),Z560⟩,⟨(R u91 Z1378 91),(R Z4882 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),Z5953,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3158,Z6884,Z3158,Z3158⟩⟩,⟨⟨Z716,Z4284,Z716,Z716⟩,⟨Z1515,Z5115,Z1515,Z1515⟩,⟨Z2438,Z6148,Z2438,Z2438⟩,⟨Z3294,Z7037,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7085,(R u1 Z9 1)⟩,⟨Z764,Z4356,Z764,Z764⟩,⟨Z1538,Z5152,Z1538,Z1538⟩,⟨(R u52 Z2553 52),Z6225,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R Z164 u8 8),Z3591,(R Z7280 u118 118),(R Z164 u8 8)⟩,⟨(R u91 Z970 91),(R Z4624 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1762,Z5362,Z1762,Z1762⟩,⟨(R Z2774 u38 38),Z6562,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,Z7688,(R u65 Z450 65)⟩,⟨(R Z1199 u88 88),(R Z4799 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2122,Z5675,Z2122,Z2122⟩,⟨(R u57 Z2953 57),Z6768,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,(R Z4096 u112 112),Z639,Z639⟩,⟨(R u27 Z1399 27),Z4951,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z6006,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3206 u118 118),Z6916,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7132,(R u65 Z31 65)⟩,⟨(R (R u80 Z825 80) u112 112),Z4428,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u27 Z1559 27),Z5187,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2633,Z6271,Z2633,Z2633⟩⟩,⟨⟨Z191,Z3633,Z7344,Z191⟩,⟨Z1018,Z4688,Z1018,Z1018⟩,⟨Z1822,(R Z5390 u112 112),Z1822,Z1822⟩,⟨Z2834,Z6666,Z2834,Z2834⟩⟩,⟨⟨Z492,Z3854,Z7725,Z492⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4821 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2154 108),Z5742,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6829,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z677,Z4172,Z677,Z677⟩,⟨Z1446,Z5065,Z1446,Z1446⟩,⟨Z2361,Z6046,Z2361,Z2361⟩,⟨Z3257,Z6958,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3446,(R Z7170 u118 118),(R u65 Z63 65)⟩,⟨Z896,Z4496,Z896,Z896⟩,⟨(R u91 Z1598 91),Z5253,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2657 52),Z6393,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3666,Z7383,(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4754 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z5432,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2870 52),Z6715,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u27 Z520 27),Z3882,Z7762,(R u27 Z520 27)⟩,⟨Z1351,(R Z4857 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2201 108),Z5813,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3112 57),Z6854,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z704,Z4236,Z704,Z704⟩,⟨Z1502,Z5087,Z1502,Z1502⟩,⟨Z2398,Z6096,Z2398,Z2398⟩,⟨Z3275,(R Z7006 u118 118),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,Z7242,(R u1 Z100 1)⟩,⟨Z927,Z4560,Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5334,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),Z6532,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u80 Z381 80),Z3746,(R Z7528 u118 118),(R u80 Z381 80)⟩,⟨(R u85 Z1129 85),(R Z4778 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),Z5589,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112)⟩,⟨(R u121 Z2936 121),Z6742,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4028 u8 8),Z7836,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1382 91),(R (R Z4888 u8 8) u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z5958,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3174,Z6891,Z3174,Z3174⟩⟩,⟨⟨Z735,Z4292,Z735,Z735⟩,⟨Z1520,Z5124,Z1520,Z1520⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6152,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3301,Z7044,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3352,(R Z7092 u118 118),(R u1 Z13 1)⟩,⟨Z776,Z4372,Z776,Z776⟩,⟨Z1543,Z5161,Z1543,Z1543⟩,⟨Z2577,Z6230,Z2577,Z2577⟩⟩,⟨⟨Z175,Z3598,Z7285,Z175⟩,⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1786,Z5371,Z1786,Z1786⟩,⟨(R Z2779 u38 38),Z6568,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z463,Z3818,Z7695,Z463⟩,⟨(R u24 Z1208 24),(R Z4803 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2135,(R Z5688 u112 112),Z2135,Z2135⟩,⟨(R u121 Z2973 121),Z6774,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z644,Z4112,Z644,Z644⟩,⟨(R u27 Z1403 27),Z4994,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨Z3211,Z6926,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3412,Z7139,Z35⟩,⟨(R (R u80 Z829 80) u112 112),(R Z4444 u112 112),(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u27 Z1570 27),Z5193,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2644 u116 116),Z6285,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,Z7351,(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4704,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 Z1845 104),(R Z5402 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2845,Z6681,Z2845,Z2845⟩⟩,⟨⟨Z501,Z3861,Z7732,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4832 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2158 108),(R Z5772 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6836 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4188,Z681,Z681⟩,⟨(R Z1469 u21 21),Z5073,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6066,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3262,Z6987,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z7177,(R u65 Z67 65)⟩,⟨Z905,Z4512,Z905,Z905⟩,⟨(R Z1629 u16 16),Z5273,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2661 52),Z6494,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3707,(R Z7389 u118 118),(R Z322 u8 8)⟩,⟨(R u24 Z1106 24),(R Z4759 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5487,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u104 Z2893 104),Z6722,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3976 u8 8),Z7782,(R u91 Z544 91)⟩,⟨Z1355,(R Z4862 u8 8),Z1355,Z1355⟩,⟨Z2222,(R Z5849 u112 112),Z2222,Z2222⟩,⟨(R u121 Z3137 121),Z6872,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4255,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1506,Z5093,Z1506,Z1506⟩,⟨Z2421,Z6113,Z2421,Z2421⟩,⟨Z3279,(R Z7024 u118 118),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,Z7247,(R u65 Z117 65)⟩,⟨Z932,Z4572,Z932,Z932⟩,⟨Z1726,Z5342,Z1726,Z1726⟩,⟨(R u101 Z2738 101),Z6536,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3756,(R Z7536 u118 118),(R u104 (R u80 Z388 80) 104)⟩,⟨(R u24 Z1154 24),(R Z4784 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z5593,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,⟨(R u121 Z2941 121),Z6747,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4044 u8 8),(R Z7847 u118 118),(R u80 Z596 80)⟩,⟨(R u91 Z1387 91),(R Z4893 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z5966,Z2276,Z2276⟩,⟨Z3181,(R Z6898 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R Z747 u16 16),Z4308,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1526,Z5133,Z1526,Z1526⟩,⟨(R u57 Z2503 57),(R Z6160 u118 118),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3311 u112 112),Z7051,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7119,(R u1 Z18 1)⟩,⟨(R u80 Z808 80),(R Z4396 u112 112),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1547,(R Z5174 u112 112),Z1547,Z1547⟩,⟨(R (R Z2590 u116 116) u118 118),Z6253,(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨Z180,Z3613,Z7309,Z180⟩,⟨Z989,(R Z4656 u112 112),Z989,Z989⟩,⟨Z1791,Z5376,Z1791,Z1791⟩,⟨Z2815,Z6593,Z2815,Z2815⟩⟩,⟨⟨Z475,Z3824,(R Z7702 u118 118),Z475⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4807 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2140 u44 44),Z5704,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2977 121),Z6795,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z663,Z4136,Z663,Z663⟩,⟨(R u91 Z1423 91),Z5000,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R Z6020 u118 118),Z2341,Z2341⟩,⟨Z3234,Z6931,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,Z7144,(R u1 Z39 1)⟩,⟨(R u65 Z859 65),Z4460,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z5214,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2649 52),Z6362,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3647,Z7357,(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),Z4720,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 Z1851 104),Z5406,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2856 u103 103),(R Z6702 u118 118),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z506,Z3868,Z7739,Z506⟩,⟨Z1324,(R Z4841 u8 8),Z1324,Z1324⟩,⟨Z2162,Z5779,Z2162,Z2162⟩,⟨(R Z3075 u44 44),Z6842,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z691,Z4204,Z691,Z691⟩,⟨(R u85 Z1481 85),Z5078,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6082,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3267,Z6992,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3483,(R Z7185 u118 118),(R u65 Z71 65)⟩,⟨Z909,(R Z4528 u112 112),Z909,Z909⟩,⟨(R u80 Z1648 80),Z5317,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2666 52),Z6516,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z331,Z3716,Z7512,Z331⟩,⟨(R u24 Z1110 24),(R Z4766 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5513,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2924 57),Z6729,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3992 u8 8),(R Z7788 u118 118),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R Z4874 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2257 108),Z5854,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),Z6877,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4273,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1510,Z5100,Z1510,Z1510⟩,⟨(R (R Z2430 u103 103) u112 112),Z6131,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3283,Z7029,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R Z7254 u118 118),(R u65 Z127 65)⟩,⟨Z936,Z4588,Z936,Z936⟩,⟨Z1736,Z5350,Z1736,Z1736⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6550,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3762,Z7555,(R u104 (R u80 Z397 80) 104)⟩,⟨(R u24 Z1158 24),(R Z4789 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2093 121),Z5600,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z6754,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4060,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1391 91),Z4905,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),Z5986,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3187,Z6903,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z753 80),Z4324,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1530,Z5138,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6178,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3315 u112 112),Z7058,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z7066,(R u1 Z5 1)⟩,⟨(R u80 Z759 80),(R Z4344 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1535,Z5145,Z1535,Z1535⟩,⟨(R u52 Z2545 52),Z6198,(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨Z161,Z3578,Z7263,Z161⟩,⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1759 u102 102),(R Z5356 u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2766,(R Z6559 u118 118),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R Z7564 u118 118),(R u65 Z437 65)⟩,⟨(R u85 Z1190 85),(R Z4795 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2109 121),Z5666,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),Z6762,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4084,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1396 27),Z4937,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z5992,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3200,Z6912,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3380,Z7127,(R u65 Z25 65)⟩,⟨(R u80 Z817 80),Z4416,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1552,Z5181,Z1552,Z1552⟩,⟨(R u52 Z2597 52),Z6260,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z188,Z3619,Z7318,Z188⟩,⟨(R u24 Z1006 24),Z4676,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1817 u103 103),Z5384,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2830,(R Z6662 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z484,Z3837,Z7721,Z484⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4812 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2148,(R Z5735 u112 112),Z2148,Z2148⟩,⟨(R u121 Z2982 121),(R Z6803 u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4160,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z5060,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),Z6028,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3246,Z6954,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3441,(R Z7164 u118 118),(R u1 Z44 1)⟩,⟨Z883,Z4480,Z883,Z883⟩,⟨(R u91 Z1592 91),Z5248,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2654 52),Z6384,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z290,Z3661,Z7365,Z290⟩,⟨(R u85 Z1083 85),(R Z4738 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5415,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u24 Z2863 24),(R Z6708 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z511,Z3879,Z7758,Z511⟩,⟨Z1345,(R Z4847 u8 8),Z1345,Z1345⟩,⟨(R Z2195 u44 44),(R Z5798 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z701 80),Z4224,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1496,Z5084,Z1496,Z1496⟩,⟨Z2390,(R Z6092 u118 118),Z2390,Z2390⟩,⟨Z3272,Z7000,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7212 u118 118),(R u1 Z91 1)⟩,⟨Z922,Z4548,Z922,Z922⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5324,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2673 52),Z6527,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3742,Z7522,(R (R Z350 u69 69) u103 103)⟩,⟨Z1115,(R Z4774 u8 8),Z1115,Z1115⟩,⟨(R u37 Z1973 37),Z5529,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),Z6737,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,(R Z4016 u8 8),Z7796,Z565⟩,⟨(R u91 Z1379 91),(R (R Z4883 u8 8) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),Z5954,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3166,Z6885,Z3166,Z3166⟩⟩,⟨⟨Z717,(R Z4287 u112 112),Z717,Z717⟩,⟨Z1516,Z5116,Z1516,Z1516⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6149,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3295,Z7039,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7086,(R u1 Z10 1)⟩,⟨Z765,Z4360,Z765,Z765⟩,⟨Z1539,Z5153,Z1539,Z1539⟩,⟨(R u52 Z2554 52),Z6226,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z165,Z3593,Z7281,Z165⟩,⟨(R u91 Z971 91),Z4628,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1763 u102 102),Z5364,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2776 u38 38),Z6563,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z455,Z3814,Z7691,Z455⟩,⟨(R u24 Z1202 24),(R Z4800 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2124,Z5676,Z2124,Z2124⟩,⟨(R u57 Z2954 57),Z6769,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z640,Z4100,Z640,Z640⟩,⟨(R u27 Z1400 27),Z4979,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6007,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3208 u118 118),Z6921,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R Z7134 u118 118),(R u65 Z32 65)⟩,⟨(R (R u80 Z826 80) u112 112),Z4432,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u27 Z1560 27),Z5188,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,Z6272,Z2639,Z2639⟩⟩,⟨⟨Z192,Z3635,Z7347,Z192⟩,⟨Z1029,Z4692,Z1029,Z1029⟩,⟨(R u52 Z1828 52),(R Z5397 u112 112),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2837,Z6668,Z2837,Z2837⟩⟩,⟨⟨Z497,Z3858,Z7726,Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4826 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2155 108),Z5749,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6830,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z678,Z4176,Z678,Z678⟩,⟨Z1447,(R Z5066 u112 112),Z1447,Z1447⟩,⟨Z2362,Z6058,Z2362,Z2362⟩,⟨Z3258,Z6982,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3447,(R Z7171 u118 118),(R u65 Z64 65)⟩,⟨Z898,Z4500,Z898,Z898⟩,⟨Z1606,Z5254,Z1606,Z1606⟩,⟨(R u52 Z2658 52),Z6394,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3668,(R Z7385 u118 118),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4755 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5437,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6717,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3883,(R Z7766 u118 118),(R u27 Z522 27)⟩,⟨Z1352,(R Z4858 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2203 108),(R Z5839 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3118 57),Z6855,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z705,Z4244,Z705,Z705⟩,⟨Z1503,Z5088,Z1503,Z1503⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3276,Z7007,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,Z7243,(R u1 Z101 1)⟩,⟨Z928,(R Z4564 u112 112),Z928,Z928⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5335,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),Z6533,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u104 Z383 104),Z3747,Z7529,(R u104 Z383 104)⟩,⟨Z1138,(R Z4781 u8 8),Z1138,Z1138⟩,⟨(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),Z5590,(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112)⟩,⟨(R u121 Z2938 121),Z6743,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4032 u8 8),(R Z7840 u118 118),(R Z589 u44 44)⟩,⟨(R u91 Z1383 91),(R Z4889 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5960,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3175,Z6892,Z3175,Z3175⟩⟩,⟨⟨Z739,Z4296,Z739,Z739⟩,⟨Z1521,Z5128,Z1521,Z1521⟩,⟨Z2488,(R Z6157 u118 118),Z2488,Z2488⟩,⟨Z3303,Z7047,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,Z7093,(R u1 Z15 1)⟩,⟨(R u80 Z804 80),Z4384,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1544,(R Z5165 u112 112),Z1544,Z1544⟩,⟨Z2587,Z6232,Z2587,Z2587⟩⟩,⟨⟨Z176,Z3602,Z7286,Z176⟩,⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,Z5372,Z1787,Z1787⟩,⟨Z2806,Z6582,Z2806,Z2806⟩⟩,⟨⟨Z469,Z3820,Z7696,Z469⟩,⟨(R u24 Z1212 24),(R Z4804 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2136,(R Z5689 u112 112),Z2136,Z2136⟩,⟨(R u121 Z2974 121),(R Z6776 u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,⟨(R u27 Z1404 27),(R Z4995 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,(R Z6017 u118 118),Z2332,Z2332⟩,⟨Z3219,Z6927,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z7140,(R u1 Z36 1)⟩,⟨Z830,Z4448,Z830,Z830⟩,⟨(R u27 Z1571 27),Z5196,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2645 u116 116),Z6287,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,Z7352,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4708,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z1846 108),Z5403,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2850,Z6683,Z2850,Z2850⟩⟩,⟨⟨Z503,Z3863,Z7735,Z503⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4835 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2159 108),(R Z5773 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6837,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z688,Z4192,Z688,Z688⟩,⟨Z1470,Z5075,Z1470,Z1470⟩,⟨(R (R Z2377 u102 102) u112 112),Z6068,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3263,(R Z6989 u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7178,(R u65 Z68 65)⟩,⟨Z906,Z4516,Z906,Z906⟩,⟨(R u80 Z1635 80),Z5282,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2662 52),Z6496,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3708,Z7390,(R Z323 u8 8)⟩,⟨(R u24 Z1107 24),(R (R Z4761 u8 8) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1898 101),(R Z5488 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6725,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3980 u8 8),(R Z7784 u118 118),(R u91 Z546 91)⟩,⟨Z1356,(R Z4866 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2251 108),(R Z5850 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3138 121),Z6873,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4256,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1507,(R Z5095 u112 112),Z1507,Z1507⟩,⟨Z2424,Z6114,Z2424,Z2424⟩,⟨Z3280,Z7025,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z7248,(R u65 Z118 65)⟩,⟨Z933,Z4576,Z933,Z933⟩,⟨(R Z1733 u38 38),(R Z5345 u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2740 101),Z6545,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u80 Z390 80),Z3758,Z7537,(R u80 Z390 80)⟩,⟨(R u24 Z1155 24),(R Z4786 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2064,Z5595,Z2064,Z2064⟩,⟨(R u121 Z2942 121),Z6748,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4048 u8 8),Z7848,(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1388 91),(R Z4895 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z5968,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3182,Z6899,Z3182,Z3182⟩⟩,⟨⟨(R Z749 u16 16),Z4311,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1527,Z5134,Z1527,Z1527⟩,⟨(R u121 Z2516 121),Z6162,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,Z7052,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z7122,(R u65 Z19 65)⟩,⟨(R u80 Z809 80),Z4400,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1548,(R Z5175 u112 112),Z1548,Z1548⟩,⟨(R Z2591 u116 116),Z6254,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z181,Z3614,Z7310,Z181⟩,⟨(R u52 Z999 52),(R Z4660 u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨Z2824,Z6594,Z2824,Z2824⟩⟩,⟨⟨Z478,Z3825,Z7703,Z478⟩,⟨(R u24 Z1223 24),(R Z4808 u8 8),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2141 u44 44),Z5705,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2978 121),Z6796,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4140,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z5003,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z6021,Z2342,Z2342⟩,⟨Z3236,Z6948,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z7158,(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4464,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1585 91),(R Z5215 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2650 52),Z6364,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3649,(R Z7359 u118 118),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1072 85),Z4724,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u108 Z1853 108),Z5407,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2858 u103 103),(R Z6703 u118 118),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z507,Z3873,Z7740,Z507⟩,⟨Z1329,(R (R Z4842 u8 8) u112 112),Z1329,Z1329⟩,⟨Z2163,Z5780,Z2163,Z2163⟩,⟨(R u108 Z3090 108),Z6843,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4208,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u85 Z1482 85),Z5079,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨Z3268,Z6995,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z87,Z3488,Z7186,Z87⟩,⟨Z910,Z4532,Z910,Z910⟩,⟨(R u80 Z1651 80),Z5318,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2667 52),(R Z6522 u118 118),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z334,Z3718,Z7513,Z334⟩,⟨(R u24 Z1111 24),(R Z4767 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1969 37),(R Z5514 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),Z6730,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3996 u8 8),Z7789,(R u91 Z555 91)⟩,⟨(R u27 Z1365 27),(R (R Z4876 u8 8) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),Z5858,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3149 121),(R Z6881 u118 118),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4275,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1511,Z5101,Z1511,Z1511⟩,⟨(R (R Z2432 u103 103) u112 112),Z6132,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3284,Z7030,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7255,(R u65 Z129 65)⟩,⟨(R u27 Z938 27),(R Z4596 u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1737 u38 38),Z5351,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2758,Z6551,Z2758,Z2758⟩⟩,⟨⟨Z406,Z3763,Z7556,Z406⟩,⟨(R u85 Z1186 85),(R Z4791 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2096 121),Z5602,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z6755,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z606 108),Z4068,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1392 91),Z4909,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z5988,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3188,Z6906,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z754 80),Z4328,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1531,Z5139,Z1531,Z1531⟩,⟨Z2537,Z6193,Z2537,Z2537⟩,⟨(R Z3316 u112 112),Z7059,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z7067,(R u1 Z6 1)⟩,⟨(R u80 Z760 80),Z4348,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1536,Z5147,Z1536,Z1536⟩,⟨Z2547,(R Z6222 u118 118),Z2547,Z2547⟩⟩,⟨⟨(R Z162 u8 8),Z3579,Z7264,(R Z162 u8 8)⟩,⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1760 u102 102),Z5357,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2768,(R Z6560 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R Z7565 u118 118),(R u65 Z441 65)⟩,⟨Z1193,(R Z4796 u8 8),Z1193,Z1193⟩,⟨Z2112,Z5672,Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z6763,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨(R u27 Z1397 27),Z4940,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z5994,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3203,(R Z6914 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,Z7128,(R u65 Z26 65)⟩,⟨(R u80 Z820 80),Z4420,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u27 Z1554 27),Z5183,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2600 52),Z6269,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z189,Z3620,Z7319,Z189⟩,⟨(R u52 (R u24 Z1007 24) 52),Z4680,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨Z2831,(R Z6664 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z485,Z3839,Z7722,Z485⟩,⟨Z1254,(R Z4816 u8 8),Z1254,Z1254⟩,⟨Z2150,(R Z5736 u112 112),Z2150,Z2150⟩,⟨Z2998,Z6804,Z2998,Z2998⟩⟩,⟨⟨Z671,(R Z4164 u112 112),Z671,Z671⟩,⟨(R u91 Z1429 91),Z5061,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),Z6030,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3247,(R Z6956 u118 118),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,Z7165,(R u1 Z45 1)⟩,⟨Z887,(R Z4488 u112 112),Z887,Z887⟩,⟨(R u91 Z1596 91),Z5249,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2655 52),(R Z6390 u118 118),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z294 u69 69),Z3663,(R Z7367 u118 118),(R Z294 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4752 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z5416,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z6713,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨Z512,Z3880,(R Z7760 u118 118),Z512⟩,⟨Z1347,(R Z4848 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2197 108),Z5805,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3106 57),Z6851,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z702,(R Z4228 u112 112),Z702,Z702⟩,⟨Z1500,Z5085,Z1500,Z1500⟩,⟨Z2392,Z6093,Z2392,Z2392⟩,⟨Z3273,Z7003,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z7213,(R u1 Z92 1)⟩,⟨Z924,Z4552,Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5325,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2700,Z6528,Z2700,Z2700⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3743,Z7525,(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1126 85),(R Z4776 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1974 37),(R Z5544 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),Z6738,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z567,(R Z4020 u8 8),(R Z7834 u118 118),Z567⟩,⟨(R u91 Z1380 91),(R (R Z4886 u8 8) u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2269 108),Z5955,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3172,Z6887,Z3172,Z3172⟩⟩,⟨⟨Z722,(R Z4288 u112 112),Z722,Z722⟩,⟨Z1518,(R Z5120 u112 112),Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u44 44),Z6150,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3297,Z7042,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z7089,(R u1 Z11 1)⟩,⟨Z768,Z4364,Z768,Z768⟩,⟨Z1540,Z5154,Z1540,Z1540⟩,⟨(R u52 Z2557 52),Z6227,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3595,Z7282,(R Z166 u8 8)⟩,⟨(R u91 Z973 91),Z4632,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6564,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z459,Z3816,Z7692,Z459⟩,⟨(R u24 Z1203 24),(R Z4801 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2126,Z5677,Z2126,Z2126⟩,⟨(R u57 Z2955 57),Z6770,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z642,Z4104,Z642,Z642⟩,⟨(R u27 Z1401 27),Z4992,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z6008,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3209 u118 118),Z6922,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,Z7135,(R u65 Z33 65)⟩,⟨(R (R u80 Z827 80) u112 112),Z4436,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u27 Z1565 27),Z5189,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2641 u116 116),(R Z6282 u118 118),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z193,Z3637,Z7348,Z193⟩,⟨(R Z1036 u88 88),Z4696,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u52 Z1834 52),(R Z5400 u112 112),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2839,(R Z6678 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z498,Z3859,(R Z7730 u118 118),Z498⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4827 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2156 108),(R Z5769 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6833,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z679,Z4180,Z679,Z679⟩,⟨Z1450,Z5071,Z1450,Z1450⟩,⟨Z2365,Z6062,Z2365,Z2365⟩,⟨Z3259,Z6983,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,Z7172,(R u65 Z65 65)⟩,⟨Z901,Z4504,Z901,Z901⟩,⟨(R u24 Z1617 24),Z5255,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2659 52),Z6398,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3670,Z7386,(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4756 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1883 37),Z5458,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u24 Z2874 24),Z6720,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u27 Z531 27),Z3885,(R Z7767 u118 118),(R u27 Z531 27)⟩,⟨Z1353,(R Z4860 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2205 108),(R Z5841 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3132 121),Z6869,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4248,Z706,Z706⟩,⟨Z1504,Z5089,Z1504,Z1504⟩,⟨Z2404,Z6106,Z2404,Z2404⟩,⟨Z3277,Z7008,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R Z7245 u118 118),(R u65 Z115 65)⟩,⟨Z930,Z4568,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5340,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2712 37),Z6534,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u80 Z384 80),Z3749,Z7530,(R u80 Z384 80)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4782 u8 8),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),(R Z5591 u112 112),(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,⟨(R u121 Z2939 121),(R Z6745 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4036 u8 8),(R Z7841 u118 118),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),(R Z4891 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5962,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3178,Z6895,Z3178,Z3178⟩⟩,⟨⟨Z740,Z4300,Z740,Z740⟩,⟨Z1524,(R Z5131 u112 112),Z1524,Z1524⟩,⟨(R u57 Z2490 57),(R Z6158 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3305,Z7048,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7094,(R u1 Z16 1)⟩,⟨(R u80 Z805 80),Z4388,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1545,Z5171,Z1545,Z1545⟩,⟨(R (R Z2588 u116 116) u118 118),Z6238,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨Z177,Z3603,(R Z7290 u118 118),Z177⟩,⟨(R u91 Z982 91),Z4648,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,Z5373,Z1788,Z1788⟩,⟨Z2811,(R Z6590 u118 118),Z2811,Z2811⟩⟩,⟨⟨Z471,Z3821,Z7699,Z471⟩,⟨(R u24 Z1214 24),(R Z4805 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2137,Z5694,Z2137,Z2137⟩,⟨(R u121 Z2975 121),Z6777,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,⟨(R u91 Z1421 91),Z4997,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2335,(R Z6018 u118 118),Z2335,Z2335⟩,⟨Z3232,(R Z6929 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R Z7142 u118 118),(R u1 Z37 1)⟩,⟨(R u1 Z840 1),Z4452,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),Z5199,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z6291,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3644,Z7353,Z247⟩,⟨(R (R Z1041 u88 88) u116 116),Z4712,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1848,Z5404,Z1848,Z1848⟩,⟨(R Z2853 u103 103),Z6688,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z504,Z3864,Z7736,Z504⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4838 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,Z5774,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6838,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z689,Z4196,Z689,Z689⟩,⟨(R Z1472 u21 21),Z5076,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6078,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3264,Z6990,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z7179,(R u65 Z69 65)⟩,⟨Z907,Z4520,Z907,Z907⟩,⟨(R u80 Z1642 80),Z5308,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2663 52),Z6498,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3713,(R Z7395 u118 118),(R Z324 u8 8)⟩,⟨(R u24 Z1108 24),(R Z4762 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1899 101),(R Z5492 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),Z6726,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3984 u8 8),Z7785,(R u91 Z548 91)⟩,⟨Z1357,(R (R Z4869 u8 8) u112 112),Z1357,Z1357⟩,⟨(R u108 Z2252 108),(R Z5851 u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3142 121),(R Z6875 u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4264,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1508,Z5098,Z1508,Z1508⟩,⟨Z2427,Z6129,Z2427,Z2427⟩,⟨Z3281,Z7026,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z7251,(R u65 Z125 65)⟩,⟨Z934,Z4580,Z934,Z934⟩,⟨(R Z1734 u38 38),Z5346,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6546,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u104 Z392 104),Z3759,Z7552,(R u104 Z392 104)⟩,⟨(R u24 Z1156 24),(R Z4787 u8 8),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u57 Z2067 57),Z5596,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z6750,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4052,(R Z7852 u118 118),(R u80 Z602 80)⟩,⟨(R u91 Z1389 91),(R Z4901 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),Z5974,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3183,Z6900,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z751 80),Z4312,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1528,Z5135,Z1528,Z1528⟩,⟨(R u121 Z2523 121),Z6164,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3313 u112 112),Z7054,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7123,(R u65 Z21 65)⟩,⟨(R u80 Z811 80),Z4404,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1549,(R Z5177 u112 112),Z1549,Z1549⟩,⟨(R Z2592 u118 118),Z6255,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z184,Z3615,Z7311,Z184⟩,⟨(R u24 Z1001 24),(R Z4664 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1812 u103 103),Z5379,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2827,Z6595,Z2827,Z2827⟩⟩,⟨⟨Z480,Z3830,Z7704,Z480⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4809 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2144 108),Z5721,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2979 121),Z6797,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4148,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5004,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨Z3239,Z6949,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R Z7160 u118 118),(R u1 Z41 1)⟩,⟨(R u65 Z866 65),Z4468,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z5221,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2651 52),Z6366,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3651,Z7360,(R Z272 u38 38)⟩,⟨(R u85 Z1073 85),Z4728,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5409,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2859,(R Z6704 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z508,Z3874,Z7754,Z508⟩,⟨Z1330,(R Z4843 u8 8),Z1330,Z1330⟩,⟨Z2168,Z5784,Z2168,Z2168⟩,⟨(R u108 Z3094 108),(R Z6845 u118 118),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z698 80),Z4212,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1483,(R Z5081 u112 112),Z1483,Z1483⟩,⟨Z2385,(R Z6089 u118 118),Z2385,Z2385⟩,⟨Z3269,Z6996,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7187,Z88⟩,⟨Z911,Z4536,Z911,Z911⟩,⟨(R Z1654 u88 88),(R Z5320 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2669 52),(R Z6524 u118 118),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3719,Z7517,(R Z347 u69 69)⟩,⟨Z1112,(R Z4768 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1970 37),Z5520,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),Z6731,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4000 u8 8),Z7790,(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),(R Z4880 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2259 108),Z5859,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3150 121),(R Z6882 u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z714,Z4276,Z714,Z714⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨(R (R Z2433 u103 103) u112 112),Z6134,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3291,(R Z7034 u118 118),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z7256,(R u65 Z130 65)⟩,⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,Z5352,Z1752,Z1752⟩,⟨Z2760,Z6552,Z2760,Z2760⟩⟩,⟨⟨(R u1 Z411 1),Z3764,(R Z7558 u118 118),(R u1 Z411 1)⟩,⟨(R u85 Z1187 85),(R (R Z4792 u8 8) u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2100 121),(R Z5634 u112 112),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z6758,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4072,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1393 91),Z4915,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z5989,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3194,Z6907,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z755 80),Z4332,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1532,Z5140,Z1532,Z1532⟩,⟨Z2541,Z6194,Z2541,Z2541⟩,⟨Z3317,Z7062,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41790 ok41790)
