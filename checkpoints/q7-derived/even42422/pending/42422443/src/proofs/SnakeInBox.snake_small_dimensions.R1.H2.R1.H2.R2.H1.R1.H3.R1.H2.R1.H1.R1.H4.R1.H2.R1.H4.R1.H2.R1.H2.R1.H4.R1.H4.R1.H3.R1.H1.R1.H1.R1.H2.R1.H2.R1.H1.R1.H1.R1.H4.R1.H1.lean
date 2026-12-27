import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 14899429402) (lf 57349)) (node (lf 35736342749209) (lf 864793392365174842) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001394393243) (lf 131953072865326) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862815) (lf 129750358917200) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 684626317392527492) (lf 3375413) (lf 1062971568588423200) (lf 684626317392527492)) (node (lf 8412526040113556504708) (lf 131951865495580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341883) (lf 882803942382665736) (lf 8523341883) (lf 8523341883)) (node (lf 16040911075) (lf 8117306057544056471560) (lf 16040911075) (lf 16040911075))) (node (node (lf 12147990681) (lf 3309933) (lf 1048656) (lf 12147990681)) (node (lf 130304812884109) (lf 131956428898400) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925325) (lf 720660606197432346) (lf 1925325) (lf 1925325)) (node (lf 9372026984762365821102) (lf 6493974566855176880140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129237069837) (lf 864776899690758172) (lf 51129237069837) (lf 51129237069837)) (node (lf 483379) (lf 1080989265364287516) (lf 483379) (lf 483379)) (node (lf 1761491) (lf 1071946879254511652) (lf 1761491) (lf 1761491)) (node (lf 8389615707) (lf 90169483231246) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 3293453) (lf 122056126103578) (lf 1335431)) (node (lf 106113677910161) (lf 131954280759307) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860077) (lf 1080987068756918336) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212065) (lf 14899634304) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887652997285959254020) (lf 3309885) (lf 999895885305741348) (lf 9887652997285959254020)) (node (lf 8486285992611741450374) (lf 131952670801960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738222010401) (lf 1112477078286237708) (lf 35738222010401) (lf 35738222010401)) (node (lf 136355549855912) (lf 7231970428395444469768) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 10268893331) (lf 3424633) (lf 990888681219424304) (lf 10268893331)) (node (lf 131403519221927) (lf 6420223628153316507676) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1062947928685772826) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 96766418878476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230797) (lf 1008893187278503966) (lf 121506572230797) (lf 121506572230797)) (node (lf 16443154597) (lf 8412490009113151242280) (lf 16443154597) (lf 16443154597)) (node (lf 136354475983060) (lf 14765416540) (lf 136354475983060) (lf 136354475983060)) (node (lf 70926889492541) (lf 130851414065166) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1155205) (lf 3490073) (lf 738678308409212960) (lf 1155205)) (node (lf 8265006124671624773776) (lf 131955757768790) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557187765) (lf 139654083887176) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520101) (lf 630578723212591112) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 113810124972175) (lf 3178833) (lf 8707854084876131860516) (lf 113810124972175)) (node (lf 11342766217) (lf 1008901983707070510) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 122055186341900) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930565189677) (lf 8707854069482969071624) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893321) (lf 125353654517827) (lf 8707854102468317904964) (lf 10268893321)) (node (lf 35737416605737) (lf 9297933718055750565916) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 98417028759584) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 8117450174931155845132) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121423) (lf 1134999474403246120) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564851) (lf 6862999537914772619308) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 990888681219186736) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054703804) (lf 122055320797198) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1122439) (lf 3195173) (lf 8117414157129253093408) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 136355549110392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 1144052859924365436) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547845) (lf 999883788798607368) (lf 16443547845) (lf 16443547845))) (node (node (lf 6493974569610265067656) (lf 3277149) (lf 12617121852) (lf 6493974569610265067656)) (node (lf 33538393350157) (lf 1026926277821235264) (lf 33538393350157) (lf 33538393350157)) (node (lf 125358017388676) (lf 12013649934) (lf 125358017388676) (lf 125358017388676)) (node (lf 9298240007368015970476) (lf 8707502790911056789516) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85231410240267290920763402) (lf 139647641542782) (lf 1062971572614955100) (lf 85231410240267290920763402)) (node (lf 132503030833321) (lf 9150422815860589019164) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 846766897885577252) (lf 1745107) (lf 1745107)) (node (lf 1040503) (lf 84671925010446) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076311) (lf 1035923581135798318) (lf 122606218076311) (lf 122606218076311)) (node (lf 3825541145) (lf 131952938647596) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 990899682174271556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841377) (lf 8117288053041151606810) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 90119) (lf 3358983) (lf 8117360110635189665818) (lf 90119)) (node (lf 53328528777241) (lf 1026922978950807610) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029082) (lf 1135039059170656302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 12013535312) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 756688309946753156) (lf 3408183) (lf 1071944680835235872) (lf 756688309946753156)) (node (lf 3154452519) (lf 810734804009386014) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 990866690986631176) (lf 12953575611) (lf 12953575611)) (node (lf 15504023721) (lf 738665114269679624) (lf 15504023721) (lf 15504023721))) (node (node (lf 14295670941) (lf 3285391) (lf 14764998748) (lf 14295670941)) (node (lf 1062952877965025420) (lf 131956697333860) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695883) (lf 12013748250) (lf 1695883) (lf 1695883)) (node (lf 132507192107185) (lf 8117288045344570212364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384602653) (lf 131951864545291) (lf 51131384602653) (lf 51131384602653)) (node (lf 1532083) (lf 1144046257217454108) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 11811577904) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 738668409583337486) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 729663413244969092) (lf 3244303) (lf 1071978767440527386) (lf 729663413244969092)) (node (lf 106113677893785) (lf 1144019867797536832) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311925) (lf 1117024661869101120) (lf 68723839311925) (lf 68723839311925)) (node (lf 1859683) (lf 130850474614894) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 3440961) (lf 8707709969688055742500) (lf 7526974222789667537028)) (node (lf 26940786647049) (lf 864785696119324716) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 1112479277309526028) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315742819) (lf 8781496930589865377800) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429708439) (lf 3539321) (lf 8781641067768174051376) (lf 14429708439)) (node (lf 131403384938639) (lf 8264898035527627112476) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827023) (lf 84670985691162) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 120955675049996) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 1134993976845107230) (lf 14832378013) (lf 14832378013)) (node (lf 466967) (lf 1080959579355201576) (lf 466967) (lf 466967)) (node (lf 136354475983000) (lf 1818743) (lf 136354475983000) (lf 136354475983000)) (node (lf 114852675792889672658419772) (lf 8707655914397899292686) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1613957) (lf 3277083) (lf 10738073632) (lf 1613957)) (node (lf 11208532131) (lf 1035951068926492768) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 9298185950421209350228) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604257418382426180) (lf 6936615357632695353352) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7600842271574581174410) (lf 3342673) (lf 122056797585444) (lf 7600842271574581174410)) (node (lf 101716168319113) (lf 98965710766132) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305118368) (lf 1112518859728715788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1639378441399517228) (lf 1071978766232567816) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 12416393353) (lf 92368641548328) (lf 1071978770259099716) (lf 12416393353)) (node (lf 1369129474381414440) (lf 7822203199355556839452) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698602707) (lf 122056528519200) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 882782501369053196) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850933027094542) (lf 864785695783780396) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564823) (lf 7084387488397454164012) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 122057602818096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139544861982818492) (lf 8781641049076476379150) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1237127) (lf 3424553) (lf 8117450185926272122912) (lf 1237127)) (node (lf 99517145063587) (lf 1144050654123114616) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 2023475) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 87970057289736) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 792721505079378056) (lf 3514795) (lf 130854501072956) (lf 792721505079378056)) (node (lf 59927477723173) (lf 117657408553032) (lf 59927477723173) (lf 59927477723173)) (node (lf 15436792014) (lf 846775145766289422) (lf 15436792014) (lf 15436792014)) (node (lf 13503584176538450182222) (lf 6051225687487578062860) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 102815008792731) (lf 783709907374686232) (lf 1071986468585324652) (lf 102815008792731)) (node (lf 106114751733905) (lf 9298023790048298139676) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443482325) (lf 90167940087844) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 999883789201260558) (lf 2089207) (lf 2089207))) (node (node (lf 122606218043535) (lf 1116988374428614702) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622761) (lf 9150539918246993887276) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 1062957276212330564) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023611969) (lf 6936714446720102334490) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 8117414153830718210074) (lf 548883)) (node (lf 10625756967207516225564) (lf 1135009370007896122) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026805) (lf 1135039059573309492) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1062970466325332060) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 221195) (lf 3522871) (lf 11006509092) (lf 221195)) (node (lf 11745435815) (lf 1116979578671136798) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 122057804283912) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 9127460872) (lf 16712081637) (lf 16712081637))) (node (node (lf 954862087250788484) (lf 3359091) (lf 130857722298476) (lf 954862087250788484)) (node (lf 61026184060967) (lf 138554572406908) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053962173398220938) (lf 882803943590625306) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 1007733) (lf 720652914783420428) (lf 1007733) (lf 1007733))) (node (node (lf 10805813403) (lf 1144000076588236828) (lf 10805813403) (lf 10805813403)) (node (lf 93091568025198314593337380) (lf 1080958479172468766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150809) (lf 12617441340) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 738668412804562958) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 3358995) (lf 1071941382300352538) (lf 4630585349)) (node (lf 123708011454621) (lf 136348770959432) (lf 123708011454621) (lf 123708011454621)) (node (lf 33538661785629) (lf 131955757334600) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 76974940848136) (lf 15504023779) (lf 15504023779))) (node (node (lf 1171471) (lf 3195205) (lf 8781532974780047196196) (lf 1171471)) (node (lf 10920688686960707141640) (lf 1008900884195442732) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 96718788228421268288176160) (lf 16577036300) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 31338296188937) (lf 3391869) (lf 8781532987974186729532) (lf 31338296188937)) (node (lf 1071953480082833550) (lf 9371702679952213475356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 10738393120) (lf 14966972559) (lf 14966972559)) (node (lf 2056371) (lf 9396289548) (lf 2056371) (lf 2056371))) (node (node (lf 12684861581) (lf 837761898996252712) (lf 12684861581) (lf 12684861581)) (node (lf 516119) (lf 1080969474959999016) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 15838666860) (lf 6241869851) (lf 6241869851)) (node (lf 139105067180253) (lf 999902480899211278) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 130852622024736) (lf 1543577607)) (node (lf 1351717) (lf 1135030260728823904) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 1117024664016584800) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789637) (lf 8707502788712033533960) (lf 15369789637) (lf 15369789637))) (node (node (lf 97316511015053) (lf 3490133) (lf 107763951239216) (lf 97316511015053)) (node (lf 12416589993) (lf 102264245649466) (lf 12416589993) (lf 12416589993)) (node (lf 565315) (lf 1112519959240359948) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 5682236762817187397644) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805780617) (lf 105562781081664) (lf 1071964472044535876) (lf 10805780617)) (node (lf 132503030849709) (lf 9297942725255005323292) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327672045637) (lf 1062937480976498720) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 8781641047976964751372) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 1116987274916986924) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361316282518) (lf 9297996777246626889772) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 882808893070671932) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204578824383) (lf 122055321190414) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740061028098481635332) (lf 3408175) (lf 882793496485330976) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 774704907478728732) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 693629112828510216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400242012121219110) (lf 999887087333539848) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10109185075051814371347) (lf 3359079) (lf 14899773508) (lf 10109185075051814371347)) (node (lf 97318390243469) (lf 138548129792072) (lf 97318390243469) (lf 97318390243469)) (node (lf 126458200178822) (lf 990890333842407438) (lf 126458200178822) (lf 126458200178822)) (node (lf 13503584176538181550126) (lf 7231817308207136849932) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043618172539944263818) (lf 954846693215076376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084346957107568115856) (lf 1144000075715379228) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 2007253) (lf 990882085961695268) (lf 2007253) (lf 2007253)) (node (lf 1693423836756623476) (lf 87970459942926) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8191210140627843104918) (lf 963869285632622644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 1080987067414741036) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 120952453726259) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926620958785) (lf 999889287564787738) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 8117450182627737239578) (lf 1204357)) (node (lf 106113677910173) (lf 963875882702389312) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 1008911876090298432) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313249) (lf 135804451029084) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1155085) (lf 3473723) (lf 130852890460196) (lf 1155085)) (node (lf 15503515811) (lf 864783497096069160) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 1112519958971924488) (lf 17114325167) (lf 17114325167)) (node (lf 136355549855972) (lf 130851011411976) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2080579607) (lf 3539315) (lf 8117450194722365145136) (lf 2080579607)) (node (lf 61027123585039) (lf 1143997876692123672) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906611405) (lf 990890334647713818) (lf 15906611405) (lf 15906611405)) (node (lf 974947) (lf 738667310071709708) (lf 974947) (lf 974947))) (node (node (lf 10537361549) (lf 837756401438113822) (lf 10537361549) (lf 10537361549)) (node (lf 12685090997) (lf 1144001175227007006) (lf 12685090997) (lf 12685090997)) (node (lf 16711950549) (lf 1466448) (lf 16711950549) (lf 16711950549)) (node (lf 16846250171) (lf 9530114062) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 8117306070738196004896) (lf 9463472261)) (node (lf 123708011454609) (lf 131955623551060) (lf 123708011454609) (lf 123708011454609)) (node (lf 95509714830349899919687708) (lf 1144037459110920264) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15772442787) (lf 8117197971152999383048) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593105864873598986) (lf 3162443) (lf 1062939679261327396) (lf 9961593105864873598986)) (node (lf 92919941079177) (lf 1135001673762045996) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421857) (lf 1112496869495832588) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 1062924286098538504) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261038684137005064) (lf 3359103) (lf 8781641074365243818044) (lf 1261038684137005064)) (node (lf 1450033) (lf 8264916049926136627228) (lf 1450033) (lf 1450033)) (node (lf 184723389923400) (lf 846764694902824992) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389599349) (lf 792710508821479436) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615939724) (lf 1026913083346157608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 9298167911833444024360) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 1466496) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527037) (lf 999906878945787918) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9666265043505212620807) (lf 3178785) (lf 999895885037305888) (lf 9666265043505212620807)) (node (lf 29140078370853) (lf 1135032459752079460) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 9372063005305799114848) (lf 106115557073053) (lf 106115557073053)) (node (lf 125909316706469) (lf 6051225685288554807304) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 88520417976457) (lf 3424599) (lf 129754184122416) (lf 88520417976457)) (node (lf 1417261) (lf 131953878761530) (lf 1417261) (lf 1417261)) (node (lf 11953940559313576148996) (lf 720654009127665678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590573) (lf 6493893502061884063756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044376608787) (lf 126453502009446) (lf 130856782774352) (lf 17044376608787)) (node (lf 132504104607919) (lf 837755297430192156) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304900) (lf 11006828580) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 122055186972684) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282383) (lf 837765197531136046) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639541) (lf 9298023798844391161900) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 1112510066856788028) (lf 53332555767837) (lf 53332555767837)) (node (lf 1148555360443547838) (lf 6051252716781923729434) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9740205152083657170948) (lf 3178801) (lf 999920074293477408) (lf 9740205152083657170948)) (node (lf 6641602578041397330052) (lf 85771571232796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 9127223304) (lf 4362592287) (lf 4362592287)) (node (lf 1892579) (lf 90169080578056) (lf 1892579) (lf 1892579))) (node (node (lf 10403111059) (lf 3178861) (lf 14764703824) (lf 10403111059)) (node (lf 130304007577741) (lf 131955623592020) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 1062927585371848718) (lf 876635) (lf 876635)) (node (lf 140203773452463) (lf 8707556834106585333772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 131951597019160) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827497287824) (lf 1080981568782778396) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1540295949585891350) (lf 1062947929356861476) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2040053) (lf 8117288046444081840142) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 131953476067380) (lf 1318945) (lf 1318945)) (node (lf 11585104751533025091634) (lf 1144046258291195948) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 14898823219) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227907) (lf 103364428267546) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 129752707727386) (lf 90117)) (node (lf 53328528793625) (lf 954865384912748602) (lf 53328528793625) (lf 53328528793625)) (node (lf 138001528610971) (lf 1144009971320029230) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612375) (lf 135805524607056) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 756683911430455428) (lf 3391797) (lf 1071978767843180576) (lf 756683911430455428)) (node (lf 8412526040113757855876) (lf 1116978479159509020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228243487) (lf 74772159815688) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 999889286356828168) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295474329) (lf 3342701) (lf 14899970140) (lf 14295474329)) (node (lf 846773498580074636) (lf 1117015862554853472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679499) (lf 738675004706947098) (lf 1679499) (lf 1679499)) (node (lf 9372026984762097385646) (lf 6936696424625011425292) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51131384569883) (lf 954848892238331932) (lf 51131384569883) (lf 51131384569883)) (node (lf 417827) (lf 9298185919634883772444) (lf 417827) (lf 417827)) (node (lf 1827031) (lf 90168543830052) (lf 1827031) (lf 1827031)) (node (lf 8389615675) (lf 6493992582353198022670) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 3326221) (lf 999920073890824218) (lf 1204363)) (node (lf 123705863954577) (lf 131954281373760) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570860061) (lf 9150593972437638709312) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 14899216503) (lf 15101321377) (lf 15101321377))) (node (node (lf 95117487743109) (lf 3350935) (lf 7231970443788607258660) (lf 95117487743109)) (node (lf 1384489) (lf 783720902826508332) (lf 1384489) (lf 1384489)) (node (lf 35738221944865) (lf 738667308125552652) (lf 35738221944865) (lf 35738221944865)) (node (lf 136355549839528) (lf 8117414143935113560072) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 10671562903) (lf 3449251) (lf 122057602498608) (lf 10671562903)) (node (lf 105015240155279) (lf 6862945485923151052828) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747535) (lf 1071941381091909658) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 103363488743436) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 1026907585788018718) (lf 121508719730843) (lf 121508719730843)) (node (lf 9002857885867424759972) (lf 1080958479843557416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159665344664) (lf 14764925020) (lf 123159665344664) (lf 123159665344664)) (node (lf 70926889361469) (lf 9530507278) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 96767761055776) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 1135024763170685014) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557187757) (lf 1144050653250650184) (lf 106115557187757) (lf 106115557187757)) (node (lf 55531981545509) (lf 5682236760618164142088) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 6420178585566483398790) (lf 3211601) (lf 8781641061171104284708) (lf 6420178585566483398790)) (node (lf 101716705222821) (lf 131953073455150) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115288670369) (lf 122057804316684) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792429613) (lf 8781641045777941495816) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805780617) (lf 83572548526104) (lf 8781641078763290329156) (lf 10805780617)) (node (lf 1369121227842879528) (lf 9371720694350722990108) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933395) (lf 135800424103968) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 999906878811570188) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 1144006673658003496) (lf 17044242358287) (lf 17044242358287)) (node (lf 1466535) (lf 7084360466799689891884) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 990888683031461936) (lf 14967070875) (lf 14967070875)) (node (lf 1139548161054572732) (lf 1062927584633421838) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 8707709967489032486944) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 138554572365948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 135799215906830) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547813) (lf 8781343808202534502408) (lf 16443547813) (lf 16443547813))) (node (node (lf 720655664502898824) (lf 3342685) (lf 120958896275516) (lf 720655664502898824)) (node (lf 59927477755949) (lf 131954281414720) (lf 59927477755949) (lf 59927477755949)) (node (lf 125358554259588) (lf 16577052686) (lf 125358554259588) (lf 125358554259588)) (node (lf 9298226494919463764140) (lf 8781289767206029213708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590831888008332066826) (lf 711652313336627224) (lf 1071978771869712476) (lf 85232590831888008332066826)) (node (lf 106114751766673) (lf 9297996768450533867548) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 882803944261713956) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 6493947546356924235790) (lf 974951) (lf 974951))) (node (node (lf 105014032031887) (lf 131953072652299) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 1144008871808401452) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 1112510067393658948) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023841345) (lf 8707583863400931000346) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 999895884634652698) (lf 155655)) (node (lf 53330676293661) (lf 1035930178205564986) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126003273486450842) (lf 1080966177230372916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 8590909520) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1138699) (lf 3424567) (lf 96768029491236) (lf 1138699)) (node (lf 6912548903) (lf 837756401773658142) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 990890333439754248) (lf 12953575599) (lf 12953575599)) (node (lf 16712081639) (lf 96766150443016) (lf 16712081639) (lf 16712081639))) (node (node (lf 810733705035399300) (lf 3309935) (lf 15839510636) (lf 810733705035399300)) (node (lf 1062952877763625100) (lf 1117018061578109028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 792718200235491354) (lf 1925339) (lf 1925339)) (node (lf 16175194289) (lf 999887087601975308) (lf 16175194289) (lf 16175194289))) (node (node (lf 51131384569869) (lf 131951865454620) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466531) (lf 9298275991627431346204) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 12013928496) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 8117306060842591354894) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1089541) (lf 3260687) (lf 122056126496794) (lf 1089541)) (node (lf 123705863938201) (lf 123151745351691) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221912093) (lf 1135039060378615872) (lf 35738221912093) (lf 35738221912093)) (node (lf 6913040483) (lf 5239505895649074839560) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 8117450188125295378468) (lf 7527046280383705464964)) (node (lf 31338833158153) (lf 94567664255020) (lf 31338833158153) (lf 31338833158153)) (node (lf 96716463925156082222497824) (lf 9395658764) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255283307) (lf 882780299124572168) (lf 8255283307) (lf 8255283307))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 1062971569662165040) (lf 7895918115861830975622)) (node (lf 131404458745999) (lf 1080956280014962716) (lf 131404458745999) (lf 131404458745999)) (node (lf 1958095) (lf 806234503990509600) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 14899314700) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638221) (lf 1144001176099864606) (lf 103914654638221) (lf 103914654638221)) (node (lf 516147) (lf 7084360464600666636328) (lf 516147) (lf 516147)) (node (lf 136354475966616) (lf 2023646) (lf 136354475966616) (lf 136354475966616)) (node (lf 114852675792889672658288700) (lf 8781442890692871716878) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 120957017227296) (lf 13221798021)) (node (lf 15235063971) (lf 131956428857440) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 1135039061720793172) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426148) (lf 7231763262812585050120) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 8781713118765142343716) (lf 7600842271574514024582)) (node (lf 12416524453) (lf 131953476108340) (lf 12416524453) (lf 12416524453)) (node (lf 869299194305052832) (lf 1071933684510515212) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13429788191944845590572) (lf 122054918537224) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253513) (lf 94567664803884) (lf 122058945069124) (lf 1253513)) (node (lf 97318524526761) (lf 7895990175650529263644) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380739747986) (lf 122056529076256) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852433461) (lf 990868890010124300) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551816850382935736334) (lf 1008900883859898412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2023615) (lf 7822257251347178405932) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 1062946276330856496) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 990869991937769486) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3457321) (lf 999906880153747488) (lf 1368199)) (node (lf 99517413499043) (lf 1144052853146370172) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 135804450734131) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 6936696422425988169736) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 792721505079361672) (lf 3391845) (lf 12617515068) (lf 792721505079361672)) (node (lf 59926403915789) (lf 123154966773832) (lf 59926403915789) (lf 59926403915789)) (node (lf 14362984582) (lf 1112492471583473678) (lf 14362984582) (lf 14362984582)) (node (lf 13503584176538450182190) (lf 84671790792716) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 102815008776339) (lf 810731505138958360) (lf 129757271294060) (lf 102815008776339)) (node (lf 132504104607913) (lf 1026906483658915868) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810645) (lf 135800692539428) (lf 1810645) (lf 1810645)) (node (lf 2023655) (lf 8707556835206096961550) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592719) (lf 1135002772938129454) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622745) (lf 9298113870836938735660) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 1071964475467087940) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889590881) (lf 7231862351899992031258) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 999902481704517658) (lf 77978150488493595035746308)) (node (lf 10625756967207516225560) (lf 1144016569262653498) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026797) (lf 1080969476167958586) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1071977665580089436) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3359035) (lf 120957285662756) (lf 1155211)) (node (lf 11342766215) (lf 1134993977180651550) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 135804585312264) (lf 12819325087) (lf 12819325087)) (node (lf 16175112361) (lf 120955406614536) (lf 16175112361) (lf 16175112361))) (node (node (lf 954862087519223940) (lf 3391859) (lf 15838740588) (lf 954862087519223940)) (node (lf 61027123601455) (lf 139654084034686) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832738501) (lf 84667764465690) (lf 14832738501) (lf 14832738501)) (node (lf 958563) (lf 90169349013516) (lf 958563) (lf 958563))) (node (node (lf 88521223397517) (lf 756691608145297438) (lf 88521223397517) (lf 88521223397517)) (node (lf 11363716799950966136882) (lf 9150359766565317345310) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950551) (lf 13154803780) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 96766553096206) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483134469) (lf 3391763) (lf 90170691190816) (lf 2483134469)) (node (lf 106113677861009) (lf 138547794247752) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570745373) (lf 1035951066443415624) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 6936606350433440595976) (lf 15772459235) (lf 15772459235))) (node (node (lf 9961448981879698046982) (lf 3227973) (lf 882795695508586532) (lf 9961448981879698046982)) (node (lf 10920724715757726105608) (lf 1026915282704957484) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 96718788228421268019740704) (lf 1112485874379390988) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726115) (lf 8781532959386884407304) (lf 15906726115) (lf 15906726115))) (node (node (lf 1261038684137005078) (lf 3416479) (lf 882808889648119868) (lf 1261038684137005078)) (node (lf 1071961176731410574) (lf 6862963500321660567580) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 16577200160) (lf 16040714383) (lf 16040714383)) (node (lf 1859763) (lf 999895883695128588) (lf 1859763) (lf 1859763))) (node (node (lf 14832345229) (lf 864783496760524840) (lf 14832345229) (lf 14832345229)) (node (lf 319511) (lf 1144006672785145896) (lf 319511) (lf 319511)) (node (lf 6107586587) (lf 15972810803) (lf 6107586587) (lf 6107586587)) (node (lf 139105067180221) (lf 8707709957593427836942) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 10738466848) (lf 2617319431)) (node (lf 29139809902627) (lf 1144037459983581280) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138605) (lf 1135039062526099552) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789605) (lf 8781289765007005958152) (lf 15369789605) (lf 15369789605))) (node (node (lf 88520417992841) (lf 3539285) (lf 11811815472) (lf 88520417992841)) (node (lf 11879653513) (lf 954865385248292922) (lf 11879653513) (lf 11879653513)) (node (lf 1613893) (lf 98415686975500) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 5903597691702104670220) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12416458905) (lf 9664815176) (lf 122060555386960) (lf 12416458905)) (node (lf 106114751783081) (lf 9371729701549977747484) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879364) (lf 87969520574496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 990868892426141708) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326811) (lf 1135001673426501676) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543157) (lf 9371783753541599313964) (lf 4362543157) (lf 4362543157)) (node (lf 51133398294557) (lf 1112496872717058108) (lf 51133398294557) (lf 51133398294557)) (node (lf 140203773386943) (lf 8781713106670514438158) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205143286557491204) (lf 3440943) (lf 122056528756768) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 783712106733486108) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 806229004821676040) (lf 1564735) (lf 1564735)) (node (lf 1612353544697692198) (lf 8707583853505326350344) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1237139) (lf 3408231) (lf 129755526299716) (lf 1237139)) (node (lf 130304007577765) (lf 139647641436232) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 1112510063769780238) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735783) (lf 693631313797922828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043618171440365453450) (lf 963853892469833752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8855301943827497320616) (lf 8412670146501176623132) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804037) (lf 122056796954660) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 6493974567954688507918) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140627843104910) (lf 1008905281906409524) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416524441) (lf 9298167914032467279916) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 120958292295760) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 14167680482238152835136) (lf 8707601877799440515098) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 999906879751094298) (lf 1335429)) (node (lf 123705863954589) (lf 1008911878976176192) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064504349) (lf 131954280824896) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010214945) (lf 130856782774323) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1206980094170578948) (lf 3522875) (lf 11006902308) (lf 1206980094170578948)) (node (lf 11745419399) (lf 92368640999464) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 806222408020246540) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664420122792) (lf 9127854088) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5838675991) (lf 3252619) (lf 999906881227489328) (lf 5838675991)) (node (lf 11142112670088899641358) (lf 6420178592157042720796) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738445) (lf 122056125866010) (lf 14832738445) (lf 14832738445)) (node (lf 1007667) (lf 8117306059743079727116) (lf 1007667) (lf 1007667))) (node (node (lf 12684861595) (lf 864777999202385950) (lf 12684861595) (lf 12684861595)) (node (lf 12416622757) (lf 6862963506918730334248) (lf 12416622757) (lf 12416622757)) (node (lf 15101239449) (lf 974928) (lf 15101239449) (lf 15101239449)) (node (lf 9372081034554964132026) (lf 120955809267726) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122437) (lf 3408153) (lf 999889287967440928) (lf 1122437)) (node (lf 7084274890716363292816) (lf 1117009265149542484) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 95509714830349899919622172) (lf 1135032458745249864) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1053968771944571042) (lf 999876092217098248) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 87420906365063) (lf 3195211) (lf 1071946878650286116) (lf 87420906365063)) (node (lf 11342766245) (lf 1144008873016803372) (lf 11342766245) (lf 11342766245)) (node (lf 106115691323553) (lf 98415686582284) (lf 106115691323553) (lf 106115691323553)) (node (lf 1126030764565946594) (lf 1071931485487497224) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10805780631) (lf 3383707) (lf 1062971570467471420) (lf 10805780631)) (node (lf 26941189365801) (lf 8412490002516081475612) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 846764698862321696) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131109) (lf 7231970430594467725324) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 1035920282600914984) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 1117024660258488360) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 1048695) (lf 16846135515) (lf 16846135515)) (node (lf 139104664395965) (lf 8707745986390446866446) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597689991) (lf 3211553) (lf 8707655924293503942688) (lf 9597689991)) (node (lf 55528357437477) (lf 1144039659006836836) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 9372081019704308629600) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443613413) (lf 84671522357256) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316510998665) (lf 3490135) (lf 130853695766576) (lf 97316510998665)) (node (lf 33538393350181) (lf 1116994971833925690) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953940565910645915652) (lf 738668407637180430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368016167116) (lf 6936615359831718608908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 32437673631771) (lf 16107307147) (lf 14899216464) (lf 32437673631771)) (node (lf 132503030849681) (lf 7822257242551085383708) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287651155091524) (lf 792723697793630244) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16443416757) (lf 8781713105571002810380) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326799) (lf 864786795295408174) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 122058407641139) (lf 68725987057693) (lf 68725987057693)) (node (lf 1148553160883421374) (lf 87971265249306) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 84122371432581) (lf 3211569) (lf 8707854082677108604960) (lf 84122371432581)) (node (lf 8412526040113757855906) (lf 954848892573876252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523358271) (lf 12013600776) (lf 8523358271) (lf 8523358271)) (node (lf 1958119) (lf 6936714436824497684488) (lf 1958119) (lf 1958119))) (node (node (lf 14161240211) (lf 3195245) (lf 1818704) (lf 14161240211)) (node (lf 103915460010125) (lf 1135023663994601556) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063621130) (lf 1112518859862933518) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372026984762366017742) (lf 8781343810401557757964) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537319477275) (lf 1116976279800709144) (lf 33537319477275) (lf 33537319477275)) (node (lf 8855301943827363070096) (lf 8412724189696705167388) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1540295949585891350) (lf 1062939679999754276) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2039993) (lf 999887087736193038) (lf 2039993) (lf 2039993))) (node (node (lf 18144022470681) (lf 1116991672963498036) (lf 18144022470681) (lf 18144022470681)) (node (lf 94905178124558541550665754) (lf 9298276000423524368428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 14899634256) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3252619) (lf 107762474844186) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 130852219371546) (lf 155653)) (node (lf 53330676293663) (lf 963872584167505978) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 1080987067548958766) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 130853897093200) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 756688309476966532) (lf 3424565) (lf 122056529149984) (lf 756688309476966532)) (node (lf 1368103) (lf 1134992877669023772) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 98415418146824) (lf 8523341871) (lf 8523341871)) (node (lf 16175128805) (lf 8707601867903835865096) (lf 16175128805) (lf 16175128805))) (node (node (lf 12147957893) (lf 3162479) (lf 129757136912476) (lf 12147957893)) (node (lf 1062952877965025444) (lf 1135030261064368224) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 806234503587856410) (lf 1794255) (lf 1794255)) (node (lf 9372022478413690945710) (lf 7231844329804901122060) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477261) (lf 1008892087766876188) (lf 33537319477261) (lf 33537319477261)) (node (lf 417811) (lf 1117024659453181980) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 98417297588260) (lf 14967038103) (lf 14967038103)) (node (lf 8523833451) (lf 6936714440123032567822) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1335435) (lf 3162383) (lf 8707854079378573721626) (lf 1335435)) (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 9298167925027583557696) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304993) (lf 16577708160) (lf 15101304993) (lf 15101304993))) (node (node (lf 95118293082253) (lf 3375425) (lf 8117414159328276348964) (lf 95118293082253)) (node (lf 22542605918217) (lf 810742500590780460) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567473) (lf 806234502648332300) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 999902480496558088) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3473785) (lf 999920075367219248) (lf 10671546515)) (node (lf 131404458762415) (lf 7084306414808068325404) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465167) (lf 1071955127940530202) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 107761535320076) (lf 2056437) (lf 2056437))) (node (node (lf 10805813389) (lf 131951999672350) (lf 10805813389) (lf 10805813389)) (node (lf 466995) (lf 9297933724652820332584) (lf 466995) (lf 466995)) (node (lf 1117015867253227672) (lf 1818675) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68726792364093) (lf 8117360104038119899150) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 103364830920736) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 1144031962425442390) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139101174472891) (lf 1144052852273938504) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 5903597689503081414664) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7600770206283894702214) (lf 3244369) (lf 1062971568856858660) (lf 7600770206283894702214)) (node (lf 97318121808009) (lf 837768496401563700) (lf 97318121808009) (lf 97318121808009)) (node (lf 7121298999747529801888) (lf 122055186898956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1639378441399517284) (lf 990866693402886152) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 12416458905) (lf 85771571781660) (lf 990899678751719492) (lf 12416458905)) (node (lf 1369129474381430828) (lf 6862972507520915324956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 990879885126164512) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 8707745985290935238668) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870927) (lf 783720902490964012) (lf 34636696870927) (lf 34636696870927)) (node (lf 1466519) (lf 1080962878158569516) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 122057602261040) (lf 14698569883) (lf 14698569883)) (node (lf 1139548160517701820) (lf 999920073085517838) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 8781496943784004911136) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 139654083993726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 135800021213210) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369543845) (lf 693629117995892744) (lf 15369543845) (lf 15369543845))) (node (node (lf 792713258540826760) (lf 3318163) (lf 14899707964) (lf 792713258540826760)) (node (lf 59926672416781) (lf 1135012668878323776) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276964839556) (lf 1112485874513608718) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9298240007367613317292) (lf 639588121490604044) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85232590957989897477251082) (lf 756688309610414104) (lf 122060555681884) (lf 85232590957989897477251082)) (node (lf 132504104607917) (lf 9371783744745506291740) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 90165322604580) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 6936669404126758780942) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 131953073414190) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639513) (lf 7896161321232462676012) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 122058945486916) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023808609) (lf 90170288537626) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286727) (lf 3424519) (lf 8707655920994969059354) (lf 286727)) (node (lf 53330676293657) (lf 131953878720570) (lf 53330676293657) (lf 53330676293657)) (node (lf 1126004372998078618) (lf 1080969475765305396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 122060555386931) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 106507) (lf 3473719) (lf 103365099356196) (lf 106507)) (node (lf 6912598055) (lf 1008893187614048286) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 1112510063367127048) (lf 12953575583) (lf 12953575583)) (node (lf 16175128745) (lf 103363220307976) (lf 16175128745) (lf 16175128745))) (node (node (lf 954848893111255172) (lf 3342703) (lf 15973728366) (lf 954848893111255172)) (node (lf 8707709976289488437388) (lf 1135032460087623780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794187) (lf 846761396367941658) (lf 1794187) (lf 1794187)) (node (lf 16175177905) (lf 8707583855704349605900) (lf 16175177905) (lf 16175177905))) (node (node (lf 10478164998020239958042) (lf 1116978478823964700) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1466515) (lf 9372080982320913285148) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 12616958003) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 999889286759481358) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3293455) (lf 8781713113267584204826) (lf 872488965)) (node (lf 106113677893777) (lf 125353654517832) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311917) (lf 1144046259633373248) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 999906880422182948) (lf 7527046286980976582794)) (node (lf 31339370061833) (lf 954857688666898476) (lf 31339370061833) (lf 31339370061833)) (node (lf 96718788228421268288241712) (lf 12013633548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960547) (lf 8117450172732132589576) (lf 7449960547) (lf 7449960547))) (node (node (lf 1253401) (lf 3219847) (lf 1071978768916922416) (lf 1253401)) (node (lf 855780697969049742) (lf 9150341751067296202780) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695887) (lf 10737836064) (lf 1695887) (lf 1695887)) (node (lf 2056419) (lf 129751768203276) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682637) (lf 774711504212951080) (lf 121506840682637) (lf 121506840682637)) (node (lf 417831) (lf 8264952085320225423400) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 15838576691) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 7231970431693979353102) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1105927) (lf 3375389) (lf 14899478560) (lf 1105927)) (node (lf 15235080355) (lf 131956428505155) (lf 15235080355) (lf 15235080355)) (node (lf 103916399599773) (lf 1144046260975550548) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604253569890156580) (lf 8117206978352254140424) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 79724190736521) (lf 3391829) (lf 1071946879858491428) (lf 79724190736521)) (node (lf 11342749833) (lf 1135006071808557108) (lf 11342749833) (lf 11342749833)) (node (lf 869299194036617376) (lf 1071955127001006092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1639378441399468076) (lf 1062924287440945160) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1515673) (lf 95667176431662) (lf 8781713136357328388164) (lf 1515673)) (node (lf 106114751783085) (lf 8486285986010308657180) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 135804585508896) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 999920072951300108) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 1026915282369413164) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023591) (lf 1080966176693501996) (lf 2023591) (lf 2023591)) (node (lf 53332555817045) (lf 1062946277069520944) (lf 53332555817045) (lf 53332555817045)) (node (lf 14093889002893577470014) (lf 1062971567380463630) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1122313) (lf 3506473) (lf 8707745996286051516448) (lf 1122313)) (node (lf 125906229436579) (lf 1008889889079164952) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 806221308240166920) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074083391570215076) (lf 720650712538939400) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3457381) (lf 13153992772) (lf 1204243)) (node (lf 59927477723149) (lf 125353990062152) (lf 59927477723149) (lf 59927477723149)) (node (lf 15436726406) (lf 882803942785318926) (lf 15436726406) (lf 15436726406)) (node (lf 13503516619794991923246) (lf 6493947545257412608012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6862900449933387776138) (lf 837753102903230488) (lf 130856782921838) (lf 6862900449933387776138)) (node (lf 132503030800529) (lf 131951864905756) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443416773) (lf 990882084149420068) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 8781343811501069385742) (lf 2023639) (lf 2023639))) (node (node (lf 7010483411371519295630) (lf 837768496066019380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526441) (lf 9371900847131911159852) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 1112519962998456388) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889590849) (lf 738675006653104154) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 8707709964190497603610) (lf 1106053)) (node (lf 10625756967207516209176) (lf 105562444988480) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026781) (lf 1144016568389795898) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313297) (lf 120954869743667) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1171595) (lf 3391803) (lf 14899511332) (lf 1171595)) (node (lf 15503532199) (lf 774711504548495400) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 1062947927477813256) (lf 17114325179) (lf 17114325179)) (node (lf 16711983273) (lf 14899281928) (lf 16711983273) (lf 16711983273))) (node (node (lf 954862087519273092) (lf 3473779) (lf 15972958318) (lf 954862087519273092)) (node (lf 61026184060943) (lf 6346382606463792283672) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 98416626106394) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 6936714439023520940044) (lf 958547) (lf 958547))) (node (node (lf 103914654638235) (lf 774706006654812190) (lf 103914654638235) (lf 103914654638235)) (node (lf 11363716797751741530148) (lf 9297933719155262193694) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101255833) (lf 16577495108) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 103363622961166) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630618117) (lf 3473683) (lf 6493992592248802672672) (lf 4630618117)) (node (lf 123705863905425) (lf 139647305891912) (lf 123705863905425) (lf 123705863905425)) (node (lf 95507501207548606221221916) (lf 131956428505160) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789603) (lf 7231754255613330292744) (lf 15369789603) (lf 15369789603))) (node (node (lf 9961593097067773902854) (lf 3293509) (lf 990882084149657636) (lf 9961593097067773902854)) (node (lf 10920724719606218145800) (lf 131952939237420) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228420168508112928) (lf 846775145632071692) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16846266603) (lf 990866690986868744) (lf 16846266603) (lf 16846266603))) (node (node (lf 1261038683667218440) (lf 3441021) (lf 999920076172525628) (lf 1261038683667218440)) (node (lf 8781505959783715618958) (lf 774704902646890524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 792721498770374688) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 8707655913298387664908) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607389) (lf 954855489308098600) (lf 14832607389) (lf 14832607389)) (node (lf 93696104730989123072213014) (lf 8265096200508301541416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 15973376110) (lf 8255135771) (lf 8255135771)) (node (lf 139105067049149) (lf 8781496933888400261134) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 792721500716531744) (lf 1543626759)) (node (lf 55528088969251) (lf 131956697292900) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 1144046261780856928) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681093) (lf 639585922467348488) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 97316511015049) (lf 3359063) (lf 120958090969136) (lf 97316511015049)) (node (lf 12416524425) (lf 1008908580776837178) (lf 12416524425) (lf 12416524425)) (node (lf 55531042054213) (lf 693632411363393550) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057823917) (lf 6051171644292049518604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416393353) (lf 123154967126112) (lf 1062970465587003472) (lf 12416393353)) (node (lf 97318524493969) (lf 1080962877084827676) (lf 97318524493969) (lf 97318524493969)) (node (lf 1531274456545771588) (lf 11006271524) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16980549813) (lf 1062971567246245900) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357582479) (lf 1144008872681259052) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825639465) (lf 864785691287486508) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 990895278289027123) (lf 68725718605853) (lf 68725718605853)) (node (lf 1148555360443678942) (lf 1062927585975828494) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9740205152082650513412) (lf 3457327) (lf 1062937480238071840) (lf 9740205152082650513412)) (node (lf 125906229502117) (lf 837755302262030364) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 720650710592782344) (lf 4362592315) (lf 4362592315)) (node (lf 1612353545167495206) (lf 8781370829800298774536) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 1269907) (lf 3424615) (lf 130855037943876) (lf 1269907)) (node (lf 103915728511117) (lf 1008922874427998292) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 122057804333070) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 8117261023746805940236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539877081226) (lf 1008889888743620632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8855234388183685070992) (lf 1080980469271134236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443482325) (lf 122057804513316) (lf 16443482325) (lf 16443482325)) (node (lf 1693419988264583224) (lf 6936696425724523053070) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8191210140627843072142) (lf 1026919680415924276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9150449853405299277976) (lf 1117024660526923820) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 120954265763920) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162371) (lf 8781388854094412939290) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 8781532969282489057306) (lf 1138823)) (node (lf 88521357598865) (lf 1026926277485690944) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860085) (lf 1144019866924679232) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088905760) (lf 130856783339630) (lf 1585337444088905760) (lf 1585337444088905760))) (node (node (lf 1206988890263601156) (lf 3195197) (lf 792723699739787300) (lf 1206988890263601156)) (node (lf 15503581351) (lf 954855489643642920) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 1112467182681440268) (lf 1581121) (lf 1581121)) (node (lf 131956832239784) (lf 792708306576998408) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 2080563219) (lf 3375481) (lf 8707746005082144538672) (lf 2080563219)) (node (lf 11142328850567662002214) (lf 1080950782456741916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906480269) (lf 122057804431386) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 999889286625263628) (lf 811091) (lf 811091))) (node (node (lf 14832345243) (lf 954849991749959710) (lf 14832345243) (lf 14832345243)) (node (lf 12685058213) (lf 7084324435803647606824) (lf 12685058213) (lf 12685058213)) (node (lf 16711852185) (lf 2023504) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 14899331086) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 8707601881097975398432) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 1135023663659057236) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95509714816837451367415836) (lf 1144039658134208584) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 8707493781512778776584) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387271) (lf 3293515) (lf 90168544067620) (lf 96216999387271)) (node (lf 97318121824393) (lf 837765197866680366) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 990868890009886732) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 74775381278728) (lf 1941613) (lf 1941613))) (node (node (lf 1253527) (lf 3441023) (lf 990899676335702084) (lf 1253527)) (node (lf 35737416622125) (lf 1080958479038251036) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580936) (lf 1112492472791433248) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131093) (lf 8117414146134136815628) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 131952670761000) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515671) (lf 1144046258022760488) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 846773490995847216) (lf 14832853147) (lf 14832853147)) (node (lf 139104127525053) (lf 8781532962685419290638) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134560903) (lf 3277089) (lf 8781442900588476366880) (lf 10134560903)) (node (lf 55528894308389) (lf 131956831510630) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 1135043461646352504) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676933) (lf 6936669400828223897608) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773261) (lf 3178845) (lf 11812208688) (lf 97317584773261)) (node (lf 26941055082509) (lf 1135009370343440442) (lf 26941055082509) (lf 26941055082509)) (node (lf 125358554316997) (lf 806234502782550030) (lf 125358554316997) (lf 125358554316997)) (node (lf 9298240007368016167084) (lf 8117206980551277395980) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50029859676187) (lf 136349106659448) (lf 1071986461069115472) (lf 50029859676187)) (node (lf 106114751766697) (lf 8412553052910864777244) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804051) (lf 846766893926080548) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 1071933685718958092) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365609119) (lf 1008901983371526190) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543129) (lf 963864884029227052) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 1071960077420576828) (lf 68725718556701) (lf 68725718556701)) (node (lf 9408965512754617893054) (lf 6936696432321592819738) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92919001391241) (lf 3309873) (lf 8781641058972081029152) (lf 92919001391241)) (node (lf 8412490009117514285188) (lf 1008892088102420508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341807) (lf 16577003528) (lf 4228341807) (lf 4228341807)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147957907) (lf 3244397) (lf 15838576720) (lf 12147957907)) (node (lf 130304812884133) (lf 1026943870007279712) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695949) (lf 1071955127135223822) (lf 1695949) (lf 1695949)) (node (lf 9372026984762366017710) (lf 6051252709085342334988) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129505521691) (lf 1134990678310223896) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466419) (lf 1080987066340999196) (lf 1466419) (lf 1466419)) (node (lf 188024407908374) (lf 1112518861339328548) (lf 188024407908374) (lf 188024407908374)) (node (lf 2056315) (lf 8707583856803861233678) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749213) (lf 1135006071473012788) (lf 35736342749213) (lf 35736342749213)) (node (lf 105016045559963) (lf 9372080991117006307372) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 129749620490291) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326211) (lf 10335420442) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 10335813658) (lf 548869)) (node (lf 35736342732825) (lf 1008908580441292858) (lf 35736342732825) (lf 35736342732825)) (node (lf 1126004373065261234) (lf 1117024660661141550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 8590590003) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 756688309946753158) (lf 3359031) (lf 8781713116566119088160) (lf 756688309946753158)) (node (lf 2751782947) (lf 774706006990356510) (lf 2751782947) (lf 2751782947)) (node (lf 8523341855) (lf 74774777298952) (lf 8523341855) (lf 8523341855)) (node (lf 16711999717) (lf 8781388844198808289288) (lf 16711999717) (lf 16711999717))) (node (node (lf 14295670937) (lf 3211631) (lf 130856648556636) (lf 14295670937)) (node (lf 1062946280693858444) (lf 1144037460319125600) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 10335182874) (lf 1925327) (lf 1925327)) (node (lf 16175194349) (lf 720652911562194956) (lf 16175194349) (lf 16175194349))) (node (node (lf 51129505521677) (lf 1026906486276390940) (lf 51129505521677) (lf 51129505521677)) (node (lf 1482931) (lf 1135039057962696732) (lf 1482931) (lf 1482931)) (node (lf 1761431) (lf 90168544387108) (lf 1761431) (lf 1761431)) (node (lf 8523833435) (lf 7231862345302922264590) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1335443) (lf 3211535) (lf 1062971568185770010) (lf 1335443)) (node (lf 88521223381137) (lf 1135012668542779456) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977629) (lf 9371954901322555981888) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095008) (lf 129750962987116) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 999902482375606308) (lf 6346382602072256233604)) (node (lf 26940786663433) (lf 837764098355052588) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862567457) (lf 738667312688955404) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 8707709954294892953608) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 3506553) (lf 8707854091473201627184) (lf 10671546503)) (node (lf 131403519221903) (lf 7822176177757792567324) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 1112519960179884058) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 9395896332) (lf 2007219) (lf 2007219))) (node (node (lf 12684894365) (lf 1116979578335592478) (lf 12684894365) (lf 12684894365)) (node (lf 516153) (lf 9371720700947792756776) (lf 516153) (lf 516153)) (node (lf 136353804877976) (lf 1818803) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658419804) (lf 999895883829346318) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1351813) (lf 3195163) (lf 107762877497376) (lf 1351813)) (node (lf 1335331) (lf 1026943869671735392) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 8412724220483030745172) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 78074452492296) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7600842263877932630150) (lf 3293521) (lf 1071978768111616036) (lf 7600842263877932630150)) (node (lf 11879653541) (lf 864790094165835828) (lf 11879653541) (lf 11879653541)) (node (lf 869299194305118384) (lf 1062947927746248716) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1639370194860933164) (lf 1062971566977810440) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1319065) (lf 86871083409438) (lf 1062971571004342340) (lf 1319065)) (node (lf 1369129474381430824) (lf 7084333436405832597532) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698586323) (lf 1112510064977739808) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 8781532961585907662860) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850933027127318) (lf 810742500255236140) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1564839) (lf 9297969755648862617644) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 122057804611632) (lf 16846119067) (lf 16846119067)) (node (lf 9335178535360133824700) (lf 8707854072781503954958) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171591) (lf 3408169) (lf 882793493264105504) (lf 1171591)) (node (lf 88255274414894044227608580) (lf 1135043454868357240) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 135800423866400) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079493) (lf 6051252706886319079432) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 792721505079378060) (lf 3375457) (lf 129754989428796) (lf 792721505079378060)) (node (lf 33538124849165) (lf 1144019868133081152) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503908999) (lf 846754799298174990) (lf 15503908999) (lf 15503908999)) (node (lf 1957999) (lf 5903651734897633214476) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 774702708119928856) (lf 1071977666184069212) (lf 85232590957988797898440714)) (node (lf 132503030833297) (lf 1080969474154692636) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804037) (lf 98417297195044) (lf 14832804037) (lf 14832804037)) (node (lf 2040055) (lf 7231817309306648477710) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592731) (lf 131953072824366) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526453) (lf 8265096202707324796972) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 135804585803844) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023808577) (lf 6493992588950267789338) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548871) (lf 3490055) (lf 8781442897289941483546) (lf 548871)) (node (lf 10625756950164884652056) (lf 1116994971498381370) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1548349) (lf 1144013269854912564) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 122060556099676) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 122891) (lf 3506487) (lf 107763145932836) (lf 122891)) (node (lf 11342766243) (lf 131951999713310) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 122054917906440) (lf 17114341567) (lf 17114341567)) (node (lf 16711999657) (lf 107761266884616) (lf 16711999657) (lf 16711999657))) (node (node (lf 954862087519273106) (lf 3482023) (lf 1818752) (lf 954862087519273106)) (node (lf 1433647) (lf 136355549151352) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 846775146571595802) (lf 1925259) (lf 1925259)) (node (lf 132507124990128) (lf 8781370831999322030092) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10478164998020239958028) (lf 1134992877333479452) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1482805) (lf 7822194193255813709854) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 12617932860) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 8781388847497343172622) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 1062934183045595162) (lf 2483101701)) (node (lf 123705863938193) (lf 16107266120) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311901) (lf 1026937269984591944) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778806307) (lf 5903588682303826657288) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046286980775231620) (lf 3178821) (lf 8707745998485074772004) (lf 7527046286980775231620)) (node (lf 10920724719606218145828) (lf 963864887921655852) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96718788228421268288241696) (lf 9396215820) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255299691) (lf 999906878543134728) (lf 8255299691) (lf 8255299691))) (node (node (lf 18143619768329) (lf 3375485) (lf 8117450201319434911804) (lf 18143619768329)) (node (lf 1071961176731410598) (lf 9297915703657241051164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 12013797408) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 130851279847436) (lf 2056403) (lf 2056403))) (node (node (lf 121508719763613) (lf 783718703467708456) (lf 121508719763613) (lf 121508719763613)) (node (lf 417815) (lf 7084387486198430908456) (lf 417815) (lf 417815)) (node (lf 6241869907) (lf 15839158380) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792886373586534460) (lf 8117414147233648443406) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 129753110380576) (lf 1006706695)) (node (lf 1017911383462019235) (lf 1117015862219309152) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 9298185957018279116896) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676963) (lf 999877191728742408) (lf 15906676963) (lf 15906676963))) (node (node (lf 88520417992845) (lf 3473749) (lf 103365904662576) (lf 88520417992845)) (node (lf 101716705222793) (lf 864793392700719162) (lf 101716705222793) (lf 101716705222793)) (node (lf 869298094524989600) (lf 1071933685114978316) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 139104396091627) (lf 1071931486695702536) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715631349897) (lf 102264246198330) (lf 1062957272789778500) (lf 101715631349897)) (node (lf 97318524526737) (lf 9150368772665060474908) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995625029) (lf 1062937480237834272) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 8707854071681992327180) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615247) (lf 131952939196460) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023575) (lf 9150422824656682041388) (lf 2023575) (lf 2023575)) (node (lf 68725987057755) (lf 96765613596720) (lf 68725987057755) (lf 68725987057755)) (node (lf 140204578824415) (lf 1071978766635221006) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926082057) (lf 3359023) (lf 8781532972581023940640) (lf 40134926082057)) (node (lf 99517413531813) (lf 756690508969213980) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 806222407751811080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 8117288043145546956808) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 3506533) (lf 120959433146436) (lf 1812127763)) (node (lf 103915728511141) (lf 16107307080) (lf 103915728511141) (lf 103915728511141)) (node (lf 15436791942) (lf 98415820800014) (lf 15436791942) (lf 15436791942)) (node (lf 13503584176538449985582) (lf 6936669403027247153164) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043492070650799079562) (lf 864774700667502616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 132504104607889) (lf 1134992876326420508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745093) (lf 990890335318802468) (lf 1745093) (lf 1745093)) (node (lf 2039929) (lf 6051252710184853962766) (lf 2039929) (lf 2039929))) (node (node (lf 8191075032088930599054) (lf 864790093830291508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526425) (lf 9150548925446248644652) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 107764153057348) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889394241) (lf 8117306067439661121562) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 882790194729222170) (lf 1138821)) (node (lf 88521357631633) (lf 954868683447631936) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311931) (lf 1135039059975962682) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555735073) (lf 120958292590684) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1269899) (lf 3440955) (lf 129753378816036) (lf 1269899)) (node (lf 11745419427) (lf 837761899331797032) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 1071955126732570632) (lf 12819226783) (lf 12819226783)) (node (lf 16712081577) (lf 129751499767816) (lf 16712081577) (lf 16712081577))) (node (node (lf 1677910035) (lf 3506547) (lf 882802289357127728) (lf 1677910035)) (node (lf 61026049777679) (lf 1080958478769815576) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 990876586591281178) (lf 13758931085) (lf 13758931085)) (node (lf 958515) (lf 7231862344203410636812) (lf 958515) (lf 958515))) (node (node (lf 121506840682651) (lf 783713205909569566) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916265447589) (lf 9371720695450234617886) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 655411) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 107761669537806) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3490067) (lf 738678305187987488) (lf 4630814725)) (node (lf 123708011454617) (lf 1008922874092453972) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899919687724) (lf 1117015860944044104) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007331) (lf 630578719991365640) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105863866925062) (lf 3342661) (lf 122056797192228) (lf 9961593105863866925062)) (node (lf 10920724719606218129416) (lf 1116987275252531244) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115691421873) (lf 882803942651101196) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943843) (lf 122054918144008) (lf 16040943843) (lf 16040943843))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 8707854098070271393852) (lf 10330428900450345598984)) (node (lf 1071961176664227982) (lf 7822194192156302082076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 792721503333777440) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 8781442889593360089100) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730829) (lf 1008898684836642856) (lf 121508719730829) (lf 121508719730829)) (node (lf 1515699) (lf 9298113868637915480104) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 1048627) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527069) (lf 8117450176030667472910) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 8117360113933724549152) (lf 2617368583)) (node (lf 55528357404707) (lf 1117018061242564708) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472885) (lf 9298276029010826690656) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681061) (lf 5903651732698609958920) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 97317584773263) (lf 3408215) (lf 14899609648) (lf 97317584773263)) (node (lf 6789194545579406164104) (lf 1026922979286351930) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953868501719538221060) (lf 806229005224329230) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091565) (lf 78074720927756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 125353990381668) (lf 129757271130192) (lf 1269787)) (node (lf 106114751783057) (lf 9297969746852769595420) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531287651155091538) (lf 12013830180) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443547861) (lf 1071978766501003276) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326807) (lf 810743599766863918) (lf 122606352326807) (lf 122606352326807)) (node (lf 3825639449) (lf 1080969475228434476) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 990895284127760444) (lf 68725987057749) (lf 68725987057749)) (node (lf 1148555360443678910) (lf 1071934785230585870) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9740205152083657170950) (lf 3506479) (lf 1071944679627030560) (lf 9740205152083657170950)) (node (lf 125906229436549) (lf 864776900026302492) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 806234502379896840) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 720650715760164872) (lf 16040911075) (lf 16040911075))) (node (node (lf 1728659) (lf 3457383) (lf 13154385988) (lf 1728659)) (node (lf 130304812916909) (lf 1026937272937513044) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 1062927584633184270) (lf 876623) (lf 876623)) (node (lf 140203907735727) (lf 999883789067042828) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 1026904287253135384) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497320592) (lf 9298113862040845713436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 188024407908434) (lf 1062939679261089828) (lf 188024407908434) (lf 188024407908434)) (node (lf 1693423836756623416) (lf 7231844330904412749838) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8191210140077751713934) (lf 1035926879670681652) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 1135039059036438572) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 135804450734160) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3195139) (lf 96767358402586) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 990876586591518746) (lf 1204359)) (node (lf 106113677910169) (lf 1035933476740448320) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064438813) (lf 1080980471687053376) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321437) (lf 135805659758702) (lf 15101321437) (lf 15101321437))) (node (node (lf 1206988891270258698) (lf 3277117) (lf 8117360116132747804708) (lf 1206988891270258698)) (node (lf 15503515783) (lf 1026913083681701928) (lf 15503515783) (lf 15503515783)) (node (lf 35738356260913) (lf 806229005090111500) (lf 35738356260913) (lf 35738356260913)) (node (lf 136354878750888) (lf 999895883426693128) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5838725143) (lf 3408249) (lf 8781532981377116962864) (lf 5838725143)) (node (lf 97318524477583) (lf 6346436651858344083484) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097415308) (lf 135804585459738) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 8781388846397831544844) (lf 811059) (lf 811059))) (node (node (lf 103914386186381) (lf 963857191004717086) (lf 103914386186381) (lf 103914386186381)) (node (lf 16443220149) (lf 7822194198753371848744) (lf 16443220149) (lf 16443220149)) (node (lf 16711950489) (lf 14764703795) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492573) (lf 129751902421006) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 8781388857392947822624) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 1008923973604081750) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899516968988) (lf 136355548954696) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520133) (lf 8781280757807751200776) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 96217938927759) (lf 3342667) (lf 999920074561912868) (lf 96217938927759)) (node (lf 11879653543) (lf 864786795630952494) (lf 11879653543) (lf 11879653543)) (node (lf 106115557171361) (lf 990890333708189708) (lf 106115557171361) (lf 106115557171361)) (node (lf 68726792478821) (lf 999920072682864648) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88520954929289) (lf 3309953) (lf 999920076709396548) (lf 88520954929289)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 87966299349024) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 8781496932788888633356) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022421519) (lf 1116985075893731368) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023609) (lf 7084333445201925619756) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 96762392371248) (lf 14967070931) (lf 14967070931)) (node (lf 1139548161054703836) (lf 882783600880680974) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208302727) (lf 3326241) (lf 7231970441589584003104) (lf 11208302727)) (node (lf 55528894341157) (lf 1135033559263707238) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 1144050660901109880) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676901) (lf 8117261021547782684680) (lf 15906676901) (lf 15906676901))) (node (node (lf 97317584773257) (lf 3195229) (lf 107764756545596) (lf 97317584773257)) (node (lf 59926672416805) (lf 105562780532800) (lf 59926672416805) (lf 59926672416805)) (node (lf 116561924366468) (lf 9529876494) (lf 116561924366468) (lf 116561924366468)) (node (lf 8855504637150434525356) (lf 999877191997177868) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50029859659795) (lf 138548129915004) (lf 130850474541136) (lf 50029859659795)) (node (lf 97318390276241) (lf 1080966175619760156) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916741) (lf 846775147242684452) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 6051225688587089690638) (lf 991351) (lf 991351))) (node (node (lf 87421577519247) (lf 1026916381881040942) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120705081) (lf 1026915279751938092) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 1071960073394044988) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841401) (lf 7231844337501482516506) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 6198790635083801870468) (lf 3326257) (lf 990879887542419488) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 1026906486611935260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341791) (lf 846775145363636232) (lf 4228341791) (lf 4228341791)) (node (lf 1892519) (lf 738665111048454152) (lf 1892519) (lf 1892519))) (node (node (lf 14295474323) (lf 3260781) (lf 15972810832) (lf 14295474323)) (node (lf 130303739076749) (lf 1035951069262037088) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794253) (lf 1112519959374577678) (lf 1794253) (lf 1794253)) (node (lf 8855513644349823500462) (lf 87970325725196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537051025421) (lf 1143997877564981272) (lf 33537051025421) (lf 33537051025421)) (node (lf 434227) (lf 9298167905236374257692) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 1071955128611618852) (lf 14967038163) (lf 14967038163)) (node (lf 8523849851) (lf 8781370833098833657870) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793629) (lf 1144013270727770164) (lf 53328528793629) (lf 53328528793629)) (node (lf 138001528627387) (lf 1080962878292787246) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025097375) (lf 129754385449040) (lf 123710025097375) (lf 123710025097375)) (node (lf 3416479) (lf 120956614574106) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p35530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2702903d203240b27cc3f589fca4070f8c3af837f0e7e0964900c775072247fe8f1891ea3fb47ec52887ed143547ee3f587f1144d47e64e587eb13a547de24d81eca3eb008c00b81f38ad6044a0f7c1ef079207ca8e6c769239926fe24d89bea3e71e2c3e14807900e22aa8f8c36f01cd47be24784cca3db122420249bf812e025409489bea3d70f9c3ad8387004a005c22b83a30ad61f2436986d704f923de48788f6a3d3479409951e7926620ea488c80b12221c828f2c83b23c724cc44151e1877a0ee404b809503da188c0fb51df8f2e1f628eec80b110e0ed2434c92310d10cce012801d0fae1f6437b86f30b0a0cca8edc13323b30ed48c48838907b10ac09984ab107a248c45451d7812a024c31180e2a39b123c3c581210fb126ae04b8991135627545338a12a39711740dc4a6782b6107c7fc4a3b8e620f424f4c3e1056a04dc435890f107d04862868509012e0254012801d002e1824090821f03d925ee19083d08deb007400b867d82a2021233ac12b07a10cce15083d082731bd419c83330a1e142404a80930cea25ec373870b137a298437f870105121dec3bc86870cfa27a451d837914460f6c09c8a672396038a533ca550046005c533825d13f20e1c1d18147034e11840868a630b321fbc5254a6788ee0f6c1448a4f855e2194405886f063904e651789bd067202540498251055e21ac40191cb107e038c0fc814712f201bc09c4a3b86c6256a518c805108127a652a8503002e138451789bd004a00744e7837506e609f412d848f13d225e40428a6693d31d9c04a80930b3a08cc51c80e309aa05046b183d08ceb142400e89e90cea27924bdc6f5239a29844bd8a30937f18140fb497b8a1200744bd868509d925ee8eb89bf004a007400b869f14ae1dac26a8a3b12ba0d9c1b7827d13a2096c527808512f6299e0378e78949f289428685090b22166c5278a690fde299c3c587d50fae126c30451d78a12140c00e801709da1a1427091d914ae26fc012801723ad47661b3895ca3af09f44e8825b211d473637a8509003a19d48e651d587821cd24e3c9c704b609644fa49c7939a09744e351d3943a096c4e451d1870e0e8a8e6c9bd239a47442ce8a2f00de25e28e8c093012a01b44ad80e30a1a14242818017147228bc26f806f12f2165c2cf821d044e292c304898b0be617648a984f3227d473e41c8132a39b26f41448339003a005c8e7859f2399473e19c91cf0b2e16748e58a4b0a1a1424281809501263a4430a895b01c6087411386090be63afa8e7c9bd0512007400b91cd92f202141f082b510d6200c41f895b012a024c0718a5d83f204e237ac6f514b9472e00e80172393052c04251c7a11643641758f20a38b0bb486751c388fa47063c183f987020fe237ac0950126007400b91c10d16257407291bf010919d634584ec86670ccc33a8a5d0dea470600e850909d946fe04a8093237e039252ec0950126007400b8a5d010a020c8dfc15101cd297604a809312b303944ad467586661434284809501260c9438589bd14c21d9c33a806d145e01bc4bc895b0b2e167c1ab8a4b1446038c3f487ef043a299453186090f161f6237cc25b055d19d63858a2f0e1626f419c86e70df21a1c52e87630516256c1ab8a2307b60ad4432880b11e219d237cc70b003a005c34e86f914ca256404280830b3e0d5c52591bb8fd2288a4acca652376292c3f48958a3772954281801709c2166451c84d51d1d0cce28685090a06025400e8017066246fc199876b053a0cdc2458499092e47044de8a6114461a1c8dd84e114aa292c2cf85990b2602144bc8a390c2201bc26a8eaea3830d6c345895ca37f02541988a2f06b6254a4acca2306ae256a199c09506620ce41998959137a298452e828b0ece1d8c4ad835714460f6c8dd8a4b0b3e16642c9897914722904037811b0a7e0ad42bd8865237b24ec46a51bb8fde1fa45318a65093246e63c587d692b30d6c348895c86670ce434e835b06a20d644ac894905161d8c4ab895112960f6c12d82af10ca18ac40588f10ce50cc619883c7066546de31281470352091262fc24905412ebe2de816e975707440e681730712101c39483d08f931f2439287c4964b2c945d5841b175d31761c487910815133e1c484048997133c1dc84ca985330a462e87e318bd46d60d68045015146ce24787d8a36306948d7c093008202a28d6c58309d546ae04982ff0a3a010c05551a991fa22ce48d88b2a34f0f1c263457d8eca15f28d2c51b008206cc0545175808a45d28d1c093008a145c0554a6994d2293c3f48a24a3430bc40554875921e21d2090c123024218242868028a33f0254063519d80660b7404e919b868621ee40d892d10f50fce04a80c5018e020c0408129092e0fcc14a47fb813a20743fd88b309b1466640f88e1921223828cbc4d10c8e00dc26c51958286042a8c9c8b510c723944315191862a02da8c7c5c30a2146363d286ca813b023404e40b7811e02da8c5c3b51102462649d8886a30f122c19b51858042460e33d84eca3030b34041517989361e2c8bc517f903245f64958824827f04fc1e84845925621121d8c90111ca20821d4c3a9076212ba8bdc53f0af145e63b486010fb10a563b5829507a145de29980caa2eb145c270517388f20814259517185a20afc1e8516f8c5619c23b8c75f0ee1) (ReplayFast.packedGroup 6 0x266e04a835124551bd604a809306ce039c37a80e4928727243f689d28f8b1dbc04a80930f8a250c4e7894b047247c24a1c48f0ede250c4cd895b0ede123c4a1899b249e25324cdc095012608e44cd91f113c9266e04a8357099a0eec19649438ede04e44a1899b04720254049801d002e0214070836f137a1dbc11c80950126007400b808501c2475c1b78a2f00de3a524cdc48f12ce0f943af895f129e1ce4210878308fa0fe4440889292d7025c04a860103dd19d63b48023003a1f5c3ec8333248e180433a4967812e0e243cb840c92871f14247876f12f2493c4b4899b12ce259419d896b06de250a4d6ceff1e5205f4775496b92ce259404b8095004a005c26683e723c209e44b5896304b23e0c81a81bd1fcd1f1601180170f8a114c22c810a933708e44a14975876a221c440c80b123a1dd23e2c48f12ea1f144de8365110125d616c8979243e220636a83e7098d1f1609c848f12ea1dbc44083e70992131c1b287c4930b046c08c899e91031b544f282891102046c08c8a41137e26924bac095069a0cb41dd84c68dab024c1b286d5061122061f191ed0ebe28341c0847d076a221c405888114c627e439c841d07251f1611c895a8dab024c012801706ca1b5413f83028edf04e40498025002e266c4c2876f136e25d44e583e3132228fc3e291fd13ee123c927836513ba0a244d683090606131c36a83e704fd26b6528873923fa1d7c207845308864814503837f08fa462c1c947c59396264401180170f16292c36b87c5242a484c0854991a4a6294c9168a1114951dbe4c2899b02721fac3f28991135a1dbc91d925113aa116c90e49ad938226b44de8a1188b61b5c3e4476f9322123c09c87eb130a1d7c04b83e30ede274c4fb897d06ca493c4f582892486495492d81351072202c44383b508fa28441c484430809496e04b837d06fe0e049028a1108a6101292ac095012601b4072895ea487046c08c8a43137e26a23b7c991130a266c3b789cf08b6490a3b7c991091e1da43c587d7133604e43b792550b4a49663a992578e0e1efa92ac991091e1da43c587d7130a266c04a8093003a005c92b92550ea61f0c3df808508b61c24072894aa4af123c3b4838707ce0cca92ac023002e0442922c7070f91264609c87f10fca26144cd8023002e47f44e48a2314521b5c3c587c508ca48540854985827226449168985246f28a43f88a52930b04e44c891fd13361e2c90d89b712ea286c525834107c61d7c91f89f30eaa1f0c3df840f0896118c3698a07130a291c23a82070e7648da490c923124148fe2129202a43704e48fe82d9012e1fc451189b3243627bc901840f08323174500521b87c61e2c3b4875f0a1a14241c387550f7e1af436991d3143a1cec3ba891f0ffe23ac32586290c561cd450f86f30fae1f54903c49b0afe18224c8c99b0272486c9229253240e1fac4c8845507ce48fc4c7520782724914904899b2436103c903925308aa0f9c91f8984947f046c08c8a3f137e2682929d25114a61f7c52852518fd61f94535523f93ee482404b8093247e1fac4be8209249e27ac92684c120963f6c0c08efea49f02541ac922aa47f123c04a923f0982493491589dca49b025c049833b21aa3fdc0c08f20a48f009400e86f30dee0a8291fd23f099927de52587eb14c52646904921b081e481a47ac9850fca2642389d2030dce0f8c3af89f90de61bdc4fb89d705160cec23e831d10de21cc4058801123a23d43ba87130ce1491600b80230272266c90d923d88ba48a622b810aa437486c3f587e52452270492189c2a4530b6490d87eb0fca48f48f692451422284c2479228a48b0b6490d87eb0fca48f40128017248a49242479229131e107c92584c707ce09e49028259248d492e1b7895ea48f025c0499246a4531da43e4878b2451492616c80970126009400b899114d6107c3e486d304fa296c12d9247a14a3fa40c08f14a48b025c04981b9045a25840498097037208b44af92438046005c3c587c30ea649063aa8110a47b143c2818a6514c61f243c592358dbe1d443e1521ba43648d48f68a07012e261420f8a4b247e48f41f384c7091a26840ad8ff8a47b008c00b810aa4374904265499b82721dbc28685030046005c2b585f30be216940da81a902221d5490d899b09960f9c264848f247a4906525923f86de255291ec7e514ca489e1b7896093370b640128017245a489c3f88a23136625bc514878b137e1f044cd86d3040609f48e99032a44f48b416c8025002e26dc4ba8a1b14a61e2c4df8a4b0f822684369820104fa291c12d9032a437140c28685f10eaa489c91692391396294c3c5921b1495489e26583e70992123c91d9227139548ee3f28a6506ca275291cc093004a005c3f891fb13921d543a887b704fe0c2a909c45d08ca484a91bc4ab115220044908774a46b08b44aa5233826e48c65188926a45f1064901522d8fca1f9c50d522b8dee0cc28f6c097071247b2914c7070fad489e1b18954a44b0ad43ba922390d6243c492521d8126299491089d4a3f748748fd52218dae0c2290fc96706ca25e290ec7e50fe228a44e48a230f16486e36b87c0a4331b4c3e052178ffe247c3ba521588ae1184909c9c90fe2272a908c65304f9483e0ad8fdaa41b480c4f9520b881e143428185f723fa11648fc920908aa481a904c9b70fd6)) (q (ReplayFast.packedGroup 6 0x1cf439f8a37020e27ca440c1470519210615783b52312219241ec33f068227744cd89ca90170254142828b0512292450f89dc900b48b491b47d385b248ec4c842a1851a051c1468139056e201409e91fd13ee494c2478967249e1da490483e307de1d7c012801d0992133419c836506de47e42378387020e0f443e9828505421a143ba8925100621ac157825b12ad20164028139056e47f41469209012e024c11481b9081e115422c9205240647e2199c7690a1a142439287270fb20ccc304480582720adc8fe9253091e0a341f7850d0a0617dc114920b09911f4e39c873d14791f1624a8966872714fc90b837f012e024c44188cd0726155c20785cb03711dbe1bf83928ce31da43c587d48af7047c3af873d0a7e155c465880b11aa15ea2fec93311990ade14685950a120074275428d82720a3415b86710ede008c00b85fd138629ac3f68739145229943e287d3021a08c422a922709951f4e1f2875f0b1a28d4522806f02361dd491881348f8b025c0498023002e042c08889ff0bd608c40dc840f08b21bde90189d48bfb04e414682b70ce21dbc04b80930046005c3f387df14c6289c4e085fd13fa042c08885eb046206e420784592406274a2fec023002e17f4086823108aa492c26545fd93820f943af858d146617f4521467192fa1f7c4bf42b78ede008c00b82b70de619c44bc810b23d60432338c76f056e1bcc01180170ce2042a379c5ed04621f12338c6f3056e1dbc01180170ce208c411c810d23d628bc03789488ce31bcc15b876f0046005c3e9810d0a9a47ac338806f145d1bce09c83e5056e1dbc01180170de629743e9810b021a04d422b83e70b1a132424689848deb184431346f382720f943af8841100a249c379873d0ee91bce15b876f0de61bd437b87d38bda1f1237bc023002e043237ac6f302720adc3b785e90f8a163437b86f48f8b025c04991ca8deb210440289271072202c46a83e50ebe29043ba811b0de91bde011801723d6042a338c2b70ede025c0498023002e26d42f489bd0ce247ac0dc810a8de71dbc15b822502721bcc51c8841100a249c41c880b11aa0f943af858d130a1dd438a857914811bce4208805124e20e440588d507ca1d7c3ba822504621d7c01180170e2a1cfc086858d23d626142bc89f0856f1dbc15b81390ebe1bdc4b789b307ca1bcc0118017021a08bc4a846f78ede0a3409c8023002e1f9c1ef89c312fe1bdc086822f12c11bde3af858d0f890ade146876f02721d7c15b871d0b1a1bdc3f383df138625fc3e2ca350bfa291237bc96f0dee26ca38ec0970126008c00b810d0222118c0dc46f787ca1d7c379c58d142a28642fec06f023604d441c88411016201446a89270f890ade01180170bf90a363b78023002e0adc2fe828c8ce3008c00b923c851b04e43b782b7051a19c431180950126007400b895b010a038a338c78b0ed246cc3ec8473092a126c24c89a5137a25e408c83e50ce21d443e187bf0db20dcc37989e5067e435a379c40f13b6272492692031302118c4f746718ebe28344f28a5507020a2439d8974851b1e2c3b48023002e0a3431286230faa496433846758da61f22338d24124ad0a363c58097003a005c4b58675051a1cdc39d873d0e7e19c43e187bf0da628744dc89a312ee27d41008463089602145168987141201bc0ad8e568ce325ac3c58769012e187c2f685e90fb2285c4b8899d13061254100920f14050a360118017051a17f62f685e902190a3633a896b0f161da43af828d08e6125424c86f70faa17f43388965136626c44d7899307ca26141c082011102214444381c9076a0c5c82846718f161da414686f70faa17f424c849508e619d44b5875f07c619c43ba891d1016221c379896312d225cc144811f07691bce3c587690faa17f44b589850de51bde3e986268de70f8c24c847312d61d7c04a80930eea2474493880b100a221c42083b50512276c4cb8201026e01b4071894c8ce30e04500896d13320804696428d8cea25ac3c587690ebe259c3eb87d90dce1bcc37b85fd107a0f944c2828d0ce20dfc1c089a9140227644cc8755067e08043df87091a690a364d989b1135e264c4dd838108ea080414691da8ceb25ac3c587690ebe0254049848f2366493c4b387d70c3e17f437386f3107a0f944c289430cea26c44d789bb070211f414683b511162004439831d0672039c4a446758ed246cc2fe924f091e259c3eb86f3107a26141f286e70ce20df41bf867507ce26a2338c75f0ce22784505828908fa25d2338c75f05161dd448e880b110e235447883b50ce21c742bc8a0508fe267a4d4c75f13ae27b4144847d070225d24afc93b1239250e39b873b0e7e1f0c3df84570da627d241ec75f12ca258c4b4896d12e60f8c144847d0702047c1da8887111e202c402891d11b61f163ba86f58e2a15e215bc7c502720adc53187ed14450ade3b78139012a024c37a8943056e27044be9243144e0f8c1a089a913d201b492a895f06b6038c4f5822f08ee20f44c749e9947e490c4f449a983f208044b589a8947f0254142828b0512297c4f58a1f8de6126419b42b7827202543f68739136625bc50f82b706720cec91589da943f01bc50a42b787c61d7c3ba8925100621ac51f82b70516474c3428a1e947f0f8c3af92248deb04e437a895f0fda2542508c90f10d5) (q (ReplayFast.packedGroup 6 0x60472b4023820604e43798a23045616643a9859b0bd21634530897914820f943f3811b14ca1e2c8bc87c3134a103c100802308c627e439f822680471d4c2f4878b0f7e1f0c3b4859b0a1e140c01180170ac2202c085422b8206025c04a8023002e28e411585cb0c4a187c2f681ef134a04342cf859514c215ec520422b8ffe04e408186f31446143c2818023002e0e4c11581a702221f241c383e90eaa0e8c13782710dbd0e4e51c8097012606e438e84630b3e16544fc8a6114820f4c3a5875f07251ffe09c81030de6288c287850d0a06008c00b810d0226167c2ca83870eaa29842a587e714ca1da43c587c30f7e1cd4230864f0dbd1bce01180170de620f443588810ffe08dc08647ff8f920fb428785030046005c26483c102261d543ff48818c4a132c1b4895a90d71bcc011801708ae044a41ec6f30046005c2cd92290b3617a43a986f30a1e140c01180170f861f24398810b0fff0fb43ff83a304de1b7a3ffc75107da0e1c22b827107451dbe3ff88830edd202e23086df070e201632787348e27047c8bd4675a3fe1dba113d1e90edd040e15081030cea142409c82a102061c4c3b3874d0d1e143c01286950c76025411386ff09320a44196835512b5040e081845708ba0a8409c895b0046005c1b491bf02151f4e0a88080856f0dfc39f82b68def160c304445b82a208fa199c55d0e690ade3af83d924010a8600e850902721a3427642598046005c0a3810a844f1e2c3eb91d50f1614342848671240e1f5a081c139044e1a5c081875504b21e2c37b87c3051b15ac2d54259844e040c09c838707d21d541d1826f012e317412c836b0996131c0a3848d051a04242d5428d8a121434306809713560a8414688f50fca272c53389a08543283c3f28a06851b025c4e889a7131a107c15b42278272040c1c383e90eaa0a841d14103812e317409c850f0a1a14242818095004a008c00b8103044e1a5c34a84df06660a8452589f9141a28e45178a5508b6135414689cf0832097c85143338e9a1d9c34786970f161f04199854b0afe1f6433886d389321bfa146c09306ba0a8418142278272089c38983ed004a005c530880b091e131c1ae828d0da60a02389ca4b14c21fc4511428d844e025c62e828d0da704e42878509149629843f8880b14461da43c583ed091e1f5c26383530d121bfa146c9f9141a295441e89ce844f025c62e8139004a005c146878b0da6089c1b087130502201443587f1140e27cc52387d3139521ae00b8025050228044f78a1d139220f612f84192119201600b80250502283c4fd8a2514ae27443e9c41104be4232389c7512431089e09c81030e26009400b8227078e1f4c1dc82d70d260a023e9c0932441089e146878b0ed2040c28685030fae089c2f99244844f0a3409c86d302061c4c40285ab044e1f4a402c095012603843e9c95d12aa1fc44a847138046005c0a581108da70fb4247836b098d0a36081813904b20dac2658713045216aa12cc80514d1040e09c80970126009400e80170ea609642f787c30f9206e43c581030fa60a3440283ed045a202c36986d706d60a0426383c701020b5a405ca4b0fca29923e9c1390a1e140c04986970d2a1b7c150830306ba19d6525845ba3762992150c09501260b341638958851b025c62e850d0a12009400b8a0f13f629a410c8a610c1a1b4c36b8a5713a20a0412f8419214d09663a9828d04b20a82199c7690d2e1a3c34a863b0dbe1cd41e083c30fae1bfc1a5832c8543008c00b82a114d2167408542b782b6404a150c1390046005c085859d028e132c1b58a60851b1d4c04b8c5d0272143428480950046005c146810b23ea16440a391cd0c0e132c3e981ef06d626ac3f28a4a851b201412cc78b23ea1f0a09cc09702721d7c14682b70542220433a87f1066620144d9878b07c6116c62e8a010dee27bc39f8775123e1ffc441825913021c4c20d8753240647ea12cc73f0fe2025c62e8a01070226cc1f18093037248e412c83948e27008c00b81128def143428187550f86040408385f288b70a8409c82b70666201433a87f11366288c286850308b627bc231921524361b562b585f288b7103c1f1875f01260dfc39f92030eea272448f86d70ffe220c1c88251060e0d9c4a84333827219d43f2888105420a341f78333137a29943b4848f0f16259c3eb84c9141a103c22d84570e26273a199c1390cea1f9444082a10f3a0adc146850d0a06025c19989c30daa47ac22b810118ba132c2f98a13249248ea36ac7e513861b544ff840f08b61bda401c75f0e7a45ec3ba895f11a90cce1f7848f06661174264433387de14342818769239a123c3c58591137e1f5c26683330be61c243df46d5812e31743f28025002e0fbc26584c9091e270c53289ff142648ec36a841904b209e4846467585420adc09c8803149620f415b8139051a0a8444089b71006202c52583ef0a1a140c0128017070e1d548f584570202132c1d185f30fa619d413e483d936e27cc41e91ed0daa281c91789ca907b103c22d92031395202e1f7848f0992103c22d8457241a272a401c139056e26dc1f182a1051a1d7c049880514361e2c525880b107a221c3ba8925100621ac157825111e227cc91f89cb0dae0c1c1b3895491e309442868503070e1d541f583a30202041c90a85f304b61efc3698a46910f) (ReplayFast.packedGroup 6 0xe561bf83948167023c05940b5811e02d204dc08d0135027e046809e8143023405048e98322272a456c38913c1228e2959182913722b444d4843915a210a41ac92310692036491880c8ffb228c3fe484b9146212a417c8a3105d13ee49684fa802724b40094861925a2182407c8e9101d1fde47487f691b723a446d48d191d22342476c90f11d923ae4998912901324cc40448e5926624c245ec93311d522564998894909f24cc42740f1927603c202cc93b00b121be49d886e90a324ec42848bb91ca24fa450c8e511411fe648d87f8911324ac44447f592561fd245cc92b12091c8648c8720911f245c390488d922a1c8227dc8bb09f5222e45e84fa911322e427d43b5911e0ed241bc88d076920d644583b4906322241da40f1906203c2419c83501e1203e41b80f0901320cc078405990120162406c80d00b11fde407805880271fdc00947fd8ffa004a3fcc7f900251fd63fa8012a30b064c05484ff02dd259e0498966a2f71da48dc4baf812e2eba0b8c09702e105b604b816c82e7025c0b94175812e05d2061c095018545de04a91768197025406547d58ed21f52206c3890819102e1c4840a8fbb1da43ee47d78ed21f5a0b7c09702dd02b604980ac815f024c05740a78126029a3edc7690fb5093e1c5824ea2f314ac8c240c9812a0322062c095018902ae04980aa8153024c05443298a660ca28b7c093234944ce0a1803b0101429e1e881450736042a846c7ff10254186163827ca06b14ac2884a4b8b76292a809c6210def14a437b49cb812a272a063c0d7012a18948db81470ad6130c11e896d00ca0c7c063901189fa14142f94fe7863e0f42485c8e512153f8632886610e693f762b384e494cf050c5334fcb89863762044c0df01113cf6023827c9dcf00d417586470ff5376602e8dd89caf12ec192837894c703645314dd980be0f42533ca67021929ae4d5807307c22102534c513012603748da4a67803e01fa532d1a90d8d298e049851b035a00e405448179146205a530c2eb211902260a882d3010f021c00a80888ea31d443e04a5f8a26159c02584de85070b2c1e8427b8506006c13d4329812a019419480c694bb0fa40854a5383be0f42525c5b90e69292616a83d091230ed44568890908f24b44234a45804e0442521c9210ee11d363a687c0948300f41668282947f144c01f8776947328e47818eef02fa3cf251cca3902f2061c8084a39a0c206047ee4a359026206e496881a9467375c6ec83d0945f0b948734a2d8a9a16aa514c04b09c1289e897879f2265270604b89c0944b0fb41224a2394463d340c18ef6944705fc0c590229397073c4e54a1f8f2a101250dc87b068928661848bf6942f016c50ac03b00fd10261c484930811284e509818502f6062477a4a139426062c0c18ee694273c240bf8fe093b713dc27a87a513b5283e30c85e2941b0e242044a0b8f421e947e54a0787760cba502c4a30689280e332827e90ff228c43f4a018a8a1cd236ac61f0da9276e4ed86c89227244c39049ff8082066407a811293fb008413e485791d2215a4fdc30f0376275a4fcc8df118523ee47d892d118501e62a685f880ef01e4000807693ef217410a48d992462362203c389080d27ce02d80cd233d24e62db893890bf228c42f49f18a2227be35c86b70e69275e04a89d693db128c10849eb807e13824f4c39b07a123368f388cc93cb04b408649e18f22101a44ec92d1139099e088838f04cd27761f684c6921312741a2489f9212227a411c8a310452176484885c91bf24b446f49db91fe23842f149d98b6e18324ebc0c90196275602d80ea93a7024c02d80cd0189274628b80450cca13824e7c097139703d45d749c9812a016c06980c4938700b44dd49c181ea170c0b749bf805a02724dec87d118d26ee27b8998936f1db43b48610936b1db43b486069367140427e867b0e161bfa4d8c2c9010926be0d78244935700b403a4849921221224d4c03f0109269e03084ec93430cb4382499f8cf61bea4cec29d065d26664bf809c932f051c4c9c56f021926461778370930b1e944c2498d828e15bc07a804902192616176818b0d920ec404f4981871a0e2c014497f87621b224bec2a904c125e63ce86c890fb239443e471d806a1c724bbc97305820f424b9c2d5029202124b8c04912df144c3bb496d83aa07641e8496b851645ba4b4c6170a792406472890092cf145c057460f8096138a305c60f0a0a182a4b2c5070a1618223ecc769092a477a202c7690fb10e8e1c4844707461014023826b12c703d40144961807e138a458c3891161257e0a3823e92bb01cc412c825125620424acc14704892546780818120ad25362868503129315ac2fc4943877a0ee40fb49398c4217da45fc8bf09f524de3ff88c291eb00d404e853711e3208c45188c891ab18942fb48b189261012455c04f013a207403a881592362052449c095012607e40734887925a23ea090c50d0a1204842478606910b16543084883830e40221fdc38102b60fea440c38107f521ae0738950907b0ef41dc81ec901724ec49c43c987921332401c22d09952006379809c8fff24b445847778ace137a3a5c84510311c7604d84d70de7208c45188b68bdb22ac45689368af7052c04043939276224a150c75f0eed08ae08f880280470a840114227910a0fe440088968207)))) (q (q (ReplayFast.packedGroup 6 0x14c40ed80c4a64b19942725323a4162302990c617037a149498d8536a63f20bc464531d81ba46c298dc8c122fa468298cc1bd01694c5e30b8536a62b205c4645313901220c2988c8f101354c3e016930d8d8e4c2e1d8809ca61323c404e49b18b6213ea43cd17d10f118de094802902e618dc14c8493049e0f440a489b0a60f007c04253058b8607d2981c0db242d4c063ff84d6938307944e040c18a0a03048dc51fd808a47f2975c75925d5474e07983d09117474c44552ff801a01d297ec0d1242d4abe18792aea5f71e743714a0d8f2228328c9c56f0221098e8c98262a5f30a8c1ba52f78082145c90e52f59202222a979c5c10a214bc601b864709b54bbe29380b4a5db161c27549e58062135c039854d13c91b562db81b30da947f607a89ff23fa259a975c27523a1274e4e9849713e54ba618a80b8a50b05cc942816ea5cf0b3413f43f38a5a018427683f309d54b96030890ea5c7018445151918a4e4642970c3d90ee54b7e43482b4a5bb005448752db8bee17cc3a9878d0e691e5e033890e892b1e5c24a87d6a5b3124c0b952d781b64b5617c80aaa5a706ec10752d18caa199c39a52cf837602e2966c6ed105b242c41652cb8532199412752c9837a46823bbc0450a2e1dda963c2990c6e093a50bc647257d0af602d80d51fce0af450b52c58c3e17c2961c1bb23714b0641180a0942f052450b52bf8d4e1b1a524c12d010905561608a48828305540a083d09fcf03147f3919ea57b171c2488406a577158c9384fe7892e3f9a95cc1bb0c214ade0ce92b581ea05ca959c51102e61e6420352b19026206c8da52af8376032a133c12d00de099a956c4df09c2194491552ab84da00a2529c6650c1d23460a6824907a1223e031806507a116d60f18a528b6716cc2da855711a2223a2bcc53f0af2155c2fe88d6a553145490f52a78e9e1dec8e852a5927e1842951c0492543145490e48498b6206f44248162a53f0b4c073529d8292376294dc02104fd4a660a6813d07a14a5e0dd80b4a39300ec8e449cb833a272a94ac06b07a14a4e07a929180764a3e2b5814b02194a362bf854aa51702d48bf809aa51314643db85750bf1463e3588097231d4a1e2fc8173250b124c4565257a4ae1cd2941c04f00e54a06379809aa4ff19ec34e527d8a3a0bfc02180aea06b1ac481a527b8a3a037417c80aca4f319fc277527785ba027290ac03d242909a604b80f5021609a40144977837625da93ac10b0eb604324e4c1db0a6227228d9c533236549ce04e86f38de61362938c6b524df1acc39a526d821604343ad91d0a4d70454130526994961cd435a8510a4cf0254299924f8e0e1ac432f924ea4cb18f426c52638a2a1442930c0470219497e12d8074a4bb0a8c03a49938092264a929c51524a5496e358852b0e0e469292cc6790c75495e07b854aa4ab009c13e52538cd628a208ac38f021f045400c810ea49f3b9c927524785ba0aa44df8a35135519a628c86690cae491a928c1cf01952eae2e287348653035c5d58327065207640ea896d22e2130c1bc524f8a321b6c3db8a4b0a2147ae0e791eaa49b0bcc163924b808e09f4013810ca493146432d864f248f292c2fb85f30f620cca922c4911159490e921809a932f01244cb5243903a20540395213807e484a3e9c0d300b61f4a920c2bd00fd48fe32e9174a47b012c33584e4a477467c10b80ca8fbb12543cb87dc900b196c40252398c9623b444648f789fa141c36f483791ee20da91bc0c500c60f42918c6b10e121b7a8fac52723e948be35887070dbd486e90d922d8d6a1acc915c55f0ada1cd20a7c5b102cd04fe0a7813ea453208c04d52278b0e04aa912c25b09b14886386865f0dbd487e01f921d8ade137a90dc5150e1a197436f52198082044a90bc04305e2029a90ac2cd00fd484e0308080a41f0f44906c125024e00a2905d17d01692126424882b016948261518342a40f1e7c3665205803e0202901c67b09d1463e297918ea403018401451ff8b0613a2846d08d09b147f6086875904ea0fac8e851fb82a2021a8fcc517008a02a28fac04f232147c60c0809e9dcf092c77351ed91d623ca8f5c191237147a62968067061e032a8f3c249005147862d88164a3bf1b248ebc4f90bc547560c889caa14f011c85351d392161bb28e5c8450b62472c0b151cd8a9a17828e5c011111146ee01e91baa37f19bc3e586e8a3770b1403f51b981ea05ba7e5c4bb1f9546d6016809a942b050c50a4fdd8a2601247ee51b381ae0c9c8cf51ad8a56469633d86fea343013c05a518b85ca26fa8c4c13b028a0f428c1c52b09d53b9e32986770c752eae06b83270a660322535c04f016d278629680670195272e07a810c92ef127422d4973813a000405b496b859a021249fc797092a101a49dc00b016924ce013810a92631a9c18a86ee859f019c45142bd857a0b3c1e8492d8a5a019c062492b809e20648be80b6924700b4535491b807625da48cc09717550fce02d83f28e3b023438e47fb806a1fea48bc4d11dcd245601d89728e271d9438949138ec625aa487c5292359241604991a08ce71d8c33944d789a2135a26dc4d109b5136626884d88aef1d942bb45798eca15e23b9c75f0ee51dd63af87748f9b1d843e64161812205820b3c09102cd0596048816482c702440b140b9811e02e21c8c37f0721) (ReplayFast.packedGroup 6 0x1d2c04f545f8bf2517631e854d09b54bbe3c487cca56300b402792b100e9294602a8057106921be24684c883870f6c14482af10ca21bc8ee831d038601549774a3d814210f444fc89f103d21ce41a887306390d86287850301260fa41378303061647441b087590eaa1b6a51bc30f06f1260e4c18a510bba28da4c7c7bd0dc1260e4c185d90bb628f24c1c9830bae263a8c2c1cf03264614054801f09fa03122bdc03b0af54a3e01d9307251d21e605c88790689516e0c3809ea8b30d0c1ed8344a8af0b6c502476f836e1dbaa2ac1a1015d514e170818b013d5146019927698bf0aec33f8c5ea89f1eec39a544d85520b741a4544b80ce00a2a24c397059609e28d7c199235d511e16d9410a88b47d418a944390f20d0a3b7c0430edd510630b853a8edf0bec05747498e921dbaa1fc52923fd50f62c193f6a87701840415439864e03449bb543793f2178aa1ac32726ed50ce02a81bf016950c60a58086a66b4cd40395383864e4e0aa17c1bb093a08424fec01513f950b60dd812d0c26090a98ac525009e14e498a8074935f13044d7542b83560bd4053542981f207340b75427831227b2a12c39d04f1508e0c08162843708bc10d892ca843032c111919ea83f076c2c180cb09e2182c187866f0f961bc29a6c52322910f6627f934c872b0f641ca541d8f4a1a9c4bf541b851619ce3158672a83307048d054178a4614eaa0ac6a70d5e48e2a09c6b10a324da450f8510927b24f43e640ad8a3a0c04056541189460d224f9c5b102fa058a4e9c03109e6135a0a0c9f313a60502a07c03509ad5036027924104b626aa367c5190a161b3c2fc540b8f3a1b12a04c2e50139501e17289baa80b462412152298cbe1b72471c5e32452238aa01c1db12594e66496919f0b064e6427854018e96026a8ccd17107a212f41b94715897a0b0c1bd455ba332027a2aac55b0e2a15529ffc5d70e86156a9fec02d267149e60359278a52b01a494a53fb8a2e137a9fcc49b02e94d2e0d0934aa6df013c2928073102a4dba9fbc5b70a52181a4eec36913b94fd6279804f0a4a206440e917d102a02dc05a8075278a0464241828907c2476a9f9c04509c94ce60278525267201ca522c047148a0a02911d2230ee94fc626a853c97b730b41b38bdaa7df14fc2ab4975854e25d2412c04f0a4a468441293c4a5731f2c95c53ed80ce4fae29684eaa40714ac90153e986d21a8a9f3c3ef09914f962ca84eaa7c71dd445e891ea7c313cc29b53df8a4614e29eec62526f94f6e0238111004e09fa9ecc5250a6d4f5e0068260a7ab144c26e53d394f229ec26a8a7ea7a32bac57a84d515f94f3e0da810ea79b1cf43b953cb8a3606dc0574bc385da2f0a5ecc04f266a01d25e4ceeb05da400a0f9c387071a07ca5e3c06709d92f0e173909697832f045ec8bc708222f425e0cbc1179210745e14bc1882e10a45e053c9806242349e253c7835215cc0248112a78b13cc0188072a78700d404e53c18a4a02da9dfc52512bb013c4ae80b6a4330e1c1c69218a50300d494053bd809e02ca473c80b11cd028e051830d007a03929ddc5250a714ee649b85389e2b0b9416f82e31e294b8639f92e0a76f0e4c49753b5806a200426b53b38ed61da437d53b1805e4ebe0278074a75b05fc04f53ab80d213b29d4c04702151fee26887faa3a7011c087810d070e474a9d3d2e5121e019c07053a58d4e148c444520b809e482c40c53a38d8e18f427153a185ca1b229cfc93b02c54e7601c80d9010146668cc85e0a737163c27545fb903a206c45988c309ae14dc2a686130beb17d427f85faa7330a749cbc497065d4e560bc82e5013d10263c88408a72700d499d41418102020c1488140a5af00e496b497f92fe02829c8c197175d4e3e01f83f2857b077c15e538d91e214ea920c02d009e29ac05a89ab00e6120c08c833b0512248a0a4c1490d7f0e6408546ab81be4902354c6bf0bc5071601884d10b62024446188c1118a1ffc27d917d102a135c35486ab016a01cc03a85510a9e23ac0e181c507c20a24418538b926e135a9c4c181270f00d404d5385802a007c2de81a102e62ebc05785f70926113c45653838a66467a96bc51d25ad4e06042859709d547961ca91e502691b9639d87708dbb1b7428086e48f1f170c0b842978052260414b83d08f1b1e343c78510a6ff0054010828086570cac0ec80c8a6fb146c0d685f2a6f7134427987fa91031e2444053798e8617743d5537780ce14b48cf537588f212ba9b9c119026510260b48408a6e313dc9b7c8c50a714db62928539263e02da9b5c78b08094da62db852f0a214d9e52587b10be14d9601982eb01394d8e38485330dfd4d8617880aea5bf4b7c49a535f8d4a1e74370535d8a9649c2482c04312094d6e283935992ca181c24d87d6a6af04bc2bc51ed902a2792489d1ed12254b6696c91b8a6ab0abc433c8670c954d4e30d90eaa6a3035c0ed824286531c2c194534f8c2a43aa063c1a9018d4d3628586dea69716f42f94867917a219a9a4c50b0be54d1e02081b3015d4d162ae856924e14d0e2e19341833246e299fd33d11e24c5a99ec02d2677061c04d5339a62a14da99bc1ad24f54cd69058810a66706440e991b8a663073c11e524d8cbe4932997c7670d3549be37286df0f1a49ba996c2c705e60dea995c7f910394ca632e922ea64f)) (q (ReplayFast.packedGroup 6 0x51e4280850b2696356c3de870d05ee1b7431e8079009a141c169901306fa31a4696874b1a0e13b40d1863680f300d4268838507061fd491e88af02ee01e426d54798e1a356c17b898f269549de01a9276a5bf51ec29c498f8a32263a809c0df09820dea3a5c385070205e43a54d5b9b1a00d4268808f070a0e0c80982e1013a20643fa8d5b25f1404ea3c8d889ab7018448a806d28f2363480986bd04d251f46ad8d0728fe34b26adc035013a20844508863074a1c6c1d6871707020e0c1bf8185200e10f421a8d5b094e098496f87a6a903129421b547f86fa0732a3ec2e71aa951ee49b84d8a53f0b6494f5479a8ee365c3fe8c78a53f027494f881892c7025c4b1547785a6519aa3ac51905a61c3401e92210cbe09f4283802128db4e0435152fb806a0b9c97d809ca8cf01848e4542589164f9a9dbc19d25254b3e96791b8a027404c0bf8d8ca0274edc1c28381270e2064422816102ce06ec2d68da504d2404c6cf53b7870a0e049d68d2d0e9706f49c3874b02c14eb60bc817f1a714d2e1348d9ea66712a41a2531b8f7a317293bd27705ba4bee410886304c94a7e97c87f492371a9c37646bb8f321aea3fcc08f070a0e0c3fc4269a5f64a1c98d82691b65245616691c884d301848e482a3029600ec040809901620df494f80df039a342c1668315233a340a0e6c0612392052c01d80f5032249d4134810b122a47440ca891b0b0e0734095491b80c2245448d82950eda13ba3fcc7f910524642995c4050e011afe0a686bea00f0b84803531ba5c64bee6cb92fb250e4c6c9478c70a5f7149401a84d1011e0e141c1804f0fea48f445788c125f54c6e6cb8525006a1344047838507064be43fa923d115e23040c38c7525f7274c2ec93e0a5f30134027890f191d4b1602688a2a51f224c6d2528783024e243a5814f870a0e040a7523d870a0e0c01a932b270d1b4e36986faa3ff00f4a36463789d600ec04b80f50b7a18dc5d751e78c4217ca355c0f502e646e4249803b028650a435551bf808e50928ddc6150a7541868c493a884cb0e0c1bf803304c91ff629284d1011e0e141c1804f09e600c429c87fd1191259e0228966939f06744e7497d87060dfc4be500787020dfc0c284a30869285e16f8a169b7716dc9624c5d8b7a068c2fc4195832a0ff40e8816c94b7074c2e1819502dd296618080aa94af050c8dd4a55862a4672523c14b251d290ea2088f128b528e60ec8154943b0c148d14a139242225a504c5290a2127d60b78505018927a651a807693bf120c14481191245273607e8028938f013448749b98b06480a4d1c39113d1266e45684070d6a1b824c3c51b036603d42de92872681255e0cc80f513c925062f186a525f5229e294858323fe46fc30548a5861e4be2449c5c3266520d606b940289bb145432e84dc8f8b145491e47ab807e137a3b9c52526364c5a3a2c51b2695098e13184d88e070aa498a46fd81ea05d22d1c5830b451a5e2929316895b01040574465843e4f9a227c44f2489110e38185070df90f5628e80ae87a703d40b6439180d6479a1b6c7db0fb2123c23643618f061eaa184c097012609665098a3884a70f8c3b9422f87c60a820e1c8a912420a8209cc78907f103be1ef82a08143111462e408b948624d2011c08b0272008c52c80a101de296a050c08b004604e43e28a0901420fb424781c3099a255c52c850d0a06025c11682210472261c4d18a470bee056c2ed8ffe8387022c09c80a106d2255a050c08b0046296409c8a1d0fda0282077c7df0143295434b8a5681170db44e68941012e024c04580951b6e36ec7988fa3200e255c0e1909b00660c244fa825901422064117833906be0d8c1a789b9143a277c1ea825308860a2423b84ad11522944077422f861209644c389f503860db44e68093045e0c1c2078459089a119435e8a1d1412296423a87450f061ea49db83f88613025c80380931e620db44e6850d0a060c24117845f08c2261c0bc818120a6235488443098386255c1b689cd06be0d8c1a78367143a277c23b830921d651d42308447114a2964504839323810c262078227a54e1a8a0e1c957012e401c04a8fa301263cc46dd8db706da2734128822706720bbc875830906c226e49d6834f1032277c8be8363143a11dc0e14309804a005c4fa827f08860d7450e422784a20db44e68957045e103c17e830914120e744fa8259130e11642328a1d14b211d41e987450f06089c1c84259812e401c0498f3102ee05e412c9052845f024c79890dd12ae025c803836d139a143428490eb02fe261c4018a1d0886128c4fa905306c208bc10b89b9067e29544ef910f133618321b6c093004a005c16c8f3106da426c140883521ba0b841ce90ea906b0b6400b802506da418484d436d812e401c0498f3105b2143c28182dd05ce0bac86e90eb22261b7c37187bd221206044ab898706da118c4e389b88887104441a43098f8a296ca338a5901260c24183840f0886111c1288a1d13ea11ec1e987450722478c45384af14aa0d9c449547586720d7c25683db137117b61ef8739082e1e0c25785ed0f5151ce1f394718eaa474241ac4291412519c52c40ef906a03bc3fa546f85d64242a36c2c504f951ae24c87daa8d31494905d20b2369519e04b844f18b951963b987ab28c7239448f5461918e14eaa11c5b12846) (q (ReplayFast.packedGroup 6 0x1344878d1a9a47066c4e08da48397072c6914a3d87020dfc01a8a3c80b30e041bf803519ce016469a8d39147b0b840c58a3c9a471b743ce807907020dfc01a8d13013a20844508d891b1a52046db4d139b120b846c64ce7806a37546e08d4510ab0b84803889f0139072e36e81cb07b251ec94391eb1a0d072e3de81cb1be24a1c689819b138237e20e5c79d04d251e46968059a726061c30b8059103e13cc99f88e1026b13d42f14059a50e0ebc1d283ad075613440469393030e185c40f923d10ba203402c88551072072c09a820e991f051c9304c6ba57617e203cc079285531a69c6809a98cf14c40ed80c898cb0e141c0803502f250040b040798e1a01e2433c39704f520ce27e85070dc51aae3ac91d0887325b491b42bd8aba17e205ec76d02520f4205dc76b265d01e603c80bb06720e941d687170e3e0e0435e80bd00f202ec1c28381070600d4268808d1b1a51f404e8aa710321fd402682bd06ee467c24486aa857b0c8c4568d550dba18f497d40bd84a2197c16386dd06ea0c8c4568aa7152e2b5c43386f880f302ec03c837d017a10e40dd8d23057910e605d807906fa10e41ba837701860afc25b84c100c6319c8cc4439817601e41be831f064634b463484c1034e462411d42bd86fa0af41ba8377096e13046338d4522e24a1c0ef8d00857b0df41918d2d098207540e7837b22e231949438c6a80f302ec1be808d057a14643de898f0dba141c28586b50d6618f432d8079009a03140dd8e1b18d20ccc2fc42bd86fa02ec05e82bd09a2023421c8ce7247a0134062850727f510e61be80bb017a0af4268808d191e4884026923c817b0c9c29986b127664e0c38083750192049c24d91708177035c69680bb01ae0af41be94230cbe0b1c1ec86dd04f647cc05e85191066141ca3a843913fa032a21cc79d07020dfc01a8323115a51fc04d8821114236346db84a7087151fe0bb93ad030a05c4686547581ae02fc1b9926787ce21ba05ecd97017a36ca8f9c65f0dba0b1c13d8755064e14cc35893b324ce47cc3805423817636340c294231aa902f62918c7909e64cfc6cf40bb81ae34b405e808d017651d428c87bd131e1b74283850b0c7a032c0268078a8eb13440468ce7247a013429680ca99cf0df46738cdb030e171c1ec85c518d6201205dce15037602ec691c5190f7a263c36e850b0c7a348c70dc385070200d40bb81a30136206442281611a0d348e01a85f70bf2184c2a684db116623146d994171b2d02ee05d8e15057a323e0dd8385070200d4910809b103221140b08c8f1a46079470d5221830e367a70ac6b10cf6488205ec0d7057a0c9c05e80bf1a5a4fec2858db3006a38543de86dd0c7a365c2918c7928e713cc96f53fba7f61b7c370864f0cb61ef43d98db3191e0df40c38cdb19ce31ac5d553fb89fe14646d98e1599ce323e6478d9699cf339c66d4c8f806a026c40d88c3121e148c64784f327c24cfc30d8e1499cf05dc8dc4cdb830e05e468b4cd98fea204266ac5190f7a06bc49c4c63897a0dea355c38106fe13f428386e1106622b494f8c0a857b1c341349473057a336c134947318c64fec673838506fa0e0c01a84d1011a0b9c97d9423013a18f40bb817f030a20641ec8cd519b21fd402686aaa8e71c349fd82bd01aa14641c082d328ea0dd435a8323080e2b629fdc70d057a1ef428c8269011a1b8436e850b0c7a01e402693fb19bd336e9a38cdaa7f71ef428c86e10d6a141c63480d5233e031424b837d07020b4c1bd84bd1fce077c2068ad8857b1c34a158d9f057a51cc9fd850728eb1b8406a838106fe0b4c419837506f60c8c94f88ad15890af6a398d9f0e1a0af413484d1011a0b4c8098cd9030e48f49c2c04d23910af606a928705a64e143708507057951ce27e8d9f27f650ae1348cdea84700d404d882111420e041bf82e725f610f431e941d8f3a1b729fdd28705794fce1ce827a857b035402d80c5233e125c1be8d0718d20af29e4c8f128814e161c0837f06f6111422b8ac484c700dc13151e585da50721ebc3d723c921260be8848a39702448e5436d8ce20db24b9c52512e54e060c094228bdb1fb42f653638a364e129a5c4f3279147f603093809ab747f46ad4985811a26129a3c2f328e925f6017897c930705dc4c151c585ca47120a4c03b029129861768a60a65b1c349965221864e4d8a419c2f3244103c61c280f0901f0e144074809870a20ca35dc385101118e631c86ba94b3147452c4465891a11928c2c0cf23094bbe06e942aa51b120497743958e7e0e52440c48111010cae299832a8b7f16fc94646d58a361b5290ec0492439299653284d883d714c40f5849901954be628d93468edf146c3b7529f88ae51ca773c04527f5356e28b93f28ff31adc773474b8a0e1b82134c03509a2023c1c283830e964a7c3fc874b1ab6023c38682690c7a4d2c28c87bd0dc2142c97c807884d31c346ad826928f71b74a3cc7bd1b3d1d2e6ad80350e964d2ca3c82d9013a208440c881b10fa45f446192e31b66149c6c48315017206ec6cb8db7068a14ec24e84a90c2634b40d7845aa8f31d2c3fcd4791ab64d2c3de8519006a134491786e31b66141c352850b0a4e1fe402684ed0cde36246cb83150dda241c485881b118e4e1c29d81770c2617da3fcc7f91b1151e631e865f1aaa49dc6c4474b811e) (ReplayFast.packedGroup 6 0x3c720a0c09502824a3c65d92b780ce01044c0528f89e64a3c03392ab921e3242947c05b012a260401c92e51985261e2b58986a50f048c07c8baea4ef146ca2a5269812216c4a209261a74a230292ac2fb237d0a0e15d8282a46f51048e588c0a44304b42d351f3819a466602d857a8283019c0a0890f21f544ce44a8830a1d30b3c87f500781ea06640864fd981ea066c9d44e1b8b7a05c26edc52d00ce13b433f82cf01d636fa37ec5c30df905060a08dda9bf3191c16f86c69bb713cc6eac0671b9f243c74a4dbf925a4e5c9bb41418a5a0504033890f1e5536f6033891482d7124c0b581f08283016c0668039028136962fb85f50ad2292a6cfc185042136362de92b69b13186425382109aab025402d803d1301354e13b92aa9a7f006492a42c385860e6c13d4d29809a49744fe4d1b85ce424268bc6fd0371344e2d881810bc534361ce81a7098211c2685c4ff0a161b82683c0651fcd340606b8067125a07547f34ce78ed61db403384f08d9f146436e86cf0dc5337e832818b20f921b6436909899b7035c19181d9018531e62d88e6098cb148c8b14a3d8c2a3b2a477c4c121d521b617390e890ab130c168837a90a71cc4202485185ee16163de86dc83d300d409ed3090a7104ae73b86151cdd018e03181e90b0a03cc09e812a839714643de81cb0f4d203630a90848fef1dac27847a785ee263a3a5c51924d11c7e3cb8ebe8e37146436d850b0be11c5e3cb91028a6f13f43a5446f873a291413d812d054601da21bc70d24510ebe1618866875b16c481043ab8bc6179c27a84d50a6d0dfe30b8160856b0e1c1c4846e84d30e341c4817284cb049409193a8839340e40c08fd882c3186c8b2407984d2337c03c826500b20b6401a809d1042228440681611b1a1e741c0837f200e214c21b84a511d2354a0b0c05905b200d404e83851032211441088a1101a14642e58269075e1c6c1d5871707020dfc35e885503f20ad46c6843d086a12943d3892f10a20e9468381c902c10e960cb8a3c856b2154406851902ee24e46c6817f147a346a132c03500b20b6404e8821114201e41c0837f1b1a09943ce843d02fe365c40682b50b7a341a132c0791b1236346cb805905e60b6401a809d1042218c40685191aaa0ad4132850b0c7a1c3436d42b580b20b6401a809d1042218c3fb8d5504ca1af41bf83830e3e1c5c1d683a5075e09a4268808d070a20643fa82b509aa153440d88c31142203428c8095070221b43ce86d1087a23bc0bb85370c2617ca436c05905b200d404e882110c61fdc6aa82651036230c268808d07060e1440c87f504d20ebc1d283ad0e2e1c7c1bf86bd10da0ad2477c5210a2121b62a685190be2184c9f847f785e6362215ac035013a2074459882110c6274c26d87f710da23bc15a82610c9501e66328ce700b20bf416c803509a202341c18385013a20643fa804d1042218c03c8c7898cb20343de805905ee146416c80991a5a336c6838c65037636949d3892c99b700d4268808d07060e1404e88190fea01342de81a318ba17dc2c693ea901b336c947880c98f335544be8c7899b7340466d88559a5a21546c64d01901a362402c82d9006a0274268808d07060e1440c87f5009a369429881e5018a0d3c0654ce780b20bdc6c44a3d8b7a235242ac03510a90166134805919bd272607a819b1391275e07a89c9808e0e74089489f8b8e2eaa0b3c05b00f3034c899405980b218f40b38078901b341c9438d9e8397142c2fb407980f236220b3d2770cbe355202ccd9700f2072c02c81671b1214641c08035101a3634170809d1042206c45088c310a61b8c35886b51b66102c9ef8aa709e6034c63c485385c20e041bf879d087a10dc0bf84a51a51203602c88e902cf01640e58079006a059c6df90e110aa34fa0b3c5cb00f209a41d783850e360eb438b838107060dfc35e803509a20234429889f13920b8404e88211032206c45088450fea230c8038d01275a059c21a843d09ea12943d38539126a13cc40649c989a2023468693ad247a01344878dda913f01e44298035033a27046ed82e1013a208445090071a91214e268808d1b7a34d40c2923d009a243c6e2405980b2072c03c889f10a64a1c4e48d0d147a1e8c69449c9a3d6224c27f850b0dc61e7451e8dda90a707e413483af070a1c6c1d5871707020dfc35e80351baa0b8404e88211032228442289c91a2e05fc0b0843d086a12940e487a711ca214a4e4c1cf006a13440468383070a3754170809d10321fd402691eb0322141427f850b07a6032c92286e2913f342c4498dc480b3072c03c8ce700b236fc8708d3f2726227c803405980f2072c673928704d201644e48dcf104222844eb8d0d200e34024ebc1cb1b9e208443e807913921e7441980991a2636940f289d7061e0d146c684a31a59373e01a809d01364e4c2198d38939336f43d18dce8397072c4e485190f7a06bc371850b11a935b626b8d03926e14f24e4c1cb00f2069c9478d0b1392011c1ce828118e3009c50ac1472751272650a92871a060b74a28882110c625f463889c91a3528561c2838306fe00d4268808d1ada0b74a2888211032218c3fa897d04c2013464482a301a62852685cd0b250e37020e5c1cb19b614643de86e3036a15ac3674d4589fe348e28586e299b713440468d9f250e348c6808cdb247a))))) (q (q (q (ReplayFast.packedGroup 6 0x436e01a94091036230c9728821120214ec30d90db142e432286dc2cf25ca45b24fdd2e5209a14b402d92e5000600d486c9409103e2174410887d05ca02644b5812d13f6443a146c14b051927ee254942b13f60d1286cc63709e625e43cb8ec692f34b948854637a92a0b3c31b852321b518de00194950c6e43641678979122e00d429c88c3118e1ffc485940f09b21534a6e87972141537631e8ce70a5a019c16c90db294a19bc33f84eb1236161c18789e126ee50840ec821d0b561dec34783d1070e09ea4bcc97903d1536e29181e8826b185c0c38134a92b000ca4a80352812206c461853d05ca4ed429c94070bae1e7430993df0a9a18dc167879722c653660d485f4a9af06bc2fa4637800618dc6edc0991bb5525600194d7059e52aca4a54d78c6e000c1678e97292a0b8416c911121ce535c9ef5495806a5252a6bc035118623143ff8815281e13642a6863d08dd53561f383d0a92b027440d88c3292918de0b380030c6e4b9489589171b7a428231bd2e5000600d431b94091036230c9ef853d059e420c30d916c8c6f0b3c00192e50a5a016c2768ce7006a5354461881b28a2026c0bb8dbd207a35e49c98179218218dc7f954d5a7be45a2a69c63d0ff5534630d853ca30300f48c054cf8ef616a2a55c2dd212d000e1678003297e52aa8c2c399021d27d64fa9184a99b051c0d2810aa99714c40ed80caa9931dec35054aba9563c9a445c6a71115531e2a689d2a98b069405354c3837624b24fac0150032033c0e7819313e953061cd810ea957000ca5582cf297f033ca40c06729024ddaa5ec76d0ed2182aa5dc39907e952de01c87d2a957000ca5b94aaa973055409f8086a96f13cc1678e31296b14b403384ed0cfe034c6df54b38c2a14f2a58c1a9021952ae03394ab0a460b3ca5454af834e0e7408754aba956000aa56c7a50306178aa55c539118e242c16794a91e5614b4311941ea9531e5c7ab54a793de1b4aa52c52d09d950563569414a91f1d9c2d4548da8e2043a90ac0d300b6054490a400380064c22a44d1a90d9551fe0dd89cea6131e5c87d52ff825a043a92ac0272751098e01891970c8e0b7c15488b704c6205c97f49a3873a06c4021810f022604b40138077054649522dfc48f0fb50fce2b085be840f15ac9844141808e268a001c3f3028251fc00182cf040e25e62918067121e44b2103c003040e25e4a44853892f3000c10382cf0f2e010c745803109a2025429c88c3118223144bc87ff102a274c26c854d0c7a44b4a47948d01ea06644ff89e524320e6c00493a50b5a4d040b981e3080e1ca41c885b4a91f449444e900a92f3081c00182cf1d161e5c02184d11186230444387ff13a6153489686a7291e146c0d085bd015e25e42fc548f8d4e221ca4785ad274a02447fb549f918625a2a44c8c30ffe465c845440b8f32102a103d0d90007000ca44820726e240ca001c20700064f7c3b7c067059e525a001c003040e5224461876f059e00c43ff84d90c7a274c2a68887291a414482594a32089525e48790828edf081ca4482cf1186221c3b79051208a1a9c17186c90f42414a2dfc0f70b7d52268278207840e5224a4b489191221504390548fa5f2523c4bcc2d912f152269b887972129081e0019497059e081ca4493df12d2441aa44c8c311be221ca4480670e2e185ca49949d921e43929e2c90f18c9081e167820727be28860338989921e4432103c2cf292e000c3b788c30ffe274c2a688c5102a221c46084d1040e1b5488642078d4e4be40d982d90d921e74a4785ad274a1c3c26580091312288410393c4a92f1e5c8855495a7be1e5c8b453db8a9a4f6a8f4d1e9284d52263ff89d30062136431e949e8007000c7345475a93a183244ec09128e9000e0018e9726e239e21ebc0670b0613c2001ce97059e000c9ef94988007526ca4a88c307ae000c44e9497110e134427d85ad1d2616c4a5282e31d4a522472e54a58d921e9474654a385c652863d294918d4e1b2244ec8c3292a525c0d884d129223a4a1ebc25111865254464885f0ffe227426b84d90e8e528474986171d1a0b8c25183d6a943136431e84d7293f1534a46549d8f960c3c377549b8a4652663cb8ec8a92b230c443949505c6525c36487a11d35525e3538e98a92b1dbc746549385c61e948efc18923bd524627d85b113833a544e08e5a87af1e94a138189042a10fc08c83d6a91f146c0d985f8a91b010c17d81b1073a522e0898027050152260f29340a90f066495a547f859e3cb40a0947f061e3cbca42c5230d4e4f7c463890b0dda520e3378bc78a5a2f1aa40c52d1b7e0a74276547f87e651f60759376a8f71ffc4e954798d4e43fa4b5c03d12d551d62d893a4916b22d448086cca8ab191c9cb542b8952186c1095423870e0e2c13f54018c2e44929fdc70f15dd4fc629c89bd06854fae0d880a685930b2415c83d0a75b066c0b9528f8e1e1a8a502c12307a105ae1718a04824b04940b54a49854629221f9c05b012a4a3c066803913020fca947d28f1e594e9e2da89cea6e3465c01b864705be22cc9b88a64a51f4b9494753978d4e2992947d2e31b7a050494791971e254cbe09481f0a3d30d140dd91e8a6130e749e749ed82f627b24d1c095033a273c07a811303be078c4d141418282339e2968ce6a5f7285c87f528f9e6622d44808f57142e) (ReplayFast.packedGroup 6 0x36cc71489de91df00d407980df122e05743e794ff21c21e8470588ab858e548c3fd47cf806a53fc748415d86721c2ca7f8e070f9e4382079c0f305d629940ae808929e1057607982ed05b22994163808902ba43ac477837120c2377c74d415d94ca03cc04489af058e0b6401a808d09a222ac2608371061e35a42928ddf2776360c46181bb10361ffc04d84d909ae05dc31e86c11a7e13ec2d6815d0ba605bc72f4d6985b24182455c8ab0e160b1c17690e11bbe4eec7548ea311861a9c3cf88870d8a28de31e9516935f22ac38582c705b200d43128a37098206bc4d7837104820c3c0dd8d831ad1361e1c3838908cd360e29293bb263e02e26b4c30f025a43fc293895d1d2128de17690e11bbe3a32455c2c705da53ac8708ddf2a291bae4df881b146d03ce0798a650dd607e401a808928f2027448b8e891b0e360c9fa46eb81e6299419c803529fe1bac6b280891ad11bae01a8a6529fe03cc3858089028e3aec87084c1034e08ec0dd9255054622ac375525586f20c3c92a89bf22fe4ef292ac03529fe1baa75dc40f0f423aec8db84c31cad3aee20786bd0f922bc272bc147035215aca4694de92f71e8458840f3858e09445328339006a03cc38594ff0112381c4bd8e5705de24ca75ad255237d25ee044803529fe1c2c312897b21c226bc0968a351d211f3e3d087ce9caf00d4a7f90e10f42382c75a91e51d7503ce079808904a2299419c80351cae53fc7034e5781e6022416394eb14ca00d4a7f90e112f71e8401a94ff0f9f382c74840f394ca00d43e782c729d61af407987c914ca00d4a7f90e10f422bc23e7d4ff220103ce35e82c70c4a395ca758147008e06a48db94df0ad650ac087823d03e6130c8ea901101e60e840fb87c10e521f3c35c897b0e01429e1768f9494cb429ca7c8f99214e00d4577870b2a3a299432389fb1f1d429ea9095110e163e6417682c7006a544c7d0863d214d5486577870b1f3200d4a8f951d2a4e54841778aaaaa4f1e844cc5525806a3954a8f937b2a4718f493f552193f63ed2a8fc9fb1fad547627b81e8aa370c2c42a55199232273a7d8c8931f6153c684882eb1cf2377e01a94f11bbd41860d3839d237e36646ce8467004e09242489060aa2f4fcc746551585da53ac7464ddf8a4a0bb417582d9006a53bc187837506e21c2c26093bb0ffa230c46388c1118a1ffc485917d102a136492086c12702377aa89d3f31f29544616382ed29d63e526b4ce7f28aa3aea6b2c035137e245c6b28d6929ca42eaa3cc9172179457e323937a9d7b382c55587a105de438251ac9bf146a4a0a705c9bf10422404a3c86c89c0f3af47038e0b22be543ea7289bea7e70bbc9f954fd8f4205fc4bf54eb898253f2939c63d24e54b0645b817725815386a7582d906f60ddc151830f29c15396293804f103220748be8815016a02dca728072a61700d4985550da52a243aa70c04f256226ac0bb8811048245f4a70497b9cae25eaa75c035137e013c40c881d22fa20540398075025a0a8ca754d0d85de3432a85c2eb1cf154261878372aa0f245c73c55058a9a4e2e9c585389267011c8df81a7073a051c499550383760902a80c03529ff149409e54fd85de0dea8f2c18b23c953ee0dd86f6a9f30bac7c054f7834e0e7492a54f58cc61d5413d54f385b200d4a77830f06e653c61519314a9df013c9b653018a9a4c02a76c6a30d4218c433654eb84860de4a74c1bb061e4ef2a73c1bb047d539608c848312470c5c49154e38c8e1b2a51bc04f1026209c4d58a6b054628daa70c1bb0165503e0a685710b550cce2b48332a7b7019c27553b9830e283e3cf8a0ea7031d843b186e89fb30e747ec526b8d4e4c3290ac8f1236943a601a84d9281e18f49ed50a789b2376e29193b893f7148c09e49e9801a49aa375c9171cfd18de15489e928a116ce83a8647206d0c4e2d885b280070c4c86980670626000c01a863705ca5024410890110fa242c87486a7274252943cb866f13f60c3c375834493f714b403384eb0b0e529433f8797000600d431b94091042240487486a727421e7417292bf0c7a1b9c6ed8ce7062602544f0923b037607640e789fb29be011c90a8981214e454c07693808dd71bac3f1915aa42b1b9c68a83d105061dec94750e9862643a270dc1971c35376e00192151bb5537e312856b0be953762448445115951d629881db0c4651d463354b1828e18940d485f5047e525694f810e87eb1dec1fa542b828e15aca5852fba57e240c4119408a42b000c1898637029600d4a04882100b60b3c4b5909112024bea8cdc24b0051436e1c381109af3191c84849fba2b2285c85b48e78b7a05d231bd0fd062718dc27983131d160c4c97290d68f9b4b948954313800618dc2798035011a13444fd81f91af2019c29684ed0cde436c17294091042206440d89011216230c167949b0a76526435393a512361b2437487810626173c3f0861d8f9a239c30e50db9af213cc74b4d79806a016c90a80d302a2021c151852d19ce13ac49693770b0e0764187919d1af20b9486cd19b281135e66bc815493f7000c31b84f3006a026486c94091042242c4fd80eb00ce14b42769377059e19bc18794991237148c48d49fb800600d486c94091042240497289fb059e436c8418a172075436e16792e5006a5024410890121b613dc2918df9218d)) (q (ReplayFast.packedGroup 6 0x53fc187833905da015c57744aba6da01344878e828563031c1878e451caa186c577853d0e16231c729890b1236393c337943e80af0d649dd936d1b062b7c461805708f20f6c40d82b1013621a40fe88a9095503ce04c80c701c603cc555835115dd03ce57780f3058e0bb418794ef0e161c7c42988c327be23f629e861b1fad214e01a87ff09b218f4a89471fa9de031c7b840f3861e03ca195c2ed2a2d03cea7794f8818f022407980c71d3613cc88040f381e61c7c299870b01ae0c9c633832b018e214c35c840508861dac71083288e67062c0bf901e8e3f4c2c063911484831e84a4840c781e6031c93580c70482022407984f3059e3a62063c2411926031c98480f2875f0bbc1d740c781e613cc63e8523058e1a9c04480d7006a023426880c70e3e1e7ca48897f11f223f445c93a5116616b42e9947509b61ccc31e93f298fb0b1c04480d705b20bb463d8e8d18fa53ac2968067294a1a141d78d00992709040798dab19264c22830c0d718ce0c8c31181db297a4c9c032853126a1324e29184f30d4e022407980d7006a023426880c70e3e1e7ca48897f11f223f445c93a5116616b42e9947525e23a0a063c4f3011203cc3cb8c911926031a6d5d0610481323e0c880f5191d0906079915f058e53cc12093971b55090606b803503b6188c6339403280a0d3431e8241258213629cbd4f322be0b1c01a93970c7a508c8f294f10a464fcc870542381e6457c163803529e64e5c31e94050d4e536ca72540581ae4c9c0ed862318ce500c00a8065297a0c8c1a69423280953ce8af82c701e60b64a01930b1b5744346d38dab06514c2e07980d72615500e06b932703b6188c2988c67002a008403294bd064609e41c39351a31210e42619350a61714b4a01937700ce13b4187866f21f6246c48588c727bd49ae98590fea4ab0bac84c515f811203cc167925524d6457aa78c79f006a023426886a7292225fc47c88fd111222cc2e984d6a9d346a471454e5a9ca454a4c8c4c11321539647493f3204253f4870485381ae0c9c633832b2766214c380530b9b3a3664194485390a60ca2935c035272e191c935515fa1fe42648af8e98a4d727ec848525585d6035ca0190949a4f191c3634d25a6161b32638cd251a4e0f42399c03523ca3a9235bc79f292103ce07982c724aa1c2c9358d9d1b32198e33d88a30a56480c93f86a10b02198c3bd89ef29e5099e177837281e7134c01a86bd01e631c492a926b01125394a7494f11042218c40e881511664bc438588a3003e005402686b705463a442a6826700e11ade901876d0a56228c33d927f0d421dec3bc866d0e661adca79c6d3252953c663893c2a9d349ac84854e58e1618f43238d6b1ace19ec295920324fe4eac34c858122e21de4a535335898206bc235526ba4aa31c401a926b013a208440c890122fa1494385867b1372228c2959203009a1db42c080b7061e1bfc22186a50d7210141e089ef0ef21a6431e86c6a4d7022407984f31c8d495692a90ff24d64954a74526ba4aa49ac63889bf1042240488094910f421e7c87090f905de4cd292acc7101e600d427992550112394c767809d0a4a206440d917d118614ec30986151d863b242db8529121e160c02692970c11495607984f324d631c401a8089013a208463e8e9b18f62404a4887a10f3e3a347498e9505de4952935d26b29ca43faa74c0891d215396638926b0d4e4244323930b0d8d49ae07984f324d6022474c526b98e200d4935808901e613cc73c526b8c8e49aaa46c66d0d3d51e6010801b010131c61768c7121c231c407984f305da0224746544980c213ba99acd991b3a43ec92ac625121e14a42c185b700424954930c1dd0c11495600a944925291eee3da87bb14961cd42ae85812022429e2a5801f09d531c60d382d9214e0b1c1ce8c71237d429e07990618112542c17584f321213e262a6879d11553aeea72809a8b174a542c584f094af0b144fe80df14ad3ad624883369c531a9c3624d818f421b326aec04f250626ac09682a3047653a41b84a37809e4cd20aec769088503ce48b80f302ba3e024d7c08d126749849ef415d82ba0b64163893301e6429c0ae40f382ba03cc48b80df006a26bca8389df0a4a360429282ed1ac235749dd88c1118a45f440a9240935f057407982c71c5228dc16c80352776230c462881b0ffe205404d84d909ae4a0c0bb863d0a9a26ba51bc2c705da037c01a93bb11861ffc51b84d89c530b1c0ae82ed05b224cc8704e0b873a3ad26efc52722b2243ca1f868513f9360626094f30e164eec3fe88c3118e230446287ff121645f440a84d924821b049c08d809ad3009c00d811294cb204c413924093bf245c84849af825a492a0aec0f3122e00d43fd809d0c7a206c461815d135e3e247c889fb1f1e04f429e870b24fe26ec3f78369183526be0ae80f3276a15343fd863d01be00d416389af13be547c385952493bf27ec163809d1036230c09e853d137618543f7879d0f42277c26082ef11562f5c3858fc893bf23bc7da49af9f3205760798035013a207440a87fb0c7a245c06f833902ba53fc73f804f1356359415188ef8e1649fa0aec7fb0c7a0b1c9f9815c91571894a6b47cf8c264f620aec03501e6037c48b809d02ba207440a881922fa0ce43e7804f146a26ac47788ab1c0e14944fd8a6b016a) (q (ReplayFast.packedGroup 6 0x4a0c6be82a3025a06ec1b9823f061e184c53593d909ea178c85a50cb806a026c1908d7b1aee3a149fa90b8a13700d404d881b1186207c470863d05b23e7c38686dd0f3a3e6c7cc90779f4618541d54ebd8c7a0b6402b85851f3e425c190c25b25623a5a0c6c09901c613040d3863d05b2015c01a909b031a0c844cf870d0dba0f6483b825704b642f444980f5237205cc0dd821d0896043c2a684d7115e22dc459917d102e23146be8e911d7a3a4a85ed24b006a1344046804f00ea204c40a87ff0026231426b8543217a06042ec93d91ff942f687c8525023941de01a8057133e18f438682d90dba0f6426081a7222a224c07a91b902e606ec10e844b021e153426b88af116e22cc8be8817118a35f473f8e811d7b28f49ec4d7d809e4ef403a8bad861e0a8c1b9499fa20a06048018893221521368be8a6a86430b6404c80e3034e13046c3863d00ae3e7c38686dd07b20c8412f825b19c63e647cd8fa30c2a06047b080f5237250a40ca8173044645c45d643218132038c7c78ebd0d62224c07a819526d6267a0ebc3f30e69063604c80e30c7a0b6402b803509a202342c28f9f031a095c12d90fd1d2e149483b418d85b2069c2608d8700ae00d46bd8d771d0a42e486585250e1629943ff84d70a9a06341b982a317b206eca58418d8a4a35f426081a7061e0c841928a6b231245f408788c107324f844788613047e075c862411d809e01d4409801317b2336408e818d01e2213284dc2d90132038c0d3863d00ae00d484d90bd0a4e433438686dd07b2457c12b825b2332224c8dc81bb17b23a528ccc03509a202348cc924b9cb6060474951998a4e336498a8ffca2bf149c0d38035222a03d48dc817303760874225810f0a9a135c457917d016a013c73c5115a126436e0c08fe4a19b00d484b825b21fa4c5474b50bd8132038c0d3863d05b2015c7cf870d07b23e647cd8fa3030218547b091b9044630d284dc63d05b2015c01a84d1011a16147cf8527212e095c12d8e9720ef33645ec947f200535c67408d7114c93af67af81811f1533660278bd900ea056466c4bad88962eb22c2c70d0b0938863de86ce9c0f020c94e8086890b0dd4a12837a80af015c2428c7d80c22452079c4d901e6135a4efc0c72089121602b80d5090a4b8c02b4485922e121463e89df006a027441089012176438412090bc93bf31f402b803513be245c04e89fb1036230ca6892e32199377e953811091e30c844784dab871a436a4efc9df18fb2984242c05701aa12123b7c1bb02d9121663e8057058a1dbc2424d65833646e2649c76b0ece1a8263ec91721221dbc01a809d1036230c48b8c7d29a2426a63ec76f13bf031c01a89171ede53fc81b49c1870e0e2c13c476f80ae1dbc06ac0d5233126be26c895d9166248e46293ba8edf1dbc02b82c505b246fc010891491e30c941e848ef806a22a604d881b11864eea3b7c2eb018e1dbc8198f812122424c438c69711e24e4a3b7c05705d606d43b7887102f24a4c7f2487185d600d404d881b118621c445493bb28dd22a69718f8e90e300d404d881b11864f7ca374853830a061c751476f818e1c7e17590328dd7013c2939419124602da08dc11b0af115061c394d4897b00d49f9839d237e18f401384d9275222dc09688172505059696481bd09ea05949de828908fa293a158c09d1036230c40c917d0a4a28d4101d1a104064f6202bc05705624c22242d4d327e50ac61588057090a0b3c01a84bd13f6526225ec9171cf20b1c195863d250205dc0bc89c0890b0ac40638e6885630ac402b8485059e00d404e881b118653444fd879722d9121602b82b1006a27ec063876e8563015c24282cf067202c41588a20890b015c24282ed018e1dbc16380c7006a4f7c46187ff09b218f49f99044890b015c167833900ae02c424282b1122e4262158c035011a134429189af27be4cfc46188c71182231440d87ff121620548da84d909ae05e43228541097a014c15885fd0aad12f603a8073025e155c46585fd01e20ac414387f4890b245c06390328563148c35388f310e219cc48d86e9090a0c6a02bc2b11d220ac404c80c701c6015c7cc84bd0dd600d402789bf103a205403a82a30ff618f448b871f10a521a66cd950e90a70ce475e8e068e3f1c2c33d837506f2110c34d82ef091e0fc426446eb806a013c4df881d102a01d415187fb0c7a0ce44778d64897b245c16c82ed21c251bc16383750e1600d46cb8d9b21fe149c53293f30ffe4992158c035056212f4a7f8917006a39e416393bb11861ffc26c863d065512f672382b1806a0ac4a7f82b10a4a245c063803527761ff446088c5069a45f440a8d31248112ae9dd834d8a4a230c46088c5103645f440a91b5234207ec94142b180ae026406380e305620d341638035013a206c461937b0c7a27ec06384ab097a5344a9244bd813a206c461870b0a7a186ca8f44ab91de3dfa1a6c03513f6245c7c789b91f190ac617682d929f20b1c1b88ce319c23e5425b84bd252a243c7ce405780ae3a4402b8099018e038c19c80351f32245c4ef82c705621fec555863d06a20d34177927f0dd62b7c8708e070a4e129c83b42b185b22bbc163830f006a1c2c6ef8a6b12ba209c096881b0ffe026c26c84d702ee03ce31e854d2495015e1878099018e038c01a80f3122e0ac425582c71536) (ReplayFast.packedGroup 6 0xb64169817706f6015c827437b81be050c260823b06e206ec1878d82823b0dec08e8f94922b197c452c9fd1229205e32f93f286f70dec07947159a0613621bdc03b05b2015c16987151eea33ac7d98ce901be050c386807f1f960dea38ac05705b20b4c7cf870d20263dc2206d41d0755065624584c881e703cc0ca90e1006a3e5420684bd8136206c461845da6a64f62206ce8d04af149401a834d04124f820cac2d900ae00d412b82c727e618f432f84d9116623140ca928102ee12f475c8ecd0c364f620cac035058e4fcc31e84d91166231445b88230cbe011c1ce8279004a0084013809903f2038c02b8e5119f63f0c99e91b5032a3f1c0bb81790e2a0dec1ba810b1ed612dc943829684af02640fc80e300ae047412b90fd1d221c3416c803509a21034940809b0e3a4ac431e881d0a9a0a8c36e881506f64a0c22e845725fd10360bb818721f21c3416c84aa84af0b6401a840d04ae205c940809b0c7a206c2c288c30d2e4f64436c61b1d89205e16c8177030e3a4c38684ab8f7a1464685894884af0b6402c870d0a4a00d41a6933f04ae4f6426c82090c7a026c95885851036096c6b8440d80ae3a5c01a84aa841307fc1048a36831b185c1d5411d85b2015c7cf811d2502426c31e8584823b1c3416c8179030e3e6c6708ce31ec216143de85190f4e196c95d8c5c81e7063487082d900ae00d404c811d04a20b1c0798f7501c6418c7358d391a7614943868a6506ea095c40d830f09ae026c9df854d02ee04b492640f3858e438416c840d102e197c4fe80f3121e3a92079c2c7008e0b6487088170cbe09f4124870d017614944e0803510da03cc0bb809b103220748be881514d62294187822d06e503ce16c805904a2438401a895d01e521b68c4886d09760dea4aec5250ffe3644532486d825a08cca8493be902f015c873440d85b2015c01a8fb3086e1e74206817703524a0404d8faf103e206c47088c3269e0eaa206c2c700ae3ecc40b8faf081a15340a3924c902f011c16c858b8cbe34fca15411d831a04748224257915e22dc8be8817114904760c690e11f2a162c7468035135e0b6402c8525006a04740bb809b2562206c12d8d6114c9047638682d90c7a0f6402c8525006a0234436895d04ae096c9588bd9023a06040dd91b91ff125760278525006a35848528a6510361ffc04d938909ae3fa42ec8d6b237121b631e82d900b2149401a8519246221b49ef93151182231412d917d102a3584920458b80ae00d48548ea7135e149401a84d1011a095c12d92b119b24054449913a881b134438e81811f623d920c6c18d073a094416c8057006a0b1c13d863d0cbe136445788b7116645f440b88c5081a162c4ae8d511ce641d46a78525248125761ce8047058e09e412481a729d6264426084670e163ad22c5c2c700ae3df47e1819529d510361ce82c7008e09e4013809901c6069c50a43778c26539a190c7bd0a321b8a0c6c18d064210342c58377006a136445988c5116e205c457917d05b24a040bb90490e1a00d429293d90c26072c09588a5a75e2294535437786420b6438684c106ee0c3c01a81a709b222dc40b88af22fa357445988c51d2214949ec80b90c26540a2c5c03509b222cc46280570b164eec83a458b806a136445b8817115e45f416c8057034e13046ae895d1d71103675e92811ee20b642c54321806a136416c809901c64a040d384c1133e31ac3868321081a43e40c08ffd112643ea206c8b3118a22dc40b82d9006a4f64206830f06e60a8c9d78e930c2a3a6a206c8b3118a4f643098525115e45f405c81bb12bd0c8638684c1034e1e9c3de81cb06421ad423682230796273c2064c6b80ae257487e499fa5020b6475e809901c6162e2c58f9b03023d844498f9c8b17338c190c70d034e13046c385850f4e1ef428c865b0a1631aa0cac70b27be3f4a0c6c2d90c7a06340ca858b06421c3436e85850f3a267c12d92b1006a026c40d88c31aee39dc73790cd1cd935de0d38a80933f00d404d881b1186267c81b9041219a40e24cfc1a7098235f2190c057006a4994292809b10360c846bb458b831a065431e82d902ee267c38686dd07b2161488a858b04be095c12d90bd01ea05cc2258ac88b1705dc2c590372082072473390390a4a18548dc804f1ad74f64408c1bb2645162e0bb84c110aa361c1bd837705460c3c2c58e891cfe3a0430a852527b206044608e5922fa4b3a2c5c30f006a013ca7080750c26204440a917d118a29ac9ec85271ad642ec85b867b064a162c4784103820639ba4cfc057209e466412d825700ae00d4046899f21fa3a5c2e585250239065631e82d900ae065475e85852135065631e8ebd1ee20b642c2870d07b205dc2608d8706f63e6c67181811ec203d4a14819522e1063631e82d900ae0264071818d222a457c92590ca9aef35ec6bb8a651d09499685c8eb904b64ac2925c2d90c7a44542908057006a02348cc825704b6267c74b85cb023b1344027811d00ea204c3ff80130a86135a8ccc057212d457e16c863d1d7a445638688f69d7b015c7cf418d8132038c26081a70c7a0b6402b8035031a026c40d88c31d7a426c865870d0dba1e746be825b25623a4474990cd1d3535f601a809b1036230c6be8e891cfe3a04866c61527b135f601a809b1036230c40f88e1103a205440c917d2562)))) (q (q (ReplayFast.packedGroup 6 0x6343fa80ed021a05dc08b8543108a45f404c80f10aae172c0b2883f101204cc0ab81f903710596268808d006a26fc40c804f103a20549d788b309b228d41f093b50e8e06343fa838511da192c38c815f21f903c608b838507c2232c46788d301e223b4421864b02661c643758164831b0a1c317935482bf26fc01a82b127e905669649419262504be08c807f8906476a02ccebd004a015c01a809900b2038c03f8eb91ce602742928871103220749da917d11663b1ca1984d90e8e15e42c18ae880ff015c01a84d10132023451a89bf009e04b44108819103a4ed4450917d102a22cc2a693af09b20a8c1f0863d0e8e01fc158812f217238046fe82a504ba09540af87f502b2150c187837906ea12740c681950b96089c22c81b921c2055c21a86bb08fa20c2113c10f08a60c2a0cacdfd1c02455c2ab88cb23ba26e418c915c831b05dc0c2810f08a6438203fcd4f0b6635449fa405980ae0164a808eb880b307e402b803509a2023451a89bf009e206440e93b522fa211440a88b3275e136415183e10c7a016491e815f00fe0564144818d217238048aa82550a9e1fd408b813310724774078847d090647820c6c81b118607e49ec93f51c221854713407f903a22cc26c874707c2153440c812d03f213442e581a9021e01fc85c82550fea150c08b8557119a04ca03fc81b118620648be807e82bf4ed401a89bf103a22cc26c8747146a20549d783e1103245f4027805709a2023438594ff22ba42e47008527054a09543218a6b016a1fd418c81190a860ed4418880f11d6057c357888880b300d44df8a35276a153440d88c3103245f4096804f00ae05dc0878059031a130487e852527b20ddc05a418d806a207445984d90c7a20549d782a3044d056653585250a4e49fc8ae407f8a4a4f642fd80b50c264a7ca734059806a28d44df881d102a4ebc1f088b309b220648be93b5009e015c268808d0e1653fc8ae90b91c0237f429382a504aa29ac05a87f5063204642a18159262500961b8807f05b20094169891505ce0b6401a8f8100b20614940809b0c7a206c4618195031a1464918909927be346a0cac69725ca42da0c6d2e5217d01661738089206500960c682c705b20dc432f82c300fe1c342078099004a07e40ca402585b201fc1b8818d088a0b1c17380250e1a015c19c804705b2197c13e824713fa01646e780350136207440a88192502134438e8747011a013c95892830fea0f8408b8133107e23b432587191d764fd493f90fe888b0b1c32f82c30e1a103c04c817702fe062c222819581c64cb40ca8374888b011c32f827d049234fc1ec84451ffe117648c91b8888b011c2c5418d80fe0b9c16c8371004a016401a818d0136206c68d8e791ab21494532418d8e1a0b9c20782d902fe062c7f290931b1a273c28c8493133500963868099088a07e40c280e31f02011c163865f086e27049968375222a02ec13e879d091600941248f991c8e0cdc8da9281249e207c40d8f9b11c2230c0c644458e1a3e0402382c70cbe10dc4e0911507b202ec13e8d3f05861e7401282491f323dc47238445236a4a0440f881b11c2230c22e90771f35117692793df1f411116207817702fe062c7b095191f350dee3d185e686e301fc17382d900ae0dc4169837b030a4a0431e88a525ca43121bdc05705b20b9c1bd8057212e111452b904e888b015c01a863d09b20224459892320e90dee0448f7c86e30dc475e8057006a4a0404d8819103a45f440a90fd1d2e36b46d8852528190dc603f805702fe062c7cf80571d2e015c04c804f21fa44145e48525139e20449dd41618322042a08ec1811fb503ce83d81811fc501fe079811d02c201fa0e5c1bd13e5058602b803502c243840e5837102ee12f21b8c87106e24b9489a43718e1a0b6401a84d10a320dc47fc81790e3a4a0404d854d0c7a206c1ec88c30f9e17ca1b8c70d05b2273c6c6849306e218f426c88b3118a11721b8c8ad0db9072e972913a82c30b4c01d82d909a20dc4386816102ee1c74940854d0c7a1b74231814b088a04420b0c2d3007613440b081cb06f61c742a6814b021a111600f91c886f7061c87c41cb8e1a0b642c287bd0a321e9c327865b056a342c29b850f0bf2158c6ce874a82c30b6401a81cb06f6026c40d88c30d2e4f64972816086f700d416c81cb0a4a0b4c386803b02f2061c7ff837b115e22cc8be88c527b207fc9c280b486f703d426c84d70c7a15341ec86dd02e6112c089437180ae00d41b88177036a026c40d88c3088a4b948ab437180ae43f402b803506e20dec04d881b1186111634b910486f7015c0c3910486e30b4c523407f823a03cc16c82d306e24384292837b0e1a411401d803501be050c1ba807f061e013405b882710361ffc04d84d702ee1534533437b80ae0224831437185a60b6402b837b06e21c34809904886e300ec83a8dff1c06069c06f814309820dc403f823b003e017c02e849702920f421bdc2d305b200d41bd870d20261114940809b0c7a206c2c288c327b224dc825444585a60b641bd870d2026149401a81770396412c0c088ef088a230c9ec89378c2a414a222c17705a60b6438690130ffe136431e83d90dba24dc18783731fb6111495a4937a70a02da0e5c70d0b0a072c31e861309b224dc9ec48ef904e45f43ff88c109ae17649ec437b91de) (ReplayFast.packedGroup 6 0x243c3cc47bba42a505a3ccc7bb0f322524461881b01aa214c4bf809b030e3a4a429d36501aa06d42b58a3b1cf11eee3cc89491186206c06a89d70f76214a4ebd387013e0bb475047bb8f322524461881b01aa15ac3dd897f806a3aba3ddd36501aa027404d82ed02f21eec73d49498a46035465847999292015c2918cd90f32230c40d91b526ca05dc877856b1476423a4a4c057005a148c66c87991186206c8da809d030a05e4477912f0ad61eea02bc4f300ad1eee0338ce7012a011c4c081411ff11e662918539124613cc8a543ff87fe1e5c06a8eb6880303d420093ac87ff0ffc793471d831225221adc35b12590ffe033890f005a0ffc4b8875d0e3a026c41089010ade0124271863d12e21a9c332915b12be1b1c17590b48ebb14b403384ed0ade01242718631012a03d4965802887ff00b435e83ff0a3e1d7438e809b103e238481091530b62283c8ad475d87fe1d7499e90f88ebb0ffc6fd88211202189c03394a50cfe339c29693db0b0e31743bd85810cf203d404a940f0e6a171c2888799275a338a1ffc02d0d4e15ac1ff8177030a05e4870875d202e28ec6318fec8ebb15ac4eb946f013a2664410879d120217d4363863d0b7a03ec6c68401071215ac033852d19ce529433f867927b64e9c39a859307321d721ffc97f005a026c41089010ad6019c2968ce7294a19fc33c93db0b0e16043dd859522b6090487081b5279e0e1c1cc839f0e320f4439a8a4b0bf20c8c1ff850113c2126c3cd47bb80ce529433c88211202339c3dd8ce3a1c209048ad47bb8ad606d45be8a7d0bea1eec1b783671b0d0906176824092ff15ac01686a70c2625fc0bb818502f217d4870879d133251bc4e48ffc92ff1a9c016856b0c2625fc29693db0b02019ca5286790c2615ac67386a71bf640848ad8ce321c206d438c85f499c70bb4a7e497f99ce06746c685f507121e740a0946f12fd33669e4933c9963248c765435b86b62782635c6171e99318e1758647261903ee2c080fa98bb16d41e8832301952f6644e88c09793066497e4bc38c7a2982195c665058e0caa533c09d28b6027c0198853142a3a02532c66514c301242b784e294af05e480c4a3b808e0bbc163839d147528f628285f89477044c01391be942b0b1c33293f293e703444e0c0411159205e16388168abb0b1c4e040fb81f615722bfc5070c3e15fc9ac49af8c2e505a4cfc63d2815157e90d84dc848f145432e870d09ba157c123499b8a3a4b523bec77d0e6907960f286fc932303d49d6495f8f3e38a24aec2e91e75254e1f182ae92931e942f3493b91f24afa49bc03f1301248e30d853a9233423c1758f24922b206c461853b0c36452a477c2ed05d6428a469d0df05ce423a467c2f718c5233647d92be915b0bd49f5486989fe1f2c30348439bb6465a41fc03728a920c66588cad07a1204601e89c0901f185c78548098a463d5a0e4c18703911f3e091926c8b4b1db42d247b582f2061c7ff43ab806a206c3ff809b09b2135c0bb83aa8e3b05e40c3901e8e371aaca3886dc8e331ed4a2746eb8ece1dac391872b29191aee30c91528c871ca451d462fa71a02722bcca610af117ee0d3839d08cd046e08d8f79030a3eba07bc56301ee0432222c39d0889040e081818702f2397a2d9cd2b030e35ba222c0470889168e2d1817f031640922d1d015030244da2c5c90f03ce4a522c2d30502e515e65e190e68abb15742a545578b6e1bda25ec1bd127627ca23ec47d030a062c83d447da0c6061c89b444589b2135c31e854d291510d626c84d7075718f42a686ce86174b8c7e7418d9036230c9ef40739d1a0b9c73c405984aa0632012c07300b20094185407380b201cc01280990756038ca808e912a021c3403c833915560bcc17b8035137e207445984d90c7a20549d782a324fe1a8c9538ac904ba21a485d43ab80b201cc01283ab1d221c3403c8035146a26fc40c881d276a45f440a88b30a9a4ebc26c863d054604b40fc822724fe366c097852722b104be1f0804f14d602d4144812e875701cc012950086f303d40c8817286ef28f475f43718a324a242fc87b124ad01ce02c802500e60c2e01a809d276a20742a688b309b218f418582d30e1a00ec0a591c90d46007c0108111254e0bcc8ff430ba76a153401a809d103a22cc26c863d05a61c3417b86dd0076052c8e4801f0222118c086424785ee1b743dc926e832b16dc0d491e68237061c0c58f7480e7009402c82471f32026407193b5006a027440e88b309b21d1c40d88c3102a065408d830b00e639144dc93170a46394a185cf7b0c2e0b0e3138aea80e700d404e881d102a4ed42a68583121e2aac00f8015009a0bcc17b8073025a377c2d3411b9c9a3f144878583009a2ba408d8072848f009412342878c2a1e8c1d54247a76a15340a38f9d044f188c2d141658a3236344e7849302c9065604c819501c63e743868035013a207445984d90c7a4ed42a685190b6e14a430f895315561c6c3688510832b00d404e881d1166136431e93b50a9a1c3442881a9028e1894926810f254e16aa0b2c851080e22b435a86da81e3142c2fc40ed8a463f3a02cd47700b2009475e80ed00ae3a5a076c2c700ae00d419c8a35137e04b440e88b321d20e740238035146a04b49da854d09a202344df8819009e094440e8815275e22cc26c83e10e8e)) (q (ReplayFast.packedGroup 6 0xe1c1c582fb04f20a0432f86950d26103c12881f30bde0e1c58782b7159517be088833901d20d9e0018d9284d3067c13441f383e606c41b341f39b1e48fc0888d2f06720f041db84c5008a145c3988727094607cc8d191f913ae0c143e385ef264907ce088923f06720f041db84c51b5e0b8c0f980a506cd07ce398872707120e1c5e081f30f8d275e1c48387134b2b1c567841d15c9265605a81bd1a11251e64b82a91afd22b66ab82db06720f0c1db82d718f60aa41c48387173a2c940528a9886cf15bc90c41f38ae6299a088cd8b1a0634bc08881f284af024c45641f399c214940f98257037a05e4a348367128e275c9c3809b1902000400289711092322a4a3c2d91022355c1758dae86cf07cc12b8179013e275c29281bd103245f405a804d07820f140ab81ed00760e2c1c68995128e0d9c4d28028928f251c4c04995932a26024ebc257037a07cc0bc88190a4a45f405a804d28d24aaa473c52504d205dc04f8819103645f44618a0f0169095e684825703e614941e083c504d205dc4eb8819103645f44618a8916ae0134473890f03e9239e473944119152d5e1c48c9a95131494a348a0f8376239ca208d3a93af05dc8da809f192a066c1768c7e91cf0e241c688e684af095c9728d1c841f061c9e4809a83e7083c04988ad03e6083c4eb8a0f03322a22545c1bb02ea170c6d34a8983e63422507c2691a3231cc5078d1109e63582507cd191a421cc43938389070e47e44b382f506c61f1c68787a503122d8c5ab841116d1178646085e093af083c0f98c631a11083e0f98389193e275c6c680970a4a32fc6ac85252342317463641f38a4a07cc1078cc7197e05f42d88cc311ba283c669420f87820f140ab81ed041d22b601c8c6a841f024c0de85250e621c9c1c58389070e0e3410780db00722a2c5448029009a02d48be88c10bc222b43e38cf11bad17862929440841f06f429280411ae2322c30b817d0b62330c42c88dd041e1784096854d1b5535c60de8525234245f44608d6b1ae2534470b4d7189e64bdc6f04d6b8a4a06f48d08d59a2fa2304a204cf1883a2a4a0f9c8a9008207ca2aec2f1008615723b7c8c1282d04466978d0307860f041db83c50ede04444188ce119e24b946d342b5836a0ad2678c179037a51a463d4cc3a2fa211425e41118ede362c6978d030221275e0dd8389071a327c0ba85c3198522a61e083b7078a0f0c418426987820f141c4838d02da4c141344111871204446c68d08822304444548cf11ab24a8c6408cb71bc2275c0c394689ab333c495182571a2133c667884f3007631ea678c4f30a4a0e24a3b8c6d18e6322c04b9393103226048be804d193702d40dd86fd192122a69518ced09e622a2088c11119e2338464d8d5919164aa46f04d598a4a1a5c0c388c31182206c8be809b013e0004015803305b202d40dd89d71ab219ae1c583870cd60a026acc3891a0a1bf46ba4c9b8a4a0e246368c9f197e32dc04b8697126e2304026917d193533c60128c6d04ae327a64dcd59016922a66378cd704af00ec04b8c6a8223095c454804f193632fc0888de0993714941c48773267e35aa454cced19ae33c464d8515267e148c67e918f19e9095e12b80251935095e0188d71197e095c4544d71871221c43b98d6b993e35660dd86fd19851dbe6c58d2f1a060e241c682f925ae356463d8ce11ad634246318da10ee606643b74d6ba6424be46d04d618c2e00c466b869726720104461812d0ffe531c6d54d599ab24b5c6aec4f318f5356691f8d9293af0e241c681bb037a34444eb8de49a770e241c68d1913ae383a0f9c1b303e5280e1c58387140534e6279802490230b14408411180920e1c1c6802d0ade0444089812d02ee490a695c6dd0f3a178a15ac7bd0569346e30284429a071e5c6d34cfb85ce363a675d3931036527a674c90f1c39338e1c3838d2325336604a92b699630e246c64c6b87160e349004c638342252262ec38b071a00ec9004a678366486251dc05b126d275e2e181749327068c4a4497f874e0fe24aec30107a925262de826890a706dc3de830105691eee08683eb0225118e17b82c70cbe10dc231827a8f33146493787b70db9196e32d874a87ff0bac9b2832b87624afa0a6c95d1e2d0496033890f024905060be9236824b0ffc0a0814d12e231ac033852d09da19bc9ed80950092260467385230d4e505c46188c7110e242c48d86e9061e1f2c4f081290cfe19e402486a7243a15bc530858109fe140431e86610d0a1a2436292bf0e6a1e7416c879b06e60494249854103e205a4089414d80ce243c0a64313913a39620a6c97101aa05344a488c31036299c9b2832b1d0505362918cd900ce14b4276867f12e229843328687029a0dfca0b88c3103646d49b281791fdd053629693db0b0e15bc04a80670092260467380f518ba05344c985ab02ee184c3dd414180ce243c1ff879901aa38ec1ff879910a6050418940098012003c9d243139e86330c46187ff09a213cc01889d309b2153431f864506263bdc29693db0b0e019ca52867f19ce31740a6852d27b6161c03394a50cfe339c62e877b0c4e16aa0a0c8531e8615ac46187ff19ce1344279803113a6210c26c863f0c8a0c4c77b819d0b7a09a40a08f1c8627148c35388c712164e044608091274a33041894853a7be13cc7a1479980ce) (q (ReplayFast.packedGroup 6 0x30a46618c618fce3182661c7df185531863f68c60817b125c05e4c258fbe1f946124cbfa88602da4eec48913b9327e25f8244993716f40ce85f28803171c2004c91819a45ba645d1b70352063494f94de98ff1f2c9fb4c6b80060392633c52f0dfd1e3e68b878e9413170c04b8a0898c70c049e54c5d908e45f425e4bc1a45a498a5cec06109da1a240414889806a134404685b1111220645014b69921e00544b74b57802a137a592c6172882230c46f888729250ec61d8945a8d97027c410881f120223848eb86ca95cb08049ba49138ec618ac4894adf87960f049374acf97122e143f28b7c958f0b9c8674a99808e0e741404a8b8d6618ea544c79f133129668cf84970189290601e929b010928ee0d280e8941f14b46804a038302026a4ebc04326c1275635890f4938b032409a80c71326364a262c1350d7a0324398872707120e1c26084c505de06bc3df84689327012c1638a0286cf03240248366831b06a40a3818c82c300ec0b042fb8a2e46c20b0c387071a050c0b0413585f604d46c949818a4a29aa335c03b232906362b5810e826b36bc09a866b138a26041c3870d115200944eb80c9132600d44ea818d1b69275606489d50135264e06b87310782264a4ebc0c901ae00d439883c11abe33ec04e881b11864f7c6ee89938d6214cc19389932655271606481a7138919ae279866b18f527560bf818b1a1221ac6d049c587120e1c26082f708cd26562798c6c83a7170c1c4838d03a5264e1938c66930332b406488b7834a49ea454c2f3058e197c13d43358f7a535a13fc67b0d4104d619a8daf019204d431e827f115231dc01b894918da26040a3881d1166136c2a68227192122a613f81350c7a13cc018894909b222a465288b71046260213fc65f026b04d4023827f054631ec2798031262a17bc6704135932631dc27980311292329409a94ff19ba1e5c6ba4993806e25246ae88a9819222a409a813d29fe148c4ca830f1325265663d88ad1b15264e92d8cfd1c3a076c4f04981826a02724a4c0c9070e0e3402094cc84ff0e2c1c3804704fd251e28e80cf236124de0d580ac91cf13cc9ef931f23e922b6154919c8bdf02542f7433580760cd2435c19712911f4e358851926d10cd606483350fa6338219acdaf10d6239c0648143071a0e1c08581a7066a4b946e34335915a0cd465248ad816224dc19ac13525c602c41e183c1066a0c0c45689c518d524de1e183c1196a0b6c63592e304ae0cd418189c4915b02c445648e787160e1c32f92e6915b4b8c12b486b81921b6606c851d236119ae04480c88b67035400144c587120e1c26082ef08cd0d9e0a18ce285f701249508dae83a7074c0ba41f38a2a4ca209acd8b05ba355a088c58f0d4503260888339019204d404a800303e637a417d804913010bee033813483e7044419c80c9026a000c17d81f2822715bc08941f383e6044419c80eb0cd60b9406481350006025403393770a5a13b44c0830f0cde00ac04e882110fa242c1a1891b059e251c0258dea85f7364c131c095147504d60f983c307820edc1e28831026a098c4dc8cf4826b044412b813484c7149469782fb103245f4131804f1b4e4b9463d42fb822234bc0648daf05ca02749ca800111ce342209ac11106720f0c1e0832d03e6039c1db84cd157e04446dc84a91a5d032608880c9026a0bec12bcdb5062a338209ac25702220ce41e083b707120e1c266813508d606d404a83671036230c06484c51a5e07cc088833910d61b646d0413586ce206c461881f11c219ac12b8d2f0f3a1ef443581351b410bee0888367104221f417d8d2f266636e21b3c66b04ae0bec69781110672027ca2885b302ee05e44c9836705fa341236cc5230db237ac0339377126e03aa064c25702220ce41e083b707120e1c26688ad0f7a11ac0bb8db905f619ac04f881b1186207c42e882110fa131469781f302220ce430d84a90a7a14ec1a48211042a149415181bb025a01bc06480e7010e31ba456c7071a5e16cc40d88c310d6148435884c5234921ae29d94410c36385a36cc6170db24f8464b806119d11b662928cfd00ce33a2064c533019245da2d9c66b04ae0bec2d981108cd707cc45440c993aa03222d9c339013e51440bb85b305fa0d9a262c3c302220ce41e0832f059e0cb212bc1111a5e363c25181f30672095c18183c1076e13141c583870db200f46aa80e70cd6275a36cc1111a5e363c25181f30672095c1e083b7098a03ac4eb86d715c519ae36c92e684af04440f98d2f05f60ce41e083b7098a0e2c1c68d8f0946095c55480eb01ce016c01d802885f707cc08882fb11520b846c742fb83e60f0c1e083b7078a20c4088833905b20d9c0bb838b070e0b746ab866b1b2600d49c3881d11660bec26c863d008e0a0217dc66b1b260e1c27982fb18f519ae02582fd0cd50bee17e865f1481057e279815e84af025443541f384ae07ca131c389071a02d4545899483e722b450782fb03e6044463d8d931aae13cc1318daf00822962533c4f326e122b608882fb06720f041db84c51a5e363c25188ac941f044419c8cd901d117be1c5838d28950d9e1e083b707120e1c266846685f707cc088833907160e1c02182fb01d20d9c140865f0bdd0d9e19c82ff06cd0bee0f98d9305f63574088833907820edc2628d8f1a5e128c56f42fb8086) (ReplayFast.packedGroup 6 0x47441b589fd293905360ff87550eb209d4082836506de0404053810709c60e84114870d08ca0f4c0a3825902990a7e1e98173043e2dbc76542998d862a1213ac759020e4f543aa81ff06b20d941b7822902020e846c683630d9e17d411b814d26ee39ec21990e4829b09d4538814d05323842078c50101e10a6614c84d506e1053687988ef029907fe114810703fe1cdc3aa874f0eb2040414f85cb0bea08dc1ae8b8516da2dd45c08b8709aa15542fe891f0ee21f7c9f3848f17110dc659b8b5b08422dda1aec5f50d460d7430f8370886710cc56e841f157110ce2198423154d0dc687283710866108c5e6437197ee107c60b4363a2de0d8c97c429f83fe1d643a793e903fe1d64083810509c604043a787550e4608a41c386a306ba45c436e80a70b0a4f4c2e3427596b2384459a41ff828e0fac8e8860f06e2195c13a85970b3e07fa13ac2c70d461a8413a8b5d06e907fe1f591d1020e040480885f5242e0b1c4b8846527ce1f0424785bb090a181c13a8a8103fe4f4414f8f4283ff2a3c0ff904c8caf0fac8e882c70c1e052c1b192f901c6195c334c59727d9195e1f580fd0d46019c355437187d6183c07e810123a2041c1c382f30a320dc41ec85f327ce16542a58ade86e3195c9f383cb14960dc4334460f8296183a5bfc65f0d45183e7d893e70916123c1e5846507d647441148fb30c1e1a8c13a8b7f06e9171e3e485c7170e289e75e8a2721cd3af63d187a12281171e3e490eb228a453c2e38f4896ff27840714a3585da43ca307c22902024f9c1f583cb091e122c7d88fb30b0a119407e810523a2041c09685970b3e3af4305860f05e6197c47b837513fa032c071460f891e0f2c1c387c90c1e14142838ebb0ca7092c32992588c1f123c1e5860f0a0228d2307c3870c1e28d626f8a350d0e13a251ad3ed09d627f416c8b7f1d7e3f148a98f4d227e13cc51a4b7fa09a443c3d1861916fd183e27f8ebb0ca6183c28f4fb387d603f4082810123a2041c1c389d724fa0bc427f85010f923ecc2cb8ebb049648427d9d1d1070e1a8c35086ab0ca6139c75d4fb187d60b1c8e84b6f8a0a341a5accb6f16b2108459a43718b2a0dc27bac6e11a164d72765c48d02d93af630590e48deb137c4b884fd09fe1bd275dc54b0f361cd26bdc769091e15025aec48b0ed60a742a0416d82da07b22c2c48d09760f4c12c429fa1ca0614835416d8b0a05b214ccb8316ba108459d429385320a7c1494a35805a28d2114c48904524f9a650c5dd0bb62bd2365cca11992049466845c785da1e945a044cf8f4a1b2a114c21f045212242e391b9099d171e28285c69aa7273453e85d714f527365428afb0bb22c1244acb391682175c59b46ab9aa61aaa149c10513990a3e149828e84c722548e040cd819a098a49dc89d127529760438c4d14ba35ea75ac15100c24e721a6c02d0699381e35c851082ab055470345c789fe171a752c583121e1bdc0ee8ea49d4f1b4c9b546f380621bcc4df4ea5a4f24a54744d189299d178629281bd016a45f42f04e83825a16a24d5d17d102a04bc4d547ad84de1eb2147c28f00511e4e3c987d49cff06d471045df8bbe1b2427a8d3a9cf7187c2db8583121e1bdc9fb806923ed399e195809e8e5b14049a44635805e01c2127c635049d1c96392872d0cd912b60d884ac8b8f133c20380f50b8e373a72cc3c707720b5a714c52518ba1a5a0e2c539038a4db21f9c5830a52051c31183f3121e089ca1f85a90ae219e43bd8735252a170493041958ad60652713c7ff23d91dbe9d2876e82730e4c09c4e1d891a131a68ccd19121d2336466941687ff191c1ff4d5d8cf22a2a661d297114d15a62b48dba98c313fc97992ac8f5f14046ae44ad8a3a0c0425646f985120cec37c47ad87d251c205ec29101791c463d687110f5d12d61c383e907a112c613792a6874f12d41d384b097771f9c5dd4c29998630a46308c2c9c2315e47914e0180c200fc90980830b221a24a244dffa35649f40d680e89bfb019c9bb94cb01d537a601f8de580c20212661c7cb198530963f38c2495cb0f745724ac785ba2b1a507c56b2961203630b880c839b339c507416182c207322f6c4750bd9356e0cc8d5a9263149c4984d8f8c42363a6f0c0f525b104e6240813881f7171407d426384c64e3a6efc1a929bd10de17984369a8303246a04ddd826a37fa4bac75f12e9375e294941e9b9f025c9594dc78a164b6a6d8c8271b5b206ca284dab839e035c4964d9d828e15bc1134d918092051c2b791d49b1f16dc9be4d7d837a35f26c3c0f50332360e2e181bb02dd35f6292804f26464f826bdc087189a49b4137810a800b060429381bd2396206499d8001000a21222adc55b1042153448093a29aef01848c04c5d91863174460465b805e0aa403a464f8c9e196a6b8c0d10005358615493b09abb1ae49564d59834a485a6aac031102a22cc91293ae856300b41584d3b92025182690c8a31a3300549504d118da60cb2684c67b206a287e37d86d3143d179e0bb85e69a0712a48754d018d4e4e8267dc5070db523c6451867b235a01a41aa94c911e12a2617586a715112ebe29392e881f301a407c84eb02522eba678c79f19c71e948754c4d8032481260fcc4b183e1f8c6264ce185ca52aa236c49108d908ee0a181a704753366019809c998f122c24b82429987)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378c0a58a8d1d5a42ac011911905be0aa45d0828f05ad27de08284e3002e0e740798677043e114c22a844113ee024c05380af046613fc4c88a571bc6052c54680e900ce243c89f4a8d802e12dc1b4836f0a820a4c34e4a57814e08cc0968d7114ae430483d9155204a3f1c01b8a37837a28dc0a58ec0946f149451b4a57846604b43239039216a3fbc7c58525037a052c7408031146f13cc51b49f79e9e3d043238f1a8ee312dc86e471fa38e0b7c78946e58072029a320c7710c1b04e448e424d8e8617743c183e30fbe5192079c0f3002e0fac1ce824d0a1b08cc03e836909c9093600b80f30c820fac1c3860d020a138c00b839d01fa1b9407982330c8219dc10f845308aa110422b840f07d61c7c28686eb073e026422a8441070e03ac073897f012a288c1e98a8d091a0932286c8950302061c11980990a1a25fe07585b301cd14367ef850d0e6d1c7e59f8b3b16662c7c39d83e30eea47bc48e813916851b960798641043e005c1f5839d01321f041c3860d896e0dae1b7860c83931c7c82740f38cee087c00b845308aa110422b849d025a1b94309823706d6154c2ca810501fa0e7427181c901e60f4c391d3ed061107265428a7f27a607243618033215d07265428a7f27a6026c361881f13ee41b2079c18703920bac0794553957229c42ee8aac86d71b94320801708a6110422b840f07d62a6c11b8ab715562acc55c8aad0e76135454887df15762ad42ca91ef155e0dac29f8a950aa60f8c2fe891f0ee91b96320801708a611542208457081e1c8c44a8ab715662ae455887eb0dca295a391c01708aa115c4ef87228dcb518c37247238cee1c8c08284e321dd1c8e320801708aa110422b840f27a24f4c52587230d862c2c57b8ad70fd61ce43c18423126a24bc490839312fe4f32391c677043e4412320c01708ae11542cf872313be165c33b821f08a61104082839d09c62a6c5558aaf15662ae45538aad15621d9429f874107021e0c26a93ff21564504465864112212a6e33b821f220a0bac54d47238b2e1d9c00b8723096e49e42a04723802e08cc1ce85970b3e026433b821f08a6115422084570e46123424783d30c161f0444a8945112a2ce45a08b430fc2459251ec30903e214c451e4a9b802e0e7433b9092952f2a5c0178e92952f0bac7948e9301a243e49b78f9a9527259c0748d71211d2a4655c8ab714ae1d040454a7380064472367d09305d64412242c4850d9d225644a8a9114e62fca548c5dd0bb62f9a210ca910842176c2eb8b2695232edc5dc85d9165d2a364c88401175510862108b2894e717645f54a5795722a9c55b873906c1143e28780288cef052c33b460d8c1a1a8a525cafb161a135457849cd80b6032a4c5c017073a0a4c2a084b7238d253601c93ca8f8333848e3424d870e15046ec824d005119de00b845708aa0ae411b859b01e2087c22083eb070e03f41ce839f0b3e16543e0894d099a0f2c247894f0d461a7c33b870e929f292c75d494d870e0fac00b82b9046e115c22a839d1fba167c4a687c1043e12dc34f86eb052615023e0c4e5096e0dac306c2950d31139672c84cc8573005c22a8457020e17d20ffc2b903fd087e0a5821e874327f48c0421f8c1a35ec00b845708a6351422a844109ca08dc119821f097205c41d085410ece347c712874f939a262a2aad2c709d913961f58107020a139400b844108ae114c6a289911cfe0e74256860d1af620cc22a812d14ae0b5c26687c1091a22141d089df1e5242fc4a7810314461d3c2aa84f305524482442c8850c4d295e00b845308ae295a306c01708ae114c3068a578e1a1b7251ec3cd1a0d288e52b90688f8312b4075406580ca1f024efc4331aa527364e689df02b629f43f58a8493bf2b743f58ad4939b2a343f58a9293172a0c56d815b1521254e53e87eb1505253e5378a7f04b629c24a5c5030a1e1b8a3e0c3c7079a1f024a2d0791e9a05e481147c1812a0a5c8cf474f8c6e4352272c51509c918361f583c7028e13321d0c8330742348c30641e989e607a239bc23709991c8e1f584cc8d9f2e0c5b985d716f5195e281828e8c3b1dfc243861c87f711fc1fd442388460d82307c921045d171e53d873d1505030e02d80c28b771cf43a18b8a8b0b0f8c9e64555953e2a7426a8a9a8a1b12341e9450989fa28f2242c4850bb2176c6244485988e17746274017802e051c265443382ee32844e64421976a17745dc43a189fa13fc3064371944643921b2c21f06c712340f8435d89160a6c2a04309843e3b2a13acb870fbe2e22114c18502fe3f7a0ffc24904f905360c481831fb5005e083814d0a120074281850d0202005c11981ff06124f942f941ff802e0dbc0a681011315005e0a68017020e140c26f8101045225144a7895b012e024c1b2894b083e1c347fc90df1e46439c0bc89de829b09d411481ff06ca0d641f5814d23a204041b7825106d60ce4083835d0b2e1a4434589fd09dd0d761b18371074210841ae8aad083e2b4a210cab7083e2b6a1d0cabd083e2a8a1b8ca95083e2a5a1b1ca6f14f629cc541835d8512254c1f1873d244509d60a3827507d60534082822903fe4744080836f242e0dac870870d0e16199423290eb21ce0f4c1ae8f3b1e063bbc79f861b024a3b6c6be943b1c650d760a590e721c23a3402b90de84eb0fac0a681ff06ca) (ReplayFast.packedGroup 6 0xa62129c0fd00461d6400b84550882115c1c380f10a12253c117c63109d1055e1b7814b046e1334075859525f2055c057422b82421a820abc28f0c4d04e6078898e80f701ec09c801708aa04841f58237049a2a0a09cc01708aa0fac11b807b02ae2cac00b845708aa08dc1f5807b02ae2e1c1f1801708ae115409082370b360fac0ab8441081e04e42ca836516ea2de41158b1c827304e413a825316be247c5c4848104c501ee00b845500f62c8400b845708aa2d442208b450f0604845a78739046e103c1f58405123a0e4c1178339099a11cc1fc422f8b36005c22a8b4902422d3c22b8b510e72101448f88e50bfa2494508891d237a0f8c3af8441168a1e0c1c080230eb2103c11782af04a216545a5853f1222156431484d30cda1c4c35e8b1b0f520d943ef8b52845f115c22a8b51050a0a2c6bd8b4d16a61dac3ef87710a8101ee08f859b0242005c22984550882115c1f5807a827316ec39c8b7680f7103c03d8a6f150a171c541835914e901ee11b840f02721334239848f00f60cec5968b2f16462cc41b587390c8101ee11790dd06d62e2c5b08b2d23860a2444c887506360c7405886e701d2039c387807b07a90dae1b58b2f0fbe2cc21b5c36b16c62ddc5c685bb0c1a10121b5c7390fbe2d941acc4051426470a117cb85165609d419d90dc8273103c1b78b85170e2cac1b58405123a0e4c8e18b5e823f048400b845308aa110422b840f07d6047c538813906de2cf209cc237163e2ccc5a08b3f099a123c5a187df027208ba126c48b06ae13320abc48b06b2133208fc59b0242005c229844108ae103c1f5811f17ee2e945fd8beb17a22ae439e823706de13348f7848d17fa2e543c48420823f048400b8453023e055c5fa824d0b2a2fba126c121002e114c1f58441179e1e0c11b840f07f6123412684cc87f72e4c1fd889711b21c4a126c36f156d055e08f8237002e114c22083eb049a2f345cd815717a647bc1b78aa682af005c20787df0efe055a126c11f002e114c20783eb0f0609345d1847f174e1f7c9bc892f10164a3223fc23723de0dbc54a424d8f061d0c00b840f049a10861fd8897124210161f18774849b005c229840f07d610841268404884308dc00b845307d6123c1b284cd17220dbc5434405846e2fe45cb848d099a0dbc55d4157880a4de208fc2370b36048400b84530882103c1f58b9f17d22f2c1f18783023e2fb43ef842108fe0fec4408b8f02ae05f40c0848d03da3c444f984cc88ff183c44b411f8b36005c220845317960e040908be90ebe103c6bd859506ca0a145f28b8f08fe0fec08f91328843166c00b844108a62f2c0908be90e72108c202c60f12690d962478601080a10041b2436b8e7a1ce4625422f923a08ba090c59f02410a6679490d505ba424a090c01701fa041c082845308aa11040a3859705320484334830907a60dac05784fd09fe1824826817d20010dae22a84570bea0da64d6811d830e0472090c01701fa165c22a84410e4604821aeca231e8104860908299002e115c011810701fa0e742cb814708aa17d4082844107a60d7427e84ff0c12440a1aec45508ae17d43ac86910ece114c1c380af1eea137c343866d0e4a18cc4a2860b091e319c3eb42978d9e3ca2090c299002e115c3b3810701fa165c0a384550bea04141f582970126025c090898312890a6600b84570046041c22a8298852f122c1ae82968533165c348825b16ea2e1c5bc87430a7e4fbc46591bd0aed096e5ba8b7d0bae2e1a10fc2e521a9008e083802283ff3ce43cf8f3481e700f40ff407d8fd62ac2011c01708ae1154229802307d6041407e839d053203cc057836900fa0dac33b823309fa13fc210825b043e052c5494421884213321b4c017020a03cc049829909c60e7410f83690dd62a3203ec07d0cae0b5a1b5c0f3002e114c22a8105015e13fc27e82990466008c33b845707d60e1c24284210b3e0dac39b4421891a123c442428f89fe13f4246848f0c2103ce14c8023002e0e7422a845707d614340798421090903ce1f581050532005c1ce850d0046138c079845308aa115c1478f1704b61086119859f02961a8c1b780ea851f087c00b839d01e60414271828f0aa5096e44a825b0841154e1f58299002e0e742868233043e25fc25b836f0a8219fc34e4299804604142718017073a03f4079821f08a61154220845707d60e1c05389f7146e0a3c03282990aa6292c9e986c302fa3be214ccef11e8a05f414c8552946f005c22a802308ae29fc57b85dd161927de51b8105002e114c22a80a70046138c1ce80f3043e115c78289f71e0e052c71784f316d630bc2ee8c3a946f005c22a802308ae08dc4ef49f79e1a3c143238efc851f332465486471971008e08284e3002e03cc33b845308aa27dc01180a7051e3d02032c3d313220c242da850500c90a3e7a5814b1c7213cc5764023802e0e7408280f30cee087c2298455088204b4119828f004643047a7907b006e02bc6b884ff1f8e26448aa8a372049008e0a5828f046627dc00b839d01e619dc10f80231ae23c6c7848e39006e3d4c7a5861b09e61c52011c23313ee005c1ce867708a604b4074802314ae424a011c9f7004619dc5488df715192a4614789f7004619dc2798c8d1519295e54b8bde851f27dc011810509c6005c1ce80fd0cee087c22983eb2282)) (q (ReplayFast.packedGroup 6 0x32b2059c0b306ce3662089d17d259102ce6c58d99026a0a044c980b305d6355a059cd8b050202cc6cc8993052a032409a809d1042242c06b80670a5a4ddc9c184ed061e36d411b866f0a461bb2059cd8b0166044c0e98da68227362c0598d9904b605dc1c3838d0092044a12dcd8b070e0e34149825b278e3674707429398f60a4c14089c5052a026c40c8281138a367467a917d0a4a29ac18781350502383c6ba896f0ace3f741758015052e18f47338ce885270a4c09a879f1b710a5e45189b316ad0a4e14089c5052a04d404d881f11c2208448083c307820edc1e282931a0a0baca488c7113723472149c1350d7a16c42f2854d052e0b641494297826a5244366863d09c600544518ce884b70a044e28295052e096c63942978502026409a89c5052e026c40c917d104224041e183c1076e0f1412d8cd71a1e14943d28a6b29220c3c63889b32439096e2d887310b961c9c09a86bd0f8e026c40f88e1023e0e241c38cf111c61794309934f0a9a096c5888c11182e104414cc22d185502ce14080c9190a02cc4b88d41019234546f9933d0b62207c47092a31bba4ee470440b3819233bc642804f1a82047c1e083c5053206ec0fa8cb11be64cf440c917d016602d418785271c0a480c33d8d1a85330e241c681750b8637ea14ac02d006631da140cd99019232b406e82fa845725bc00a88a2823f047c14a8d8a823f08ac140811f1b5e0b7c6ab42818456047c14c811f05b20f0c1e083b707160f141c382b90d260a7c14042b9823e0b641e183c1076e0e2c1e2838704f20a7e021883085330b946d742958e1a377414a811f05b20a6414b82930192359c1758cba853325246cc4297852e0bac1768d5e852f32941748cb4852713041494295823e0b641c5838710221c2c386855d13260b1c6ee827904f600ac31e8295190a31b464080c701910a566cc84c5052a333465b8cd3196a13cc26c87a129d10a5602b8d9285271cc43938389070e11a423381af0f7d0a3e298862103b62762117c0d12345048649589be823f36644a4822f0526047c09a828f052a048495f89031202208c4638cd927be265465b4121823e0a3c09a86a7019208bc090873107820e241c387d7052a191c65b8def0066266414b879d0f424cd46e84295826a03241e183c1076e0f1414a80c71061047e149828f026a1a9c117811f1326361463b8299194a4c3c01689990c7a1e7c7ee8d6e853304d40648a6922ea35bc31e86151199047e1478135023e33644108901257e18f411781210e620f043eb8fdd052f04d466c881b1186505c410890100661a9c4cc80c907860f041db83c5052e385c3d087ef0fc228cc2608bdb15cd0a5e09a86b71b71047e656822f01920114534828f026a1a9c8ba8ee70c7a153495f88ff11c236846dc811f0f3e177a14accb7138a358a149c0c9011208ba147c1211b690a1618a8527197d09d6279931484e3148c35388f911724e04481887f22fa0c544989191068a516423d800914a21e1c49e4263a836094e31588f3117a1932127c387071a19aa11bc6a71b6908be090870f04571af40d5c1351b31055e0d591f8824326e46d3411f9b7218544b78da0820f2b342088adc820b228c00a87ae81fb13cc018804f0a4a14e49b6936f262a230414483e122fa1be405a88650117120c08c91dc80fb13cc9b74065809e4d2a011cc530fbe315200bc1570046048400b845308aa110422b83eb070e051c082810701fa029c03e84b713be047c0328541011628f477a874f1ea5047e3b48d471c3237dc30d8b03160a1f7c583408b870e0fac00b845708821154090802302ae051c08280fd00fa041c4ef806501161ed4825408b896e11542208457081e0e1c8b8811e80fb005c2298455020a029c1ce810702ae008c090844108ae277c14c8aad14e22ae45538ab700fa1cf4045842280fb2ae403e8ab6823f047c4a98a8482af008c15c411f93be29ec5378a850b8e2a0c53a836128c6161203dc0351002136a011c14b004601ec1f58271046e139415f83eb00f60e1c00b802304e208dc27284b7052a04142ca811f0b361d642a0872b0cda137c27e84e8823f005c22b845508a608dc2cd802300f61a4c09c86270d1250fa08ec5c3132101ee03d8017073a041411b859b00461d641f58c93023e1334246848f045618c408e866d0b2a1bd208ec02307d608dc00b845708a61d642cd839d1926047c266822b091a0f1c07e8105070e047412786e11eea139c287411f802e110422a80fd067212dc2ca811f061202540ab8540823f041408f82370b36005c2298455045e259c26f86f50a061da41158515131508be00b839d01fa166c09080230eb2114c22b838729da04746498f74823b005c22984571a1614dc22a80230eb2048411b859b073a047428188851af6055e149822a823b03c44b8898f29d901ee2cd80230eb2005c22a8457073a1654129807b0a1225c4117826280f7005c129823707d60414229845502ae029c1ce80fd00f6047c2208387023a0f3414f870d06d20a5a08ec017096e1654082845308aa0fac11b859b02ae029c1ce80fd00f6047c0118759088235ec2a0872b0e16098c26f86f5254613fc18489910d96047414b42638e1a19b2129c23707d61654082801708a611542cd8157014e0e7407e807b023e11041c384cd23de0f2c032825306d2) (q (ReplayFast.packedGroup 6 0x7e409243a7831236221cac00301d10e4e42b887687031f243cd437b8ea21a6a1b0c91921e50d4e0cc819b033a132443784891a2d0d067928a3521bd0ace39d862b27c6192214fc49b22f50a4e7cb859b21a10a168cf822101950a061dd91a684e71dac1e583cd0ed22682138c6170b8d09ae31e92de84cb46241fa424b82a24e7210ed17f137d085e2e08e06841709ac139802883fb0ef41e441c380c213aa0c7c61506f505a600a80190b02152c28284ea82771d9c2d0413785ca0a1418a800121b1040641e886e81df1e2c3a640e184e2524205fc11908f2477205ec35304c901b66218c1d0502303c0778925142201b405f8be301c20404622842f017904061f5840f07be04041f3947116e22ecc12884150af9038605f8be30502303c6218c1d18721fc4070846121d5038605f8be318860a0460780ef123e239460e8c390fe2311439c90eb088e117c60a8b710bb60d8205fc06d18860a0460780ef1252201c48f88e5109e24741c98c1d18721fc41ef80bf01c23114875813716e2112460a8475238104de10585db074e1c44172818e81c302fc1f5838702022dc410581fd095e0e9c5cc847708ea0d046018c1517662bcc14f844b043a34f205fc42b017b04045b8406d988603bc4948807183a30e43f883df017a2ecc125806d17c60d040b49173173101b612580bd176630e460e8b19041a310c1408c0f01de24a440389271462249450887f107be02fc24f813b180631040708119173204dc60a8417188a1b5c0364137889e0a4c622842f16e103861ef81371b6e070a05fc4b321ba11dc601834f15e501b620783df0672127c09d8c0315e6113c60a8381082a2dc4052830d04a201b40e1813680db0ecc08c82b3173201b405f821701c1092e05e8bb31872307458c820d18860a0460780ef1252201c3f883df095e0e9c23a8341182a2f8c22390ea817b30e460e8b19041a310c1408c0f01de24a4403892714620e1c3f883df07d2092c1378be3072a12bc57284771732300c05e85a8872b0f7c0b493731731092e1408c0f07d230e460e8b19041a310c0778929100e249c51887f107be092c20791d10eb616aa125c4af074e0ea423b8339026e300c036824a81df307461c87f101dd0a066218c39183a1fc49708c43183a30e4140873f07be19d2140c7f107be103c2128427085210445f18b71188a30542048b9925c2247c49491e3100e45cc19c8af31882029436b830d04a20e520b4c42d188a104c2158c1516e205a4249828087cf11843d64293889a0a4a1f1c03b14b904ee1f1833906760cfc5f18af3183a114c1f392eb187a1cec09d84cb08e6122424681f9046630545cc8b19070204644ba85de8afb0a8460a844f18050ed63b283b511b615f22f2c88f0195177e919877482770f9c22984c6802f04ec00b45d78ed60a741e845cf80660b9c04e45c78a4a317429d453f8f3e185429f45c58d621c1c37d45758ac615d44f845bba3ea0c5429392cc8b3f0b74792459b862a43d22cac5950f823cb22cac7c10e3d16163b6948e8acb185469d92068abb1e5c73d429f85220a7a09cc7bd02710ede1db80f08273263c1db81388ab3076c11f4553873a35a423745418a4a18ba29fd4070a05143e34089a68a1b191c9788f890d9914269c694508a074e34a0441d5a3f6075451c407b8a9a01ea273c5f70a0a139424044398872462464f44e58eda13163b584e8896f50248bf9190890b18942db8ea4890314643de92491b4a17dc33c850515160084276447f98b2316c3f68c2687730ef41dc81f488f71ef409c446f85fa2a62234c0cf126d119e0db8e2088af14740208199235e108407442af806a1ef44c786db05b249ca150c289067e0aba0e1c75f0386477448e82a083870a9c0e184b288ab129416d834488a3187c73d9363121d110616994308847237c27d935f0bc5108617c83d4880b03746ac43fb8b8605ba1fcc2e5257e23e4481917d10464644000940887db0b7447a43c785be433a117c2f1045d0f1616f83c3855251121e0d42d0c69073e0e7819123d64af41e9432181ea06640208e2685af152430185c884cb0fb4125c29105ad07ce172904f03e60b7432f903283e70b8416e82d90642412c819904507821e743d987b920a64124125905103e6411c13284ff245d092e30a8d331a5e04fc46188df1532344c1258fdb0e6a27242e2856504ca411a1e0d049129635144198d331a5e09948238bc10f890996132881d102a22cc82683c10a9a0e74522814b1cd213cc23743c193a64b947344265806a34cc697809b271205dc7ed91b91fb237841ce8a9904ca2342190d045036a0c846998d2f1c420ede285928925750e36279804f1aaa20a49e0438b94b207c21c4c031211a4eba1b5c06b0d0613b21b4c2ff25f10d9e2e78d0086cb0c5447c8903120209c445c887f118e24c41a287e9282d0d6618a9208863718f497d4309a62a4db429c936f054a0aac460917d016a120c08c887285f70bac4df42bf8fc218720fec1fd26e90ae624b920e853f125c50242978b82181a14ac45524cd0a4e0b488b085031144506413f8a4646ea056c0d11209020e0db80ac8103020402f805d297102060408083058204fa0e9c5250a463b8a0d5c1ab0166364a03dc63d00f506ae0e981aa84b70be447b42378d4e149c45f41d39b32362c06480c71292) (ReplayFast.packedGroup 6 0xce40d5893f017a0d2e45186a10ef64a5205ec2d106aa0d2c05e871b154a2a9c2088aa887db019c9bb925101d50e3603391b2816f02dc29586b10e0e19ec45185c50da60074a0941c7837610220afc9b9215902de05b89b9212902de97180b702be26e475f415f8f8a02dc35e813502be071c10e925b1a420c3c88c8db11301087629584e50e121ed20e3d25b061e08720afc0b7038e1f1405b84f302be0b3c7d292c5248d071e1678d211f6d057e70a8d38816f057c16787c525c61f040e3852524b60c3c1c69451103245f496280b6871b26e474f41c79372393a0afc7c5059e14ac35e81350d621f040e3861724b61c1c690830f2766057c3a784f307da08764c0838d0439057e690815f0f9d071e16787c10f8a14ac35e81350d621fac92d87071a420c3c9d981c70e9f1fa44c08827103651441f9911a838f07e437384f3038e0fb64dc87d70e9e3e9a0e3c4f30a4a0fb40e347eb8f821f14167803324b63484187815f0f9e4cec40c917d13021fa64dc8fb882bf496c18780790fd226e47bd8d4b071a057a3f4c4f300664cec438881d102a26e43ebcfa7258a196a3e7c9b920d51ed63da925a838f00cc292804f26724f6446188c1118a206c8be8815140602d405b93af0232120c15281c68f8f069c8c247c5859e1f043e387c5009e348492d830f0f6e4f042798829102a26e432d8f328f8f4b8c4dc8e3a8f8b26e476f47c18a561ac438493b30d7a04d43da91ac8717228c034838a8f6f26e47a147b58cf6228c19293ab07174a548b8877b04fd03161c580c48f5f216c42c884722fa4e7a2bdc0610af51eb696384f0881b18f420647a9807210ba3c4cac71f0a0b847c14783831631a23bfcac7213e0b84852477592ee0d123b8c18118d11d9616e85408eb7062c0c08f648e0b0c3c3824619828e18623acc1831de51d46180898e80f7146436d807b0be11d3e6d688128c330bf439e8027153110fe0c5843e8b6b280c99d8fda895349f451d91aa842312a430c8c2083c7061ca2d8821103e21f442e84a9068a4abc10841df85ba4242079c1df03c603cc2da82c910cd1bfe68886fe8e9b1e343e1473b85da438a391c1470e45196604b80f5067202cc02582ef073a1cec8cd865926fd1d0e74582e11d191cfe0a38fd88e7b0e740d393a88e77100491589c88e73061c0c291388e6f0b8486f473185c2438a397c51926351cae3a393568e4f1f4438247258bbe3b42237d4f708dd1c8e2b794ae8b4316c4a5640df81be16821c9c6b525e50c760bf90e4838f0c741c981c68e3f36447fa47139fd6224c85641958a3215ac64d81948bb7153c2ed471181ae322a37dc13f22251be62e18d648deb061c375c46721ed1b862dd8f908c3b4edc30e46d19f0e514440d88c323763efa367d1130d9b0b7401986cb8c2a150233bc6771f8d1b0e06e8193242d10e631284388d6f29cc7d44157819e055c50e4195832a1a6e50789431cad0dbe5f0836f17a91a460cc927c8a5f53048e942178a5e085a341ca2722891a064218f8a8cdb14c43364677800645021e7c199200907b61e783cb03da26da33ac61b1eb119b630f85b7136a14642b4c511077b14642b483bc8c1f183c758466b81223d82334c2d925f1198e074916e8caf0aa4a2345fd8bfa437425390ce8c9b146c04985b70a621442324c7e316250ede36883b68c834d142f845698f6e15a21dec3bd24e110d63de830118c606dc01584348c5f18bc27f91ae8c670ba4318c7a50c2e510446188df110e477a317c19901ea4a145424629a15a16cc7c6461d9ebe16cc7f5460983761822220c0db0881183e7dd80d5223918360de88788c133fcc9a190c48c0f0ba4a5046038f921e8c582460180324c1a2ffc041133517f62518d028bd706240be8e5c8bd350542efc0911361176ea0a84fa8b8f156c04f45c18c2a31a22ddc6b711f604fa2dcc80d20fd16a617e92288b4b0b346de80e72861168616280d505e61c3432f932d06ea03cc8c3459b918604fc838457f97b24f7a0a5c14b07e915f63d18615286e4f622abc423104d0d96a5182e306c9152e09f87a30c2a50da287cea70b89136e17582e91e0505763b5815c8993191c96f44c785ea4f2a259c2f925f112be2528348891f1e7c30a89c30a750c260278525005e0c22244c56f1ab511be32f846e88f303d40248028870b034c061438387060e143fa447783e64f0a1d1c7571401055e067815682df00c426d4127a236000c7d3412381ea0104a43816f1bc207d41dc8123024e49d41d1810a88e317ac2f4847088eb1a9c2dd4223833a16f407a92851bc2273c8b7851b0082373c2fb80c10bfe088c1dc87cf03e911ce972909488cf4c441d4445f81ce273407540bf87ba02fc8e74367811a0d9c9d2444f889e05e4441444f92a23f6a1e3c2e9078d113635383650d8d04ee3b6813a80fb00c403e4449877e0f2c263436f86de200a217c19f12b910b697891a91bf110ae3b385a4884f000c7d54425a1a60c547cc43bd8b720ef220ac50b26b50f6e180846685430f6c1504413806a1362119c52b0a1d005e1198016852b1994514421984320a52204c61f0aad0fd6020900687d701ac62f436b8a560daa1f4c48f22f505661c2815887cf1c2c47843df80624fd21e6c0671bad0f266498662857b16e415e43bd8e5e15fa1d9c5011b8d0ea62918922824b)))) (q (q (ReplayFast.packedGroup 6 0x6ac00b82f7046a09bc1998e3109e64f7c4628edf1aaa2f82199cd391d2909be7898d391cf108d605b8f57016e34e474c423197622eec5de4017802e069493e4225844a2cf45e2841b179908961128431083e302a112cb5f08322d5200bc017031b050c084c03d020f0b346f24017802e039408381090f7a056e0d48625031a051c1cd823c8213005c083865f02120bf492980b70662039420180e5016e19c40ad844f0b8a08c411294dd15020f4c1b8415b816e0cc407290fb16122b0c577829309e613541bb841715f1042600b80b706620394083840301ca02dc929865f07b219c411a94dd06f209bc2278231044a18640848aef06622b0c56c8a81151e0a4c0ad84f31cb509be32f80b724a623dc30c826f0d1e43ec19880e509d2163c2c98ab508fe2bac57e8ac115ea1354149426f8662039438489fd0e36446c9cd867d27a108d607280b70662197c47b86710b8a186411a868f21f603942e284e90b262c0423f8ab4846b171438489fd0e3619f458040df8b0213a200bc2f30cbe0b1c45480bb01be1e6411a81a9008e005c07b423585e6197c28c82c707b24cb479e801b035203dc2b182350be5037e92980de845b1e4422587c281bf0bcc32f88a9016e037c137822d22023d6474d8d39229509be16389fd1a7e02ec26184bb1e7a005c124833707a20dd41109226845b041c17982c70cbe44541ec80b701be0dcc40b924506f22dfc1638373061e43ec79e8249066e125c4fe879d0cfa08b40bb826f066630d430a8f4c86670ccc7a084f31c710cce1998c791c66152c71f433389e63c92137c23918ca09bc01680351d5909be04d881922fa3e6c5358ebe8473185411c824391c613d42e04239805a00d47508c790a963aca116c67d09d6165c11f4171983630fc3f38c40821304241188225047205c41968a808213113c110822d02e20cb45674107886e090c86e85a921d6197c08485190db61acc35a850b245202dc19882ff0b4e1ac407283330dfe09bc08383a50815090e05b865f0212146436d87930d661ad42859229086e0bfc2d385a90d62090c199c449066617c220ecb1116261f7c3f08b0f082f1664580424381ca17b2084d253021248a405b843706620bfc32f85a70d6203941218403a1ba45b456183151f45090e07285bf06622c245888ac316260a4c3ef87e1161e2c042cc8af909aa2bba084c0b70cbe10dc91482ff0662169c2d486b10212039436d82430cbe169c2d48437245216e42018b01083a1c6c13786fe88071d9c28585990b2619f43bc801f26b904262809229016e10dc19882ff0cbe169c2d483eb0ca61ac40728109048743ac86e86ff04de10a2084c0e5066204243ee82430b7212c408390e484871bfc20b90ce821303942dc87670ef61924121859d0b320914084841c848703942dc87790ece13fc60f82430e6a1604853424381ca2bbc2dc850109fe1e6c20188b1028e090c2c984e90d1e1c1c87090ed224613542528ae08e0f0cc437f911b09e63a2a37fcaa115c60cfc56146b1807a0b348fe8b7e8be317c411885f8885310a4588441d883a2c0233ec59309d5169e27e8cfa883b107438d442995c610a4565444f96022c3c3f28b1285af172c16b43538132113a15ac19106a504e615a813888f31ce466f43a38eda0e8a1c4c4f307110f3604b8478855f146415741b58c460f3209cc1b5027111463cb84508a93148c9344237811e08da0ebc77903ad151e0c588e280db30dc60c87e700d912463ec84910885143e17087fa874300f41d089fd0cfa039a20ed0e5094a107461587d90fc230b220ec4a5083912363b487950e6a15242a385a68577189c1cb8aea816f02dc4dc87070a561ac433d850e816f1c1c35880b70cbe10dc295867b059e1bfc15d927e88bf123422f46bb80c219f21cbc7330e621aec83942779f7241ac0de901a8047008c628426d872e09b413b920e8e9f3abc8da8f428e6702f48ad47318c36203483c471ba24a1854891470995422ad419d8ac28d43500482c4649a52a4bb41e8441795c62b6420b8b108bdb2b8c3248b108b8b2b8c58787e7162516e65888b0f0fda2b8a20ecc13181a1074615423d847a3874122457194ea2a0c54285ed14ed11fe30a8f4d0e624492208c571021d0d5623f8c2518ae1f8c611434b8eda1fda083c9a5020e105c2148ac4865b438439987591e950a6e62a8c510fce308205ec37f0b7102de05b8093017a1f4c14d42d78c2e04aa05ec0b7095a02f214dc51d206a14ac35887070cf6287a10ec0410a3a0f5451d80aa817b1c1c196821d017a02dc049851d206a14ac358925b0cf60b5c14d86fe865b02dc049851d206a087403382d78a5619ec2e284f10f2a0b5a10ec70704390a46020819907a9087605b852b0d62024c28e90350b863422100c6171ce102f605b80930a561ac4384851d05f240d4685878d246902de05b80bd212102fe10080be817b0b3c383852b0d6219ec369925b065a02f405b8cbb043902f616780bd05221c1c29586b10cf61b4c92d832d86d60cb2148c33903561c1c29586b10cf61b4c9d988a327564a548b883e7119d02f605b90e10e0e14ac358867b0da64ecc92d92e3059e02f4072835505220a8c1548c8506950a46173829086ab26e4891429186061bfc1488a94817b02dc87082e70e0e14ac358867b0da617149d9925b25c6) (ReplayFast.packedGroup 6 0x35401d80610772105a142c03128e508a603d80b7022604e407d90e502fe186c2538285013743947ab8035030a112c04d417f894e186c7a191490752232442f844881f70ce40d587bd05ee1e9c428872f02fe14dc35a86b30746131203dc13902260ce40d58017016e3c2c841906b1a9a00d4291817f21ca01ec0bb80f502ca18f496f84f3252239c203dc523006a35342de8097270e31a440d861311864f7c07d84f31ce20b4c9a382812076193c40282e70a0e1ec403d417f867206ac17b82bc8273044c19c81ab002e02dc0bf813921ca08a48868285030a05ec77b42859e5608e601a84668453129c30d8f43229208a423383a9005a2324757885f01aa09dc6cf413982260bdc21880b70226005c19c81ab02fe0bdc09c82390a46186c1428f2a8473214431e8f571c3e4a0427982391d9104e66f3813882ff3c2c841906b1a9a3f6c29182af0c260ad4872817f270e206c46193df09e651dc73842b58a321ef417b87a71a161902157c035050a0c746344113802e02dc1cb8627056a4b5c17c8371055e454c14892d71d6e02dc8ac83ad204205f4256804121ca266c3d180d10bc63f0446e852702250abe17c829125ae12b402090e50842266c0bb80d107de0fc4157854b0b6240021f8d0291d9235f47e743efa29244fc205901a855f408c75f8d7d055e3f121b8c0170c4e0e5c839906b1ce213cc61a42b5a1f60efc1b880170c4e0e5c05b910d0a46113c87284551e9a06245be84a718420ea42a588c30b5a237c15a818f07e20fbc5164455830a31a401a90f0889f3cac00b83970c4e0dc41df80b7221a103401a8467030e440a206cf43227e061c1e5c19b16f90efe00b904c86e3005c3138397077e0dc40dc8b7c877f02dc00b83bf072e0bdc87d83cb0a4610342098f4d1dee05f42d882711dbe035471d803109e64f8496f88c30c7a237c6954413806a119c0c38944881b3d0c89f901b030e09c42338fb9005a035475743cba2923d5c8b18035030e4cec40e881f103622cc47088c3081a104c27994771d910efe1cb8f0b210641cc83c906b1fb600d429187708447068493e822286031ef442983010ece0efc1e58769099a30a215ec5190f7a1cbc0d1898f0dba0af43ab92708897207c42e8449a8fe367a218c177095510a600b8627095a0dd220fc24d0916281a20ec7930faa1e54288441b8a3200d49e1938705b205dc36e8d0b28bd105e35593a924d90c0604985190ea21ef40db83010a0e0af432786dc870b02dc7974375899617f461042af81a22c02142c2f7006a14ec63488c302ee1ffc428945d08f50a0634e86a30cf21de43a587350f62169a11cc7bd05ee1e9c42885370d6a20142c081c2819f02dc87a40c381ce2c0200bd0fb0472005c4748017016e030c14282af21ca129479580cf06722b8c1408dbe855f005c06182af128e3cca157c23901864cdc795428588d23caa061c017016e030c87282af094a0b8487893c3104221f41a4834505460c3c142852303d23a54069838515c611940434285a05205fc033852d050a48ec5b342afa1ca43c488682af1d2a035486b42af89e64f7c4619001103605fc8da40c38472005c05b87bd035e43c48868523055e3a5406980c3083a22aa157c0350f7a13cc157938a847343ec00b823913ea3cac878837521ca440c01a84030a4608d21bad103047202dc30a8375221a148c284873f212908e611c90fa881716c42a54239816e005c2058239128e3caa11cd0e501320dc411c84a505c2027c410881b10fa230c1a2830f083600d420b89fb282e13cc1bb80d326ed106e9a691bb227d08e68728239221a440c2918035046908e604c837121ca446c89f80d50f4608e2205c01708d23cac00b8469016e0dd420580350806148c20d841f0a1231a47f88181217d106e17e841b083f1854881441b8a4600d4a0b8c69118605dc3ff844509e6059c74a4417a2c6185429e84f302ce3b22205d149227e406c09f81811186206c0d3874f01a62a021bac01721ae43c406a80d706ea3a52201c0b722190f4e0c0901683b3035c0e682f710a9030e06987db28d6076406141d583aa24b21e1c4f311e90dd62798aee802f005c87d40738b9e21ec22a403785c20f4a00bc073016e1af409a801706ea100c53184ad21ca00dc86b84a507863ee47c68e4f05b613cc1548349137a4f7a1e1c3c311ce3a521e1d0ad1d5e0b6c1e14037a29244b48638fcf1d9200dc279870288073e7420580b700e61af409a801706ea100c18a90f1082e036420cc3311585105e291841723764f7c2798ebe882f23048be91f51d29102e03990d68807452489690c722c63f3c30a85250a76231475a88151d9213cc6b043759e5601cc35e8135002e0dd405b910d21ae3e7429180b7062a425416e94510a12208443e8455068a43943f787bd066230221e9ca1b27850e960198764855f0abc2a680f086f306bc312848086eb1af409a801700e602dc19b8523212a0dd47d38edf1f8a18542844375a1ae3cac3669102866f44b48638f5722c61b347e74333a23e3d1c7de91430d9a42c2039c8b700e60ccc19c81ab002e06563128194866714643de81af05ee342c46a426f8f46151a039c08900e508d630a878280e743ec19c81ab002e02dc878823504de3cac2918d3906ee14ec461881b00e64f0a137cf571a723b2211ad0f10672)) (q (ReplayFast.packedGroup 6 0x2060ef8f2903be042c0a1803b020e02dc01d877f27860204410887d0d764b9415184af0861077e08580b7028600ec06c803702c21aec972810705461a344d3852103be07f4463887d1e3a088416d90e484430d0c1a482211db612947724221862a3d5a0fed1bb1eb1077e9728431006a185463482350a1206047f44155862a3cba085c03725c61c3a06cc1df296e036436c81de81b300dc08f81df00bb1c3c06c91fb0d1a1a4c125805d01b247ec16a82c102a251e46268039012646c40d283e3021649d408684fd0a02029c229823b0ac209cc31d82b90e6a1c9c0aa41dfa1da059c79382212202077c32f82cd016e0e8487f82fd084a07f487d41df83be3e649e1882110fa088405b92e528ce0d648ac4221a1f2088488090fd02a20b3401a82e50f3e027469288210c7a2284520838f0452044c8704229894a10fa110d0f9220243f43cf82211af23492112c82104ee2062110c2bd05ba42e201bc221255200da110c037089e4b9400b4213918604fa108c6cd027e230c4608713103645f41dc8a0283fb438422484a505c2286c04f41f78c2a45820e8c03305d64d944dd938c832f149476f4037806e04de0a880611bd2487c2b784fd12c21a2427640f7a5ca440a051ca270f92314a01bceb5006d017e1498418806f00dc3e6803700be0286972911a80bf00dc02f8087a5ca3cca02fc03725ca091a01bc18d010e00dc9729146806f021c01b92e51ea900de04385b300be113c97292e31f9a4b9429280370142142486240a18c2618548b090c522d206bc16e9451062a208440c887d22fa028201bd0e7094a00dc18a916881431dd45d74087810e02849728f428143017c04380a125ca08447dc40a181624b949718228810f021c02f815100c24b8c4b592e503fa4b9478e8cc102fe3d5a043c44f00be0b949e1881d1166208448085b3010e054403092e525c625ac10983370a1a431a043c151010e042478a4087814602040a8844f094a1e84030808712d60c341f88bf717ae4a7c05088030449028e22787c901021e8450c4081a5ca439202fd0d3014603dc22783e301b200e40d281431c06377409b824b003e017c02e8081021a113420f823b0b32065a07bd0ed0b66054405180d90072113c8d881a509fe029c07b81370496007c02e810d0216114c223841f0476521c311859903ee065e24d8c28826f00e406c81a5014e05442308c4d021503de05180d9089e298c87087c912f5021e0a886250b0a21ac0cb80f7010d028e05190ed0b663e6207bc0d32661028e07b90fc810f18940a88197014608f45128086814716f40cb9429081607441108bd701460b2418640f782a20584a338299034e0e7c12780f71e4e0a8c1728137046503de0d3824f02a2519c01d86252856377c2b5828d01ee161401387190e5a1a54347863a846708cc04f93c307a644f2119c2a325ca0184410887d22b20d241a1852b230608cc1b5849d061e0d2c2c085870e6a27bc38087d90fa21e2c25a846a8533058401d844f25ca02c40a890e10f420a64083869a8533113c87084a50f920cb414c8a811622069c3e4440196221f2420087be822705444b5801f02250a6614c8b86889f4b948874085862a51448ce8819054645f4042804d2321113625f84b907a1112e292928a8893224c19644118d4e22221cfc39f082103b629280ec83ab339c0ea4431a8ce0a8c8b690c9085b29547e841d581a607521f1c0d9034a050c1f186e48853069c90e8049028e15bc4cb84fd09c616ac00f868709d90c0690980610601107e0a381a70489106e3b584ee882f14cc033867b13c213c4221849b265d104e526876e84ef21f4485917d00a907be0f78277151d103616f82e51e2d09d601882748817054431281972722386c22d89dd0c010fc61868f1515690fbe353842c879722d497843bfa3ea4c7ca0b43b9800246421d6d01d0b4244c21c4c82701710dd6073857a85930b2435d437185525042180c3011c0216444f584fd09d50c765218e6886031eac27e803f173a138a173c12d13d10af616f82e51e310ad616c88cc855f06f44f6428b8b222582126c67b04fe1a64151863d0711091e971912d07fe06348504213848e084c7c6424787fe08a67dc9149042704dc151831505ca0fe431e869d0cde246c483890d103620bc4b94211a5c652d20fecf4300063b7a0bfc2df0c8e11320b2c3151235052616f88cc827303aca40405585ca1a9c18a852707f204dc8c88931175e5164376828b2836015424388368227050c39e40b3867202cc32e82470ed61d9c34c40fba54601ee87d809b00f6005c07d8301130e005c04d807b01f60efc18085fd09964394800817b03662d9a07dc3bf0c36026c03d8428813743ec1df80b7221a026c87290f11e56030e0c28238813702dc1df910d01361ef487883a91186206c3ff841b1e55026e00b807b0c4e0efc30d80b7013603ec0618375081a0ea458088c301d6206c0cd80f5018205240898f331e9a0844266824d08bd044e9c9910281f7186c7ab9163030e0f2c1ba409b802e01ec1df80b7013643c42098f2a8137189c30d912d22c608440618b0103fa14b40338363083e032a03dc113096643ec0898017016e04e404b807b0c3603ec87284a702fe026c1148177030a03d40b289cf037618f429190e5094e186c1d488c910be084c09682851c76) (q (ReplayFast.packedGroup 6 0x5060a880dd02aa05dc90b814082ab00647fd90df0b62152c87b4019832649ec00c90f30d86050684790df05d2059a00cd2ef0032296c87841098146005c08481550282411a0bac52d00ce161c2c180c4828303442ff8ffb21e6148c35394c3028105568238017014604247cb8d6b1ff5042608490f302870be41484109821227cc0a181551186148ca20879720d50556443860721bd050e5e4908e8213148c373810902aa05d40a1944111862304443917d0c0e4684872818d837603fe29480fe8287417c174814282eb3ddc3198fac82ab3e5c0cc8523208e423ca2089d7118213fc8be92c323410426291819f1f2e411ca2088c121e245f448791a1003e360a051ce8f21ea005c05181ab034a14ac38580dd1146005427280a907160c944d940bb8a5613940ba40a3802e042405181d520de3ef48a686170a4a1c340c6870d0a3a0be47de804f011e41bc4878015084205dc05d901d0b624b240ef8848817714744ea8a088147005c08480a320de3ef40aa91490a4a14a42e1890f0b06007c8a88923118245f48d081bb0175028e051904682eb1c2c33d852b11460e2c00f832509221b4c221850b27f1028e0d58017021226e40ba870b0c2e1af42e5914b0c4e028c17a819f0a56228c00a84e5015e070c05341df8022155a0ecc5c3003e008403589fd07f605cc13c849304d9075605b90f2838714041f34175a0d63ee46b5901a82ab41bc7de8d6b2039054606e89c082130344a1a90f481ff243c2c185c3003e02ee308849502e9005e7928e8f002e03fc05d88d303aa26fa00bc02d01fe02ec2e5811302a2070c05b8fbd22621494027818b0b9e4a2c40c81bb22fa005c0aa92c92292407429485830212170c95240178e1a02dc01691510c2a09bc00b85ad0c461bda0e1c15121ea070c4dc9146838723bc9b2881b1186123c4dc914a82a342c405b90af11de05420c6c07b22a105563e7906e81ff3a3c05d802d01fe055437a818d211e411c38682f70a4613047cb804f03aa46d40bb81c3118223148be8815130202d418781bb06e60a8c31a812d047e43dc311801683ab206c46181c3827e43da0c6d0f3211e0bac0b3c5bb21ed055607f80bb019e00b41b08f970d9643da0a8c9bf1036230c857848f216503fe05d81ab022603fc01686f5022503fe07f870d03b2411a0a1c5bb20e103fe2918361208e43cc4df80d71b561a9c40c892d1ff606ec07f4113859e43d205dc143035602ec792410b8d4e261205dce8f02a202ec99e881b118626bc089933d1036230c7de85251246454205dc155058e042c0b3865f0e1a02ec86f818b236a206c461813f07e6452a0b3c02d21be47948794155822637b483783f32291054601681510c2e061c0aa81618a4631a20aac151008e033c99e881f11c2172c28f8617059e019c8a683ad2292258c0f28639141105460a881550217417c0c5810a82ab019c1638ce7039a336c1dd84c3073609920a8cce721ea14cc19383290e16019c4f0867b09e2110c302906a828706ac0a88f25028605547478187005a1baa0aace8f0286044c99e881922fa061c7de852528d24b248a481bb0df240720a8c14302a20b3c7a38125102e3d120a8c0b1028605440928155102e183a0aac187005a119c40b914e82a33a3c0a181870c2e0bbc99e881f10ba0b1c8df802121ea0c9c3859177285e099a0a1d04705de172c68684c10bf61e4417782c7102e53d43df4113858e1c2c1e4410ba36a206c2cd40a5977e2d1c0528abe8213170c3c740ff8302472a06cc0ff005101762b994d8806f009c954810a804f059c01b8027014100de06c86d9006e047c02e80d9804e042408580d9006e047c0a881130c4a16141bc41139e42437405b803525ca1c6c89681130a463e94634818102c23d8a089c52518d2058486a81811fed04260138f2101b2009c085811302a204240ca411382a2437405b806125ca1c6c089896b2141044e01a90cf158e173c2a0912d1036084c7d240d9804e434a069c5231f55009e0c6802680e70b845174027804e034c0398a631e4901ce01b811f03aa034c01392e30526042c84790f700e643c466a90de81a7009c06980d914c64b9479540d988e603649728f9c81b3036408592e3004e4b9403083a505ba2624a28882110fa0c541a2849d103245f45d781bb0c26146408981af0f7a0cd42fb823f0a0a16440e1411385ba5144410887d062a0d1487284a5221d036606c80d381a6000c083c0b72901036601392e303be440484890ff084a43ec0398cd521c102163238d80804f3ad4013403b94163eba013c167004e43bc0138f2501b2009c97180851f7a148c01d8143020e1b42042d2e3004e036401d8143020e044c8a880852165044e1088332821b18547ac408185ca089404e4027804e02049728f4c8103009c0408113021602dc08692e51f8904360a1803b25ca458c04290be804f020406c8221021602dc0e980370076047c35d92e505821a3434981fd134e512446388c10eda16042c3887d22fa113476f876d0546050c0d3839f007608a422d858d021a009c54581550e6a0d0c3d982d9106508a60dd8155017108860408143021611bc08580b7006a036401d80370442058435d92e50d1a10c44d386150a42142463481811ebd088606c810b016e00d4292816125ca10c430a86cd21b631a20efc70f006d) (ReplayFast.packedGroup 6 0x5a406b9377061e07fc109c8211216520c48d41ffa6ca424a0b4d03926ca206c4618397282d042606b8665178e0ebc08440d3802e05a45b480d31a3244120b3c34d2775034e0ff81ab01a62da47e482131f163f24353802d02ce1cec7d78a0b1331084e353852319e614a4175936503e2208440d863d1216230c2c1890f287e505c00a866f0cf2184c27186e924561f2c14b40d396d2299429281ff0426430c17d881b1186034c83e892322cd084e84982118d4e013c292802d05f60bac41088190a82242c8be8613198507fe5b48f2882d3005c0b441f1865626fa0f2c5130ae63f744cf85f882d325c488140bd8ace25bc7ee862502d202f20e8c76d0835072647b84e50f3105c632e911509ca157a05ec6550cce159c28a813b26ce4b42059c731017901be33a8f0a802f005c745806f002e4342037c01701660b3c2968ce7012a172c0d58bc727da1e5c03786a102e2145c02291751dce4ab434386850b1a1e348878023883a008a0b8c13900df172c95194bf27da161c3cb8bc70a5a019c2b7814714c243743878a530d0e1a242d5821b2842043ca358b5d185205c411887c908c201bc2ca8b1682a343743cf81ff03024032059c01725ee02ca0a0cd6b201d02ce0598151016e072401681d11f523dcc0c3814121b90746292802d041e26e482c41c993723cca0a8c0b3015207240f2802d0b6a206c461815103a207c47d589af1ee507c601685b51036230c410890b0b960d4c027844b0376083c82d905d0d4e505c30988a683cb3b647768d6b1e01072605480b31e4200b40e4802d015207448218187031a51a20efc1bb0895074610790588393083c7b94151a542005448790d681a706ac0e140b38356070c86b40a98a4a034a024ce3d024a38ba00bc017009206ac05481511d3102a697b81ab1c6202a40e481df03ca02cc0b382d703a1079629481e509ca19620f2c5231cf200cc1078e6883bf070c0e441d18a46036429d8007006623041898e84839302a40e88201016628540e441d181524a8c39184290c260726a0b88c3103639e49b28e9681b314ec461881b1406396a05dc70d150102a671880a925463a5a054c10b1d19012600b80bb01b202a400b80bb01b206ac0e4856f02a62f1c02484e30d1218f49f685870f2e339c0ef812503ca1d740ba836303a21a141b9880d0569077e2b7815325461e5c8408f55005a061c233916a83a31a2418f832306ae175c34392992975054e0e681530f8d07260ef81250f2e2f1c0f281c927da16042c387970d7a339c2e58049243a15bc27f81d083cb19bc49689e101ae0c3c48d890b118e04fc84241df83924fb42c085870f2e339c2e58049243a15bc95184ff03be07463ae81f10926126c0e841df978e01242b784e30d124a8c0338ce70b9624b41ad89e1063e0c8c1a7929914a64b1c1e681b904b22db47968579162a01bc58f411189ba197408841d189be138c28083811fc1072606b81cd178e0426024856f2546138c34286652a35036697b80d881f7505c4fc871c81b3036407d8109005a148c0e491e5041e41120e4c0d901f604242e581c9236a206c461813f2546444a0e4d2a308f9042629181c91da63b6c9518ee1021218c20e4c1c91e46299429181d10c620ba478941d19dfa136c2dd8f108393013c29186e72546077c78640fb81b206ac07d81c9005a47940e190e48393070c79181c914ca3c4a0e4c6071202231c086941681f706ac0e481c31e5a1c3407d8f30839303640d5802d0a46072411a92a321cd07260e1910e81b3074406c81c91dae3bfc0278523288223048be80b5037635ac37381e483fb1daca1f41e59dd603fc795416782ce243a0e4c5230d4e00b410786bd14c2285431e81c9261d077630994fa81b3077406c41df84e2510477c88c11eaa45f494b80fe83bb074405981dd1036230c37d41dda67a413a0e8c1d103ba06ac0e18f2a83bb06ac0e181dd03be28547c641df85d616ec7e841dd8356070c0ee8a15219204fc46188871786257a0eec02d05d61b2c88741d18356070c059910a838714a448785830c46139403581c303ba3a2432441678cca0b1c17789fc81b33cb4059c70d016502ee05d8167144102a65e38067012a145c022822f01a23b9c05492c701b1059e16780bb802e4bdc05d816702aa3cbc53281df005a14940e88d9d22d9074630a879f0b8207440c0871e83bf4a8c88841c38a52188c48785830dee005400e819f92ca31820b3c01701764bdc0d5819f02a2059a0cfc1551dc600b40cf8177030226347b6419f9fae050630a879f048502ee97b81ab0282067c05d81512546421a05dc151009e14940e1802d030e4a2c0dd81bd03be243c07f80150175077e951916883874a8c7ad419f82aa059e9518fd282834bdc071814102aa059c787802d0ade294c81f82eb0d9642220b3cd6b0c2e013c2928167005a061c94585c1037640c407f921d0ade298427f8a530c7a359486390e505d6133a0b3cd6b1df629843308f5d02ce1a14a1f8f5682cf1af42e5879f0801050697b81ab028216c40aa8ee31efe00b40c0861711c61e7c7eb41558356054629584e50e1619ec08286d3071505067d080191ec104261768ed6817702ec950902c817702dc4dc902681473df405b8f7e803326e405d40179d1e028c00b8109003205440a08ffb02aa05dc0c1927b21cd))))) (q (q (q (ReplayFast.packedGroup 6 0x2314098917d070635549e08583062e0ed45ee40138a4a35446a78012821b04340cb80dd09e6076445988c50d2e52cc84441d9858e0bc401884f309b218f44fe8988832f0374279903f1ad61dcc6c38ff482a7045c0a988b72215054e06e910c822f14940ff410d8a4a00c427984c881bb1494047803109e6134435393df12664e2c14287fd1186231c2e88887121652449c080fc8077440c00b807f007603740868093220a1474386927d1152197c21b84630eaa096c3a6410d821a045c7c58fc70e1a0be401884f30a720a144628815121e013492f8be0822f043401884f3022e430481c870d0b064e2c142807d0e5630c208bc10d009e023c01884f309a24e2c29c828504ea01f446082ab054a09548be87f50a86045c8258da302b1037608680dd05e20b1c01884f3121e09ac4fe40dd89e603743408fc881bb424c27988431b66384c184403b8076037488292dd133500ee01d810d8a4a148c7e4403b81ba1af4279890f002a4bbc3e48af103fe00ea03fc01709e601fc08682cf0049043603f82cf00fe005c08689b900fd043679481ab0cf614ac385819709a2006406f84e507161b4c08686a513de4f843bc88c3049a1c9203fc07f03b2005c0d582110452054c117870d09a61e5c04d916c845f1c3427984d30a464cfc11787970136414a117c70d09a620d404d910e82a708a488884f30a464cfc827803109e636ac9ef88c310361ffc9c384d70a9a054c2d1413d8af204f2114d1050f2e134c386809b2211084603f81d9002e3cb438684d30f2e026c798407f802e13cc012807e831b051c023803109e614e496f938b118618f42a6881b0c3247543ad938680ff06347974013809e023c01884f309a214e496f827500fa230c46082ab054a09548be801323424f0408b807e831b005c27980251dae005c0ec8f290422038c279818d040f203c161418d802e0764794821101c613cc10384f31e1a38a43b9818d1df1084626981ab042208a4770870d01363b92114c1f9009e148c279853904ea01f43fe88c107c245f48d093c10906046418b8133107233148ee4211842232741f942118a4607fe01884f3271601f42a6812d044d07be0278813104e4ebc5d693c083b3005c0ec81ef00ae3cba0f7c05709e6134409281ef0afe1e5c7858dab1dd507be78488351e99076600b80571e5e005c02b81d30062076427984d127be4b7c9c588c3118a18f42a68887102a07bc2bf82111a5207fc48780e30575084635382d905de16ec67186c883ff243c6478ef683df1a9c27993df118e242c9c088c122fa230c443803125be18fc322938b09a232f476e808f009e09d403e80fd23424f0449983e10d92120c08c83170f0222420ecc01703b2015c27994a909a2210c0928f1b1dfa15fc6d58ee883b3005c02b81d309e607646658ccf1dc60c2478f41d9806213cc26888430d4e4f7c78d8ed51946329c96f938b1186023c07e888709f6174436440d38b120eca00bc0d321a225c400b41058a56228c90181050cf619943fc8a5300d216342c7859124561a7c1418cc70e4d005e00b80d321a90576804835320ae06f4a3440d382ba034c747415d81a6005c4b88e9281e32da476440499c56012471f40ef8cf61c2c28d852b012645bc02081b325f2131c1af834f235a0574221850b0d7215d407880ef06f5034e069801725ee43bc0aa845121e1055628d931c8213010406e94c481a7034c167810901a6005c0d5815503b2038c3858019137207ba0ecc0b703b245040fec8a3003e0054a1541d98a5602dc385867b01be13941c586d30d4a27bc3bc827f0d320b1c31e8361261d05560aa80d28213034c0aa87b681a7005c0d580d303b204220b8c5190a5a05c20ecd0f50a5a019c8778ce7012a07640e4c70d27da16042c3864f03920a0416881fe83b33c9487781d921e6049482341d9a1ea20d40ec870d03f9076606b9377061e07341dd806719b614b467381d9035e10e20ecc341137e084c8794171812a16dc1c985110c3e160c20a410981a6005c0d58f25021205c40bcd1431f7a41bc292804f03b202d4a348827030a05e440d9131203a26fc2b5872f139249548a641d9837610248a441719f2e05c4792802d03b21c3417b904704221ef43d385371a1643c4110c61f136a0ef2108c70d0422026c8a242119bc6243c8a2801f002a119c0bb835d07f61afc2c541d9a1de08448788d95211e243c2ae82c705de005400e81a303b10846879821121e1086e30f943c82e33e5c79280e302e21c3410d912f1ba614644ad90e50b6e14a42b4421b8436411c0c2946903761024878421b805a41a40c284672289081e3868aee82e300b40b88f771f5a06142338fbe82e305c486f820705da41b40c29469038e451a103c9bf10422064480917d009e148c05a81bb0812451c120914a82e300b4897914105da1a9c3418998821306ac00b80d321ea43bc084870d02e207f604d90f682e3365424241099f2e43bc0848f2482d307f424241098c4a15ac0a3842b021212148a341098a4604240a38ddf0f3a00b435389990682081c8474109809e094450781bb016a209c40d8361137d034e0698017021104462919168821325c40d5810919ce14b403393ed220a05a4088858702e207fe1af8fe682d30b44088c70d022104260d59107024a412c7948797024a05a408481cc82d3) (ReplayFast.packedGroup 6 0x4e2a01dc01300763ccc009803b224a004c86e803b0e36005c269806d024a4f840888182824b14940934111811a00c427984d309a20f0c9f088c31182231440d87ff22fa20549c384d90ba613ec36086b71b9a372c6aa924080db005c279808d0026437401d871b0062134c26880b7013601e401283c3271608d49f0871518d20b642a685510a9e433c4618177030217742e9836d09f601b4072862d0d7a2bcc57887610f0a1ee4390888d113623b4440864b15a2097c1168ac880db1c6c0d5852d19ce019c9f68bc70b0e160433f86790d1611340a3806d073e043ca10873507321ecc23686428077004c01d8cb301df06ac1f9403b8026005c01d80ef021b26e489440ef9b8637040fc84f30a464f7c46388c1121645f40da8fa500fa04bc13a403b8c46004c86e801709a6185401d851f18d6255407782170c4604344498147034e0e7c53e87bf02a22c12086d0dd0c06433a077c70f160100ee30a801709e6188c0098031016e00ec07280a927c2230c40d87ff270e135c26c81770316153431e90cf00c710cc0a38553292a107a01dc013002e00c431181db0076433ca5e85310356051c03181a70ab2113425c84bf0bca035e14e83d68077185413785ad0ded0096291912c8027004c012803b01a245ba01dc025002606ac01d852d00ce339c04a81c880cb148c8b64057816e05c201dc1ab002e004c012803b00ca442c092805700ce228c7ab406580ca035c077904e81af01940869081006213cc06b838d039a06a40a281110986091409e8613073223d49e782d908e104363888f0c80cb015c27980651b563c2a032c06700ca3c2c06b9377061e5212077c56b00ce339c0e68cdb035205141dd852e80cb3cbc19391b30e16105a01dc797004b00940328f9c804b009400984b300ca00940098017021a442c97c82f10356042401d80ef218d0436032802500260554826406580261b54012c01709e60094795801709e600940868013035601947708129020105d614f8dba820302dc0d240658026005c0d5806502020434009801703561b9c0ba81a58a3214a42db8221141215720baccc902e9060ea3d88c28203004c31085b703560402086c01700ae060c08689b91dc5060e0d580170026015c086806580ca33440bac21b0c3e10244878583093606ec94a88250ef63a0a094cc9d0909043600b80571dae0426353852309e64f7c463890b270223048be8843009e09d403e87fd26da468408c83e106320c5c42041018a5226d424240c5a2c602dc8b040ada20a01fe05b9106802701fc00980ad0f2e14b406880c502524bf2056c07f116e06ac03f8013015a040406889c1039a130c1dd806719b6034449693770a5a339c4fa88b12312439c0fc8109034a0d4412287c90cfa16e42b88183205d040606885ff220902b603f8013287201fc009810101a2043405692fd09fa04a60cc806702ea13aa086c07f0026040408680c581a20314033804112c64b1c5e340c581260104033852d125a031409487ad241904363cb8012820301fc00980d1138201fc20281ab002e01fc0099061220627d406881a509e64394080902910863fc2080c4f3030629e2009c101002626e47ce41018026005c0d580658cf614ac385824d09ca037c3bc94a707150166292803109e64d0c0dd8825234204b4413930107e900ee29284f30c8e465c03288af116645f44628202802700ec03f8017002601647d080ed021a0be428e803109e6010445b8457084205dc0eb88c30ffe13641cb863d02023d820ebd3171ef50436076810d03ae3e7c01884f309a215fc9c58f6909e64f7c464885f118a205446187ff0a9a23040cc819707ea275c004812d09fe17342e991b925a63dea0ebcf9f02b313cc4218f8c821b042420282d91f3e13cc42186e080b301647d0410189a24f840a988c280b3040402c84570219054e46f85b11282177a086c70d05f21474018852309e613447b8931711861ffc26c863d0dbe1a942ef8f608203016408080410a4613cc0869317118623143ff881502a6243c00f804d13ca065c0bb81b11ed6439c2d8854b1fa9054e27984d10afe210c7af8131921e01340cb410d9efa210c7b7405989e6134445b8109080a224c16c8f9f107e15fc7af4013807601fc00b815300260164841804f09e638a434b81d72051016600b80dd009e1494047803109e61344086851d05f21c3482686170ee61a5c0df933911862304462813103f61ffc8be88150846135c26c93c1275e16bc2a88059062e1fd46d48158821b037402784f3021a38a434b902703af230c19088c4832f01044ab410d81ba4202009c01700fe00ec0a9810d0026065c2798041095a115c210817703ae38a41e741d7a0ca3f6c2d8857d2111065e27990871c521dcc6c3902c8027005c03f801302030b1c178803109e6376c26c863d13fa243a009c1ab002e01fc01d8153021a00c427984d11bb61364009863d032e147438684ad08ae3f9417c91150dbe1b741ec86a50201065e81e8e290c121dca009c10d09e6065c17c80131c521dcc6c39002832f13cc01884d90c7a135c2a6810d012613440cb851d0e1a12b422b91150dbe1b741ec83930d4a1acc0f681011fb6185c2c181d724424ce2080c70d0a4a177c0f7858307d2040430841978062013c04784f309a2004c30b87730d2e4ce40df81c11182)) (q (ReplayFast.packedGroup 6 0x2dc01894ff0de618f403c86191f1d031605b84f3137e206c461803129fe207c47086f31f6a062c1438fd680f326fc40e881509e64ed42a686371ac204b41138fce80c70ce401884f30a464f7c47389fb11860b8440d91b5018a3e6c99e847709e64f7c461881b236a231c45d890b0a4600c49c5854d050a18f44fd807902ee188c03140c59f5e1e240c6811a809302640098339009203ac19c8106809303143cb8049002603e416c82dd01f6069c0a38e0b0c321a245e340fb816e426207cc4f3006202dc37989bf276a18f4410854d10c6069c0a38553021e431c1c782a927ae491a062c797220613cc00993df1186206c8da88c71176242c291828500624e2c4fd80798bb2153c3a382dd0a4601e404686bd09a2031407c87610ebe0cf43f98e2281f30244a0a84fb0dde1bb43c3862b247103163a384d10ba6176a048c7610ec61bc2024c09900260ce405b804901d624b40dd8091018a11e48da881f10362174461839727c2319487294272105031601884f30a4627ec17081f3267e438a048c09900260ce402480eb00ce14b405b93988093012400984f3012202dc35e90e5018a514c287818b103e206c47088c3050e45b2048c03109e627ec17090e48093019c296809900260ce405b8dfd03b6160c311860b09e207ac4ce401f80263a540868019009226e43cb84090436126c294855d121e068c07c801f092a05b2024c10d003200ec00980170356024474989b90f2e243c02680bb01f638bc02485e11c5903ee26880350b6a2064061813d0a4a083a061ce751fb6227473940919d26024405dc90f00d6005400f852909ca04740cd83fd0d7e1922048c797012238bc71682711c55024605b8797006a040c2da8819103645f442288c3017602447298e630a4a12f2048c7970a46119c04884bd1cc902ee05b80bb1ce903062928e4e8123390c72a8181018100660488019021a004c2288e948033030c07d80190075030e0098e8d002e004c0868e691c623a640618e9a81f7004c74a810d0aba02460098e930076024407d80198356006207dc0131d2a004c74c812f0356004c0868091021239a42e19343290e079c2038e8d2686079c0cc80f500820624394813f0a9a04a4766861701f504fe3dd950c825f00ec0488143021104a609f89f9031d04260098e93012200ec0d58019021a004c7468017002638c408481891d3208e474d41099c5e39d40c593871036230c05dc13f1ced02460098e930176004c086803b002e0244071ce5b1cd209c472340d1938e4f02048c0d10bfe50e47348e5b1d3216c4048861709a21dbc74b40bb80263a5408680130076005c3cb80bb0dce042205dc0e3037204bc05d81291c6102ee07181b9025e02ea09ece431ca21524729412f825e3a8c737817b1cbd04be0a685eb1cd504a63e48a8502523b0c75487a31d9d04a69c3881b1186049473782391d89049616b941682470ba4693410d802604a474a410993723a6207ec19112b1030630a816081530f1c32383ca80b30164147403b9d16004e00b84d30026030401d8125000613cc89582850a72191c460917d1f26013c084827500fa46849b6828907c2120c527403b807604bc22880170026030409789b9000600c427984d30152043414281e90a720b64461881b0ffe4e1c0bb812301fa059c35b8917088a422a07ec0031a6a34dc07e8f72825f26e401d86210b6e004c00b80c1000600c427980a9271614e42a688c31b1e206c086938702ee17d437b829f0435048e86791c5030a416a086c0031e6e3cd40848ed88183004c06090d681af06cc1db92f8818300ec05b806d8a32086c204856b02e9016629880b71bfa126406b832e807701b401d8013002e0304001839500b2449c7d28109021a449202cc00309a60164350812527c2230c06e84f300621ffc26c84d3024a000c26881451ee605047b140dd8082024c0cc91af014e13fc091405980060374097813d00b226e47d5413d937204f20a0c8df0c2e16c4714817d0bbe1aa435b413d8282109a097c9b920b90376001803109e6134c0d586e70a46037402c934319ca1adc09e81e710860cc494c83eb1f05037637384f3025e03740848e2920b5030600990d5002e004c01d806d02a21a8406084ad08ae055486740c189e602dc01293e111861ffc46288150a3a010425690cf02aa0a440cc8197235e0bfc02680c10aaa258a0aac0b7004a4f84461814d1fee237c2d885e30f4643720a8c06d0076004c00b84f30f2e115c7c98ff71c52410a036c01300da43520a2cff7009e134c09284f31b8a37240e2912a81bb403406e900e827b04bca8283f480db01b400990d680db004c00b806d137213cc449812f000602a40ff412f8006134c26886b7084e15fc7b1406d802602dc00b803b128e02a40ff806c825306ac077c52909ca0fca036c01319ca03ba01dc0131e42004c01d806d002e449427984d3025202dc092933f20b104a62798025267e410a036c013007603ac00b806d00263c82036c4f300da415c09480b70006449c7d2821f056104a682b803109e644a429187971f4a013c1a6815d27b203fc10481de80db13cc036811193724fea036c4f3016e01e403686130f2e0442036c4f300da2baa088c0a9267e4f8469b8f731182231402789ab27f901b627980310c2e417469b85230f2e3dcc1ef93870bb2) (q (ReplayFast.packedGroup 6 0xd4291800d1cd2083c749405982560b5c4364049801a1af409a80b70092326403c837900f2007c19c805900d501e605b800d009238fc01a801f1d8601e402c8e530a4a3b3c36686151d0e1cfc06c4079816e01240068ec31c7e007c75494531036230c02c8e530a4a46ec7674059816e0034a4c8049809201640d787bd0a321af409a862509cd0166024801f06720164035c0e502b6065202cc01f00920ce400680591d290126024800d1c610126024801f0a460ce4006803500ae03940358e9300a60ddc284873f1cf101ae35e81350a521394487862300d601a4226841e80af00346ea405386ee0362024c00d009238ec028c6bd026a03ba024c01f067200343a193c31042206440d890b22fa230c0248e95121e01348c88e468093148c29d800d036a0dda006c013067213cc05b800d0a32014c0248051010606dc21a87bd01d222cc49c88c501da14e2028c04900a60144009833909e602dc03c80ed00ae03a48d58539118e231443e8815213201fc6b080a280af02dc029807901da012400681ad24fa014c0288013067200c427980b7043a0b6429c8057271501e6024800d0d7a04d405b845100ef146404985290b6e14443598393035a188420a89b501a5014e02880530805015e2a688c3118a218440a80772131014e02b800c809301241c28051801a0124009803109e6148c4738285271618f42a6805100a60f6c76b405380a20034009833900a637fc02980510026239c00680791f020b6c7ca407989e64f7c4628815118e21f446188610062148c9c5854d11ce3e0407c81ad00ed014e028801311ce014a028c013001a01441b4866919ce1af427993df0a4600c49c588c3118a2054430854d026a06cc06b864d212a01de154865b05ce01da029c0491dad0036029800d00f2004c16c8049067208741c2407f85520b6c13a8fb480f3012400988e705b20ce410e8ed680a7014c25680b700f20124797407980a612b4028c01300920ce406284f30a464f7c463890b00a1014e02980b71441014e38b805300f249f40bb8523050a18f400684f3128e147416c829100ce243c9ef88c30a460b64268904d0c2e054c80040798026003427993df00a6251c28e8523050a18f446182d900820a441ea817700f20b6426882db20663f9430b815280a7004c19c805301d613cc0248797040d014e29184f327be231c485804900a306d4795400d80a2014c07d807f009202dc00684ad021d00360248013095a02dc0e9800c81f7004c473805300a201242568ed680a70144029807f01f6149408140fb80260ce407d80e9016e012408791ab09e614e446388c510fa205408380a3816e1af47da80a306e23e3a087c4f31e1e3b8c3b98e2903763bec07f8f5681f71af409a80b701f61494076810999fe0fca07dc0fb09e614e4462881500260ce405b84a90206041e6b09098820702dc7d040fb8092004c19c84f30d7a04d405b84d31e7e03940778aab1eba026c3d186d715e1014e00984f327be231c43e88e700a2012419c805301d23b5c8d580f99ee23e5432b8f8080a7004c47380510d7a04d40778f9c80a3014402980f8801b02dc01881f9081e13cc29c82851186231c462863d10c221f440a800d0c323c7a028c05100ce012400980b700a603ec7a8913920fa4f1425184f3016e14e414288c70c7a21f41a4834505460aa418790c313c249f417f827b04322f5207dc01300a6014403384f3016e525c4b48617118e232443e885f00f2128c8f4405380a201244a3838480a3004c024852309e64f7c4618861118e21f4462881500a6014407cc4ad00260ce4062c0b70271014620782850c7a13cc01881f908d2003430c8f12801b0aa432d80770692003402883dd026609843a4883a80a7014c03cc79721c9014e279801327be232442f88c710fa01243cb8079018a03e402980fb2126412c8d5927d05fe128c1b740fb81f6128c1bf91e881f71a44819405389e64f7c4628815118e21f446188610552511c4be865b00ee0d2402980511a620f74099849f23b103e6009879700f203e488184f327be231440a88c710fa230c42385230062053407d807500ee50441a493f10016014c02883dd02663f6c41c814f0b62058c698808a81f713cc29180312716153c9ef88c910be231c485887d050a1d1c46184d101f60d1418789e10376040c1bf942682073f6c6988d2d0bd103ee0a6884709460cfc7ed8091029e17a207cc4f327be231c43e82a9288e4132062c33901d64ddc187834509463bfa03cc4f300264f7c4628815118621842918031271614b4024833900f203e406281cf07d903e619c80b7297d031627993df1186148c142803127161d1c2688f290a9e32ac65785e91dd501e62a680670a5a0aa432d807727e20034096830f04c248ec08a40638a4a03140f44049802602dc024806300f203e403c803109e602dc35e89bf1036230ca7f80fb11fa028a07dc4f3006253fc03c80b701f603b40f440fb816e33fc35e8135090901e601884f327be239c4fd88c305b20b841d587bd1f29018e0318049016e05c488640638092004c01884f3016e4f7c4fd88c305b20b841d587bd02e24392024c09900260ce405b804901ca018c03c80f99f4203162798525277609d4460833b109901e601884f3016e53fc7e484f3006253fc35e807919d6028a03cc0c509e6) (ReplayFast.packedGroup 6 0xce42ca83070456015c7cf403b8006005c19c803101ca006400680631f3e04d414a8a530cca13f42728047240626e433d858f0b221634082839700762c0a023c3390662011c02840638032000c00b8339006203942ca83071f3e015c37390971e5a1b3c056405786720cc45518047862a444201dcafd14da2bfc1f282b280630034018804512de003401889d100ce228c00c8003002e00340188797026a008e19c81570a2e14b404a9175178e4fb477386510d0e1a141d1910f0f1a16341cb80228063019c0018017067200ec07588a3006100ee03388a3001a25c40068bc70cfe4fb43cb801900ce14b467381350076294c2c3939b0b1a011c16582830d1a25b488780cb03ee51ac245829a808f000c00b8339001a00ec529852d00ce4e6c3328019251d00ee5e3867f0032000c00b879700ce14b419c8595060e00ec72c868d065e443ca1081f717e100ee001801700320ce42ca8307212e0aa43878ba280630ce4a404019a54600360018019006200348798003002e0ce42544031800643cc0018017001a04d405b90f50a460ce41498f251f2e365402793c1077e209c8be86131036230487b91b5137e46ec0bb8737090243ba014c00321e100660018017001a00648798003211e000c0678003002e0aa419c8f97288a0b6410e401983aa004e84782a90b3e43d4a228f96801b000c3cb90f080131d4c28a852d27da498c3c68545113e1722001c0031d2a26e400180091d31000e004800d00260ce40018019072a00a48b78063009e00ec7ab806f0a5619ec01884e8807713cc2928539118245f40e391a08053004c19c800d007600660098003003207e403e852509e614e4460917d2342046402793c104ea0ab415387fd026620e46d4808a8033045c001c00d00260ce401483950032000c2798aef0e1e228c33d9203009a00c47bd861b1fa100c601884f30a7a1c5457588c50c7a164c40a925d0d3d006602b801300320ce4006802900060024294861f0b6e26d453380c913723e3c023855c80af004c19c800d005200ee1ca84f300760aea024c6171f8900ee19c84f3022100a601480090026003419c800303fa3e82014c013001a0ce40018f9b001a0024009802900760ce42958003006213cc268867b114645e490184e501be0134024853d1ada1c5446088c50a9e154431e881500ea0a8c93f869f023e164c3bc8a2b186627bc1c189130c761df2024c6151fa100ee19c80031f4100a600680130672000c00489b919fa042200cc00d0092004a004c01900123a5200cc0190052007c00c8339001a000c035401f921e50fc026866f232220b40b240198032007c01d82f525f2002474a801900ae06ac05d406b8012391a02bc0091d260024086805700d6023c01486a70a46134403985490c2e5104730876f118e23044878529287e160c2d6890b22fa013433780b525721ba2039c009021a134400686e701862304092406b80121b9c00684d11c8a04f472640578032007c4f9803a80ab080475f402980ae002600f8013067200340048395000600a402a851b0d4e13cc0188523271615349ef88c3110e239c035804301560b64364879d1b763e72035c01f00260ce40068009072a000c014805514ce239c2288f8c80ab299c27980310a464e2c9ef88c5102a230c3ff888711ce01547cd854d2946024c020819901ba065c07a89ff014e170c02681730416111c7c24029801213cc9ef88c5102a230c19c88e709a600a48b786768053000c291828509e600c49c587470ffe13442a780291ed604c406e402999f233dc2ef86ad0d5e23ac46b8fcd0b0615dc574400989e600c4291938b0a9a0ce400188e7009200249ee85ad0b7a134433589328013015427980310a464e2c2a693df118a205446187ff1182239c0c984f3012601040cb80f5112627fc026800900521eec0ac839d0b5a092422e405594ce13cc0188523271615349ef88c5102a230c44388e709a23e6c2bf94a31ebe268c7b240498672000c7cf40478ad6011a00fc0551c62003400f8339000601540248523006a01ac17286a72812140c410881910fa242c8be938100e60c541128baf068a081463a40739c8a186c72a406b801a3a5c02ac0490dce00342798013067203ac9fd40478b7a025c0ce80f5008e37841c887bb13964a1c1e840518e1e2b0a024c00d021a0ce463580510092015463681691c7501562e581f90a4600d402a805705ca1a9ca0485031332208440c890b22fa24c415f8bae80af003474b4055801a0ce40018c6f02d2393a028c00d021a0ce4635804900aa01444498e3a80a300d402a800d021a0ce463580490a46224c028873f06ee14242818e8480a3015401a800d021a0ce4635804900060144039831527861504410861301fa21f44844055821a00342918339000631ac024805700aa31b40778e3a80ab0c5429184d1006a01aca04850310422064480887d121645f41b3809119120152035c00d192a03bc76340579c56394472684111c8501467158e511c9a042c724404989e60ce437393fa801b00342568048801b0144024800d00320ce402b8662801b012402880b70d7a04d403b800c80a30144006c00d1d290146035804900a21e5c19c80e9001a14748d78e93001a038a035c049095a0062024c00d016e3a640358049001a1af409a81011d2901ae0068e310092)))) (q (q (ReplayFast.packedGroup 6 0x24172800d002a030475f8e7100ce078c8874015800e149400c800d0f2e243c7268e45002a061c00384f709ea000c00b801900120b942e34007800208ac003801f003a00ba00fc00d00b1006e1678000800f14ec0038d910006005c004801905ca230c40d800d1cb647c40144007803200a4001801700120b94006831c8003003400d80010a46011a000c01b0006005c00c800905ca00c4000801f000e25bc7ee802b0635007e0068003002e002401181c2800300c400d8001003200340048003002e007c7ee8b690c7a0fe4727401f8006005c00482e5001a015400f8e4514863932018c00d192e00c473a81c31d9100c6001801700120064172800d148603c4761401b92e21e5c003c02f00030034000949b0002000c00b801900120b9400683390a1214ec01888c3118e13e42d6881b110e21f448586c70d92027c3a0879d0baa05dc00d803b061e011400180170032026419c947c8003000c00b801900120b9400680511186230440d888722fa027404f8001000e05dc27c85ad0d92175400d919103ca393200dc1e51d85001e001801700120b9400680511186206c04e8007011a006a022c52d00ce02646fe942100ba3afa01dc003002e0024172834304c6246a018c003002e002400c8503000e0234006801b8ede3a6200cc019003500be00683768037003474a40198036003400c8e3080530034749401993720062011c01f18dd006600c801d801a31ec0e1401993a2006200dc00d0f2e0074718401385c6004a006c00d00363cac97b801b005100764e88777008a002400180170d7a0b3c2f780228037003400d89b90f2e002400180171e5e007c76b401b8006005c004801b003a26e4a1f879708a205a43378deb08ea33b200ecb69003726e400d89d10f2e000c00b833900121af4387943f0cde0024001801706720cc4149805f1802278c4f380e90c46224c6028535003a007c87a401d9f6e3ef47b385b11115006e4dc87970036000c00b8009003a007c7cb401d800643d200dc01b008a145c27087970012000c00b8339066250fc0e186870d0a1a241c3837d04ae2ea45ff8c0705520adc6b78d7f06ca337200dc7970033000c00b800906721af407491f92346011428b84e106720cc41828459287e1a1434486fe80272c940c489da801b02640048003002e462c410887d05ca003419c801901ca0074009801b0cca0a5452984fd0a021394329910d114619ec90180690b1e1a6434f811f05460a0c91583430fa21c1200dd18b103a205440c917d104221f4172802d005e228c00a896f00621504059801b217e1b2c8644031805a3f1429f8fd0805f462c40e8815103245f4410887d05ca00b407690c70a0651340768fcf2342006c1029082802700740018017003200248c5881b11862084485890105ca148c35381f11a02505c3a0803104a2014c188802f002500c600180170012462c40d88c3282e20844808d01103245f48fa887d1f1a0aa4a2687ef0859007600180170672006407280092316207c470881922fa208448082e5005a0034018801d0096297c14a84ff137200ec292854103ba468201dccfd0386013200ec52909ca462c40f88e1103a205440c917d104221f448082e5005a2da448789b90b06005400e803b0192013429285412342184c0dd819f0ded01367e48f7f030e083c30b84f509ee47349d1403b838635fc67e801b8552513424e801a8063002400180172316206c461882112160b9429186a703e2505c31e86130a52243c2c1943f002a19bc27088690dd1006600c82cf144100360018f25007600341288003002e002402690f1005a015c4dc803080af462c40d88c3103245f4410890b12020b9401685230d4e07c468091f5282e014c3a08f770c260c44017820f0b061ba463f8fb6809b00240018017007643c402689b921e901368c5881922fa47d40268fb880a70b940f8918b104224046808741121621f448d8343054e00ba026cced01dd00ee001811300060064792402f84a619ca00cc0090d4e148c0018017067200b48c582e50a062664410821312160c3c5e38dfd0cde004e37487e1221d00360068003002e00242068339002603ac00c802f02be42c2017c02f00621edc154802f2316208440e887d102a51344dc88a3009a18d47dc8541041a411a018cfbd1e8e41bc292820f02f100669bb8019061e22b47924013801a000c00b8009081a0ce400980e5211e3c94154918b1042206440e887d22fa2054a26849d00361fa47de401b805e149402791a107821502009c00d0006004c00cc2cf2161004e0018f25001a000c00b8339115a0c3c6fe82cf2291003600180170dce004c792908f005e002435385230006005c206918b0a062664410887d0f2e51343f7910e801300c400d800d0012494c00c4009801a002405b92a30075014629d9417008f1494729403b8006005c7258e351d6639f418a9451103245f40688eae80130024018c00d1d2d0026004801ba47e003400c4009801a04d474b801924a6006400480b70006005c19c80bd0271002600c8515016e14b467380950006005c19c92a10cba13745e393ed290200ac00d8d5d0b1e19fc0758797245a15b42c8858d0b0e002493186e3091a227c1bb8303089a0d547208ec500ca014a00cc0031d1d003600692f7003200c40068003002e0ce4072803b14be) (q (ReplayFast.packedGroup 6 0xb40278527004e0264011801b0062061c99e80052416208440c881d007606ec0df81c1114245f440a85c30dfa29ac6b283f7062e018c03080670f4a10ec21e84a100964774038886504ba0a82035c58324f2543494c94ce80cf0bb41d88066806f51dc01b809901620dd2033c6a705da4632032c0490075007602d801c80c3018c02a82ed0005016e4dc80268027016c01a801280bf177c413931880af191c97882e92911012e08c80be809326e407f403380660f1454490dc802f017c030804b01020122009c0170026019404080568003000421240658002320a031c00121c101860008df480bf00046f8405d8002366202dc0011c6d01660008d4280af000475c4055800243f2029c00122ad01460009074809b000488b404b80024482024c00122a9011e0009072808b0004755403f8002419a01ec00120a900ee0008ffc8073000474840318002365a017c00121a500ae00090f8805300048764027800243ea012c0012201008e0009048803f00047cc401d800243fa00dc0011b3500660008e6c802f000474e40138002321a006c001213900260009036800f000484840039e4e00060008003002602dc004800700b647245e392e50d1a01ec8b64009802e000400c8523001a00d4004820f01ed006600b8009001a000400380950132004c35e8135016e000c3368bc7221e08e404d81770d1a291a006c00300024b948784007801a001c7ce401780024b9400c91f31f3a0036000800d002e00240fc80b1003e0034009865f00020b3417f88a4802f00040068013058a0bcc32f870d222a004c32f89fd000200f4a36400d800e00342018012801b003400481f901620004014801700121494009800100360074003801900461ea41bf853b118245f45d781bd2001008e18a852521ca515c43e88c72882440a00ec00d000e435a00dc017001214940098001003a00e400d831500c24b9485f861704e251047f888c7119210bc43e885f21ca128c0c483471492085200bc0170162003400481f90132039c2bd8000802f002429280130002005c18a8023003200e4631802521ca128c16d945710f221f40de88c70752088c81540258daa0062011c0072129007600092e51e39005e00680170daa435a00bc0870001002600380092099004e00989790001004e00180010026026401280170b66008c00e833912fe35dc972862907fe0c2a011c0030002031c0134017802602640008017067200dc2d280230002004c00b802b00b6000c97288a3269a24540118013002e0b940128003000251449ca945b0c3a42aa011c0010006008c00b402b80020ce401b802981320dd2012c0b10026026400e8339000200dc1ba4023867200dc823401f81ce35da00ec01d18fa000200ec0130002003400b92e300360ffc003912c8037003484540178002003400180a08027000400982cd28ce0002009c0070032000400d80370026008c00e8025003e16cc02480030c52005c185401f800247cc00f40258006000497191f31eee3de47b78f7f09a2191c16f83ef127615340a58fda8047000400380190026008c2d98f9c80470004648801f80063e5a00ec0130036001c00181268027001c00d8001003a0184971801f002626242688525011e1a9c011853b0ede230c44387ff212a191c9788a170d8a17448924023800200dc30b80248027001c00d80190026007400092e3003e01844a682d90046425432388cd1311008e30d910e8027001c00d800121ca0074971801f004600a4896801322c500a62928001006e00a4a0b9441004b1a84706817f217d008e003801b0032007400092e321ca009400f8525000200e429d88c31192221c42f802324ee0b6401490c7010a45b2014c8c710fa230c44386a7024600a48504023804644b4157902880471a9c0918022804b0064003801b003a0004971801f00c24394292802513121a9c0118123120621fc86b8029862a05aa012c01f0c36184c28d8001007216f43a281a124ee15342fb82d90f3a02a48508d7301c2431a011d0a11fe20b8c25183150c19007e000803720b2352481d817f2105007600190f0803700042208019800e3caa009c6170025005e3238148802b132c052400380024b8c0008a3f000500260008089006d000e00092a90012001c001910a801304dc00040038012001c0768003001a1a8429d88c3110e005c0739125002a44b200bc301000100568ba863d12be443a006c00100c20b4c8e480008013000c000806103a203540668bc70cde001c01280091e6644b400080d50d4214ec461881b26ca02348878627118e242c44380c90d4e0904376841320b2449485090cf061e16c4a2d895f13c2402c16c863d01e5000e00083390006005c0018015000e03b48ba8ee70c7a15348878731119a003416f89d1217d005600183390002005400bc0e706010056003800301da45d4773863d0a9a443c3989107001b15943cf91bb05b2230c4b388df0bcd00260008bc727da01843468685051626a2001c001019a001c00484f509ee148c4048c6520a20b9430b80028013000406680071e560b940008007019a3cac8818a432099001e97280008007000401f945b030e156a000c001000600347474001800e08ac0004007800e0034004801b003e00740604009800e00040068009003a0b3c0604009800e148400180170032) (ReplayFast.packedGroup 4 0x4e009801b8002009a009c013000b00140134013803a00bc35383150a4e008c009803a801716c4353852700be08dc005884b0395004e009800f0023004442440158006001405882690175001e02180591a82243ca1f8049004201a433781e7050611d413e82f10079000602a8029000e0014011801d0006016c058802d00c6062400d92d7066200bc00082db0946005200dc005004600b40318189003a149c00d80b1000a115c001402d895a000a014c003095a000c17f829100c649f40bb801d0a4e0014012c023003700ec2d881bd0f5e005e1d38024802706f42ef8388801b0ba4a71400580ba03ba001c003000a0074373802700da00ac01b8039003a149c027802d001a008c0c3928b0376009c032802d009e00742938181251606f4011800d801a06ac0778026801b00b400e8527004e0c548fa8121104e206c501933d03e6224c01d4005804e001400681ab0c3e15ac09d85b701de1bdc2ae81e700d5003602a801d0a4e0c54172812107f218f419c8037000a02647ee801300890016002800d006a015400e8027138e12da002c005005d003602a8005003a005c027802d001a12dc0264017806e00e2006c005003a0154027802d002e12dc2b78a5300660032002c02b006e00e402a8339000a06ac0638027038600a2002c01d0d4e))) (q (ReplayFast.packedGroup 3 0x103c0058189029a0144353800700120034244803e801b1e9402b85d30019001e00e801b0016062402886a7029a05dc0098527011e0bc44eb930312ce13fc00c803f268213440dd91a1104e1ffc27d85d3008e05bc31e80068017002c011400d89a24bd4006400b803a0044005803b001e004401280f5004e007429383fb03764684415885d002d00963d2840f0026009401c80db0c5d009600e8021801600ea008c01b00a9003e0cc803b0036007402a800b8016003c29380110015006e0208013003a149c25682f90842018c14881770049004e00e802f062a149c009801b004e4d0c0dd80b9104e221ca51801500c5) (q (ReplayFast.packedGroup 1 0x1400980b10082006c003806303620bd405784ff004600049a08de1001207d400a8000801307840134001803a00840008052800f006c00e8527011e) (ReplayFast.packedGroup 0 0x10f2e009a000c01f004e000c36a802b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35530 : (runProg 6 (evenMask 217) (s35530,get4 s35530 0) p35530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h56 h74 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s35530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,(R (R (R Z7327 u21 21) u47 47) u85 85),(R u1 Z3 1)⟩,⟨Z783,Z4470,Z783,Z783⟩,⟨Z1483,(R (R Z5547 u56 56) u100 100),Z1483,Z1483⟩,⟨Z2418,(R Z6619 u104 104),Z2418,Z2418⟩⟩,⟨⟨(R Z189 u100 100),Z3563,(R Z7480 u47 47),(R Z189 u100 100)⟩,⟨Z934,(R (R Z4764 u8 8) u56 56),Z934,Z934⟩,⟨(R u27 Z1566 27),Z5990,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u99 Z2632 99),Z6800,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R u74 Z497 74),Z3816,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u74 Z497 74)⟩,⟨Z1141,(R (R Z4885 u8 8) u56 56),Z1141,Z1141⟩,⟨(R u101 Z1892 101),Z6233,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2856,Z6934,Z2856,Z2856⟩⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5179 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6395,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 Z3111 57),(R (R Z7082 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R (R Z7372 u47 47) u104 104),(R u65 Z26 65)⟩,⟨Z811,(R Z4537 u56 56),Z811,Z811⟩,⟨Z1509,(R Z5734 u56 56),Z1509,Z1509⟩,⟨Z2465,(R (R Z6686 u47 47) u128 128),Z2465,Z2465⟩⟩,⟨⟨(R Z272 u38 38),Z3603,(R Z7507 u47 47),(R Z272 u38 38)⟩,⟨Z985,(R (R Z4795 u8 8) u56 56),Z985,Z985⟩,⟨Z1618,Z6044,Z1618,Z1618⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6829,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3860,(R Z7661 u104 104),(R u91 Z541 91)⟩,⟨Z1181,Z5074,Z1181,Z1181⟩,⟨Z1958,Z6282,Z1958,Z1958⟩,⟨(R u57 Z2929 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,Z4226,Z706,Z706⟩,⟨(R u74 Z1353 74),Z5321,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6426 u21 21) u85 85),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3173,(R (R Z7105 u21 21) u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3437,(R Z7410 u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨Z827,(R Z4634 u56 56),Z827,Z827⟩,⟨Z1527,(R (R Z5785 u56 56) u100 100),Z1527,Z1527⟩,⟨Z2548,(R Z6730 u128 128),Z2548,Z2548⟩⟩,⟨⟨Z335,Z3689,Z7554,Z335⟩,⟨(R u116 Z1025 116),(R Z4819 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1646,(R Z6081 u47 47),Z1646,Z1646⟩,⟨Z2760,Z6871,Z2760,Z2760⟩⟩,⟨⟨(R u108 Z600 108),Z3951,Z7756,(R u108 Z600 108)⟩,⟨Z1212,Z5100,Z1212,Z1212⟩,⟨(R u57 Z2070 57),(R Z6318 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2951 57),Z6995,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z732,Z4306,Z732,Z732⟩,⟨(R u91 Z1383 91),Z5431,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6469,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3206 u128 128),(R (R Z7147 u47 47) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3489,Z7438,(R u99 (R u65 Z118 65) 99)⟩,⟨Z904,(R Z4710 u56 56),Z904,Z904⟩,⟨Z1544,(R Z5871 u56 56),Z1544,Z1544⟩,⟨(R u116 Z2581 116),(R Z6774 u47 47),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z400,Z3746,(R (R (R Z7580 u21 21) u85 85) u104 104),Z400⟩,⟨Z1109,(R Z4853 u8 8),Z1109,Z1109⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z6118 u21 21) u85 85),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2803,Z6898,Z2803,Z2803⟩⟩,⟨⟨Z639,(R Z4046 u8 8),(R Z7834 u47 47),Z639⟩,⟨Z1240,Z5135,Z1240,Z1240⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6359,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7055 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z763,Z4402,Z763,Z763⟩,⟨(R u27 Z1402 27),(R (R Z5469 u56 56) u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),Z6546,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3267,Z7301,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3340,Z7337,(R u1 Z8 1)⟩,⟨Z790,Z4490,Z790,Z790⟩,⟨Z1496,(R Z5582 u56 56),Z1496,Z1496⟩,⟨Z2430,(R (R Z6626 u104 104) u128 128),Z2430,Z2430⟩⟩,⟨⟨(R Z193 u100 100),Z3574,(R Z7488 u128 128),(R Z193 u100 100)⟩,⟨(R u27 Z941 27),(R Z4771 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),Z6005,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2677 116),(R Z6805 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R (R (R Z7622 u21 21) u85 85) u128 128),(R u74 Z504 74)⟩,⟨(R Z1145 u85 85),(R (R Z4890 u8 8) u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2889,Z6940,Z2889,Z2889⟩⟩,⟨⟨Z687,(R Z4173 u56 56),Z687,Z687⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5189 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u99 Z2207 99),(R (R Z6401 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z3118 57),(R Z7087 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3385,(R Z7390 u47 47),(R (R u65 Z34 65) u97 97)⟩,⟨Z815,Z4550,Z815,Z815⟩,⟨Z1513,(R Z5747 u56 56),Z1513,Z1513⟩,⟨Z2488,(R Z6711 u128 128),Z2488,Z2488⟩⟩,⟨⟨Z295,Z3616,Z7519,Z295⟩,⟨Z1001,(R Z4802 u8 8),Z1001,Z1001⟩,⟨Z1626,Z6048,Z1626,Z1626⟩,⟨(R u37 Z2706 37),Z6837,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3864,Z7676,(R u91 Z557 91)⟩,⟨Z1193,Z5081,Z1193,Z1193⟩,⟨(R u101 (R u99 Z1995 99) 101),(R Z6289 u128 128),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R u121 Z2935 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4246,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1365 27),(R Z5336 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R (R Z6431 u21 21) u47 47) u85 85),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3180,Z7115,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3446,(R (R (R Z7415 u21 21) u85 85) u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u65 Z859 65),Z4654,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1532,Z5805,Z1532,Z1532⟩,⟨(R Z2562 u52 52),Z6737,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z350,Z3696,(R (R Z7560 u47 47) u128 128),Z350⟩,⟨Z1029,(R (R Z4828 u8 8) u100 100),Z1029,Z1029⟩,⟨(R Z1655 u128 128),Z6092,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6876 u47 47),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3986 u8 8),(R Z7761 u47 47),(R u74 Z605 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5106,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),(R Z6329 u47 47),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R Z7000 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z749 u47 47),Z4326,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1388 91),Z5443,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R Z6475 u47 47),Z2325,Z2325⟩,⟨(R Z3210 u128 128),Z7161,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3510,Z7447,(R u99 (R u65 Z129 65) 99)⟩,⟨Z911,Z4726,Z911,Z911⟩,⟨Z1548,(R (R Z5902 u21 21) u85 85),Z1548,Z1548⟩,⟨Z2585,(R (R Z6780 u21 21) u85 85),Z2585,Z2585⟩⟩,⟨⟨(R Z404 u104 104),Z3763,(R (R Z7586 u21 21) u85 85),(R Z404 u104 104)⟩,⟨Z1113,(R (R Z4860 u8 8) u100 100),Z1113,Z1113⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6126,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R Z2827 u56 56),Z6918,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z647,Z4066,(R Z7846 u47 47),Z647⟩,⟨Z1244,Z5146,Z1244,Z1244⟩,⟨(R u108 Z2155 108),(R Z6371 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7063 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z768,Z4410,Z768,Z768⟩,⟨(R u91 Z1422 91),Z5478,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,Z6558,Z2367,Z2367⟩,⟨Z3274,Z7309,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7347,(R u1 Z16 1)⟩,⟨(R Z801 u8 8),Z4506,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1501,(R Z5648 u56 56),Z1501,Z1501⟩,⟨Z2434,Z6663,Z2434,Z2434⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3579,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z967 91),(R Z4781 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),(R Z6010 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2684 116),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u74 Z509 74),Z3833,(R (R Z7630 u21 21) u85 85),(R u74 Z509 74)⟩,⟨Z1155,(R (R Z4899 u8 8) u56 56),Z1155,Z1155⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6254,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u57 Z2915 57),(R Z6945 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4186,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1329,(R Z5218 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2253 108),(R (R Z6407 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),(R Z7094 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3401,(R Z7397 u128 128),(R u1 Z39 1)⟩,⟨Z819,(R Z4578 u100 100),Z819,Z819⟩,⟨Z1517,(R (R Z5764 u56 56) u100 100),Z1517,Z1517⟩,⟨(R u121 Z2516 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z300,Z3633,Z7529,Z300⟩,⟨(R Z1012 u52 52),(R Z4806 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1630,(R (R Z6052 u21 21) u85 85),Z1630,Z1630⟩,⟨(R u101 Z2729 101),Z6845,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z582,Z3874,Z7695,Z582⟩,⟨(R Z1197 u85 85),Z5087,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z6299 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2941 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4266,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1372 27),(R Z5369 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),(R (R Z6439 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3192,(R Z7123 u47 47),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R (R Z7421 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z883,Z4666,Z883,Z883⟩,⟨Z1536,(R Z5847 u56 56),Z1536,Z1536⟩,⟨(R u116 Z2570 116),Z6745,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z382,Z3713,(R (R Z7568 u21 21) u85 85),Z382⟩,⟨(R u116 Z1033 116),(R (R Z4839 u8 8) u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6096,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2788,Z6885,Z2788,Z2788⟩⟩,⟨⟨(R u108 Z609 108),(R Z4006 u8 8),(R Z7768 u128 128),(R u108 Z609 108)⟩,⟨Z1231,Z5113,Z1231,Z1231⟩,⟨Z2134,Z6339,Z2134,Z2134⟩,⟨(R u121 Z2977 121),Z7025,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,Z4358,Z753,Z753⟩,⟨(R u91 Z1393 91),Z5452,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z6494,Z2335,Z2335⟩,⟨Z3252,(R (R Z7166 u47 47) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3538,(R Z7452 u128 128),(R Z162 u8 8)⟩,⟨Z924,(R Z4753 u8 8),Z924,Z924⟩,⟨Z1552,Z5965,Z1552,Z1552⟩,⟨(R Z2616 u52 52),(R Z6788 u47 47),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z429 u10 10),Z3784,(R (R (R Z7592 u21 21) u47 47) u85 85),(R Z429 u10 10)⟩,⟨Z1133,(R (R Z4866 u8 8) u100 100),Z1133,Z1133⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6146,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R Z2831 u56 56),Z6922,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z668,Z4086,Z668,Z668⟩,⟨Z1248,(R Z5156 u100 100),Z1248,Z1248⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6379,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7069 u21 21) u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z773,Z4438,Z773,Z773⟩,⟨(R u91 Z1427 91),(R Z5490 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,(R Z6605 u104 104),Z2376,Z2376⟩,⟨Z3283,(R Z7315 u47 47),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7356,(R u65 Z21 65)⟩,⟨Z806,Z4522,Z806,Z806⟩,⟨Z1505,(R Z5710 u100 100),Z1505,Z1505⟩,⟨Z2451,(R Z6672 u128 128),Z2451,Z2451⟩⟩,⟨⟨Z247,Z3594,(R (R Z7499 u21 21) u85 85),Z247⟩,⟨(R u91 Z977 91),(R Z4788 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z6024,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z6816 u21 21) u85 85),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3841,Z7646,(R u27 Z518 27)⟩,⟨Z1168,(R Z5020 u100 100),Z1168,Z1168⟩,⟨(R u101 Z1939 101),Z6270,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2920 57),(R Z6951 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4206,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u74 Z1345 74),(R Z5276 u100 100),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2261 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3149 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,Z7405,(R u65 Z62 65)⟩,⟨Z823,(R Z4606 u56 56),Z823,Z823⟩,⟨Z1523,(R Z5773 u100 100),Z1523,Z1523⟩,⟨(R u121 Z2532 121),Z6725,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3661,(R Z7543 u104 104),(R Z324 u8 8)⟩,⟨Z1018,(R Z4811 u8 8),Z1018,Z1018⟩,⟨Z1635,Z6064,Z1635,Z1635⟩,⟨(R u101 Z2740 101),(R Z6860 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3880,Z7721,(R (R Z591 u10 10) u44 44)⟩,⟨Z1201,Z5095,Z1201,Z1201⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6305,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R Z6981 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z721,Z4290,Z721,Z721⟩,⟨(R u91 Z1379 91),Z5401,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3202,(R Z7132 u47 47),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3469,(R Z7429 u47 47),(R Z113 u35 35)⟩,⟨Z894,Z4686,Z894,Z894⟩,⟨Z1540,Z5851,Z1540,Z1540⟩,⟨Z2577,Z6765,Z2577,Z2577⟩⟩,⟨⟨Z390,Z3719,(R (R Z7575 u21 21) u85 85),Z390⟩,⟨Z1095,(R (R Z4845 u8 8) u56 56),Z1095,Z1095⟩,⟨(R Z1735 u38 38),Z6109,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2797,Z6889,Z2797,Z2797⟩⟩,⟨⟨Z619,(R Z4030 u8 8),(R (R Z7810 u47 47) u104 104),Z619⟩,⟨Z1236,(R Z5128 u100 100),Z1236,Z1236⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6351 u21 21) u85 85),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7030 u47 47) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨(R u27 Z1398 27),Z5462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,Z6512,Z2342,Z2342⟩,⟨(R Z3260 u128 128),Z7293,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3545,(R Z7474 u47 47),(R Z167 u8 8)⟩,⟨Z930,(R (R Z4758 u8 8) u100 100),Z930,Z930⟩,⟨(R u27 Z1559 27),(R (R Z5977 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R u99 Z2623 99) 116),(R (R Z6793 u21 21) u85 85),(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3810,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u65 Z443 65)⟩,⟨Z1137,(R (R Z4872 u8 8) u56 56),Z1137,Z1137⟩,⟨(R u37 Z1885 37),Z6159,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2850,Z6929,Z2850,Z2850⟩⟩,⟨⟨Z673,(R Z4106 u56 56),Z673,Z673⟩,⟨Z1252,(R Z5168 u56 56),Z1252,Z1252⟩,⟨(R (R Z2193 u44 44) u47 47),Z6390,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7076,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z777,(R Z4454 u56 56),Z777,Z777⟩,⟨(R Z1469 u21 21),(R Z5505 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,(R (R Z6609 u47 47) u104 104),Z2380,Z2380⟩,⟨Z3321,(R (R Z7321 u21 21) u85 85),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R (R Z7329 u21 21) u85 85),(R u1 Z4 1)⟩,⟨Z784,Z4478,Z784,Z784⟩,⟨Z1489,(R Z5550 u100 100),Z1489,Z1489⟩,⟨Z2420,(R Z6620 u104 104),Z2420,Z2420⟩⟩,⟨⟨(R Z190 u100 100),Z3564,(R Z7481 u47 47),(R Z190 u100 100)⟩,⟨Z935,(R Z4765 u8 8),Z935,Z935⟩,⟨(R u27 Z1570 27),(R Z5997 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2639 99),(R Z6801 u47 47),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R u74 Z498 74),Z3817,(R (R (R Z7618 u21 21) u47 47) u85 85),(R u74 Z498 74)⟩,⟨(R Z1142 u85 85),(R Z4886 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1893 101),Z6237,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2857,Z6935,Z2857,Z2857⟩⟩,⟨⟨Z681,Z4154,Z681,Z681⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5181,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z6397 u128 128),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u57 Z3112 57),Z7083,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R Z7383 u47 47),(R u65 Z28 65)⟩,⟨Z812,(R Z4538 u56 56),Z812,Z812⟩,⟨Z1510,Z5735,Z1510,Z1510⟩,⟨(R u108 Z2468 108),(R (R Z6687 u47 47) u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z285,Z3613,Z7512,Z285⟩,⟨Z989,(R Z4799 u8 8),Z989,Z989⟩,⟨Z1620,Z6045,Z1620,Z1620⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6833,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R (R Z7662 u47 47) u104 104),(R u91 Z544 91)⟩,⟨Z1182,Z5076,Z1182,Z1182⟩,⟨(R u37 Z1961 37),Z6285,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4230,Z707,Z707⟩,⟨Z1355,(R Z5323 u56 56),Z1355,Z1355⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6427 u21 21) u85 85),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3174,(R (R (R Z7106 u21 21) u85 85) u128 128),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R (R Z7411 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z828,Z4642,Z828,Z828⟩,⟨Z1528,(R Z5787 u100 100),Z1528,Z1528⟩,⟨Z2551,Z6732,Z2551,Z2551⟩⟩,⟨⟨Z347,Z3690,Z7555,Z347⟩,⟨Z1026,(R (R Z4822 u8 8) u56 56),Z1026,Z1026⟩,⟨Z1649,(R Z6082 u47 47),Z1649,Z1649⟩,⟨Z2771,Z6872,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z602 74),(R Z3974 u8 8),Z7757,(R u74 Z602 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5101,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2074 57),(R Z6320 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2952 57),(R Z6996 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,Z4310,Z735,Z735⟩,⟨(R u91 Z1384 91),Z5432,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6471,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3207 u128 128),(R Z7149 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z7441,(R u65 Z125 65)⟩,⟨Z906,(R Z4714 u56 56),Z906,Z906⟩,⟨Z1545,Z5882,Z1545,Z1545⟩,⟨(R u116 Z2582 116),Z6777,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3749,(R (R Z7582 u21 21) u85 85),(R Z401 u104 104)⟩,⟨Z1110,(R (R Z4855 u8 8) u56 56),Z1110,Z1110⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6120 u21 21) u85 85),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2804,Z6899,Z2804,Z2804⟩⟩,⟨⟨Z640,Z4054,(R Z7835 u47 47),Z640⟩,⟨Z1241,Z5136,Z1241,Z1241⟩,⟨(R u74 Z2150 74),Z6362,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7056,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z764,(R Z4405 u56 56),Z764,Z764⟩,⟨(R u27 Z1403 27),(R Z5472 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),Z6548,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3268,Z7304,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z7338 u47 47),(R u1 Z9 1)⟩,⟨Z793,Z4494,Z793,Z793⟩,⟨(R Z1498 u85 85),(R Z5594 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,(R (R Z6627 u104 104) u128 128),Z2431,Z2431⟩⟩,⟨⟨Z194,Z3575,(R (R Z7489 u21 21) u85 85),Z194⟩,⟨(R u27 Z945 27),(R Z4772 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),Z6006,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2678 116),(R (R Z6806 u21 21) u85 85),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3824,(R (R (R Z7624 u21 21) u47 47) u85 85),(R u74 Z506 74)⟩,⟨(R Z1146 u85 85),(R Z4891 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),Z6245,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2892 116),(R Z6941 u47 47),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z691,(R Z4174 u56 56),Z691,Z691⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5190,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u99 Z2214 99),(R (R Z6402 u21 21) u85 85),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z3132 121),Z7089,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z35,Z3386,(R (R Z7391 u47 47) u128 128),Z35⟩,⟨Z816,(R Z4561 u100 100),Z816,Z816⟩,⟨Z1514,(R Z5748 u56 56),Z1514,Z1514⟩,⟨(R u57 Z2490 57),Z6713,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z296,Z3619,Z7525,Z296⟩,⟨Z1003,(R (R Z4803 u8 8) u100 100),Z1003,Z1003⟩,⟨Z1627,(R (R Z6049 u21 21) u85 85),Z1627,Z1627⟩,⟨(R u37 Z2708 37),(R Z6840 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z560,Z3866,(R Z7679 u47 47),Z560⟩,⟨Z1194,(R Z5084 u56 56),Z1194,Z1194⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6294,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u121 Z2936 121),(R (R (R Z6966 u21 21) u47 47) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z711,Z4250,Z711,Z711⟩,⟨(R u27 Z1367 27),Z5341,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R (R Z6432 u21 21) u47 47) u85 85),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3181,Z7116,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,(R (R Z7417 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R u65 Z866 65),(R Z4658 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,(R Z5812 u56 56),Z1533,Z1533⟩,⟨(R Z2563 u52 52),Z6738,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z352,Z3707,Z7564,Z352⟩,⟨(R u116 Z1030 116),(R (R Z4834 u8 8) u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1656 u128 128),Z6093,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2778 u38 38),(R (R Z6877 u47 47) u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z3990 u8 8),(R (R Z7762 u47 47) u128 128),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1228,Z5107,Z1228,Z1228⟩,⟨(R Z2112 u97 97),(R Z6331 u47 47),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2956 57),(R Z7010 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z750 u47 47),Z4342,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u91 Z1389 91),Z5445,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6481,Z2329,Z2329⟩,⟨Z3211,(R Z7162 u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3512,(R Z7448 u47 47),(R u99 (R u65 Z130 65) 99)⟩,⟨Z914,Z4730,Z914,Z914⟩,⟨Z1549,Z5930,Z1549,Z1549⟩,⟨Z2586,Z6782,Z2586,Z2586⟩⟩,⟨⟨(R Z405 u104 104),Z3776,(R (R (R Z7587 u21 21) u85 85) u128 128),(R Z405 u104 104)⟩,⟨Z1114,(R (R Z4861 u8 8) u100 100),Z1114,Z1114⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z6128,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R Z2828 u56 56),(R (R Z6919 u21 21) u85 85),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z656,Z4070,(R (R Z7847 u47 47) u128 128),Z656⟩,⟨Z1245,(R Z5151 u100 100),Z1245,Z1245⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6372 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7065,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z770,Z4414,Z770,Z770⟩,⟨(R u91 Z1423 91),Z5479,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z6562,Z2368,Z2368⟩,⟨Z3276,Z7310,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z7348 u47 47),(R u1 Z18 1)⟩,⟨(R Z802 u8 8),Z4510,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1502,(R Z5659 u56 56),Z1502,Z1502⟩,⟨Z2435,Z6667,Z2435,Z2435⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3589,(R (R Z7495 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z970 91),(R Z4782 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),(R Z6012 u47 47),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2686 116),(R (R Z6812 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3835,(R (R (R Z7631 u21 21) u85 85) u128 128),(R u74 Z510 74)⟩,⟨Z1157,(R (R Z4900 u8 8) u56 56),Z1157,Z1157⟩,⟨(R u101 Z1936 101),(R Z6261 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2916 57),(R (R Z6946 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z699,Z4190,Z699,Z699⟩,⟨(R Z1330 u10 10),Z5219,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2255 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),(R (R Z7095 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3403,(R (R Z7398 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z820,(R Z4582 u100 100),Z820,Z820⟩,⟨Z1520,(R Z5769 u100 100),Z1520,Z1520⟩,⟨(R u121 Z2519 121),Z6720,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3635,(R Z7530 u128 128),(R Z321 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4807 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1631,Z6056,Z1631,Z1631⟩,⟨(R u101 Z2732 101),Z6846,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3875,(R Z7696 u128 128),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1198 u85 85),Z5090,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6300 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2943 121),(R Z6977 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4270,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1374 27),(R Z5381 u100 100),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2294 37),(R (R Z6441 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3193,Z7125,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R (R (R Z7422 u21 21) u85 85) u128 128),(R u1 Z91 1)⟩,⟨Z885,Z4670,Z885,Z885⟩,⟨Z1537,(R Z5848 u56 56),Z1537,Z1537⟩,⟨(R u116 Z2571 116),Z6746,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z384,Z3715,(R (R (R Z7570 u21 21) u85 85) u104 104),Z384⟩,⟨(R u116 Z1034 116),(R Z4840 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1712,(R Z6098 u128 128),Z1712,Z1712⟩,⟨Z2790,Z6886,Z2790,Z2790⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4010 u8 8) u100 100),(R (R Z7803 u47 47) u104 104),(R u108 Z610 108)⟩,⟨Z1232,Z5114,Z1232,Z1232⟩,⟨(R Z2138 u44 44),(R Z6345 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7026 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z754,Z4362,Z754,Z754⟩,⟨(R u27 Z1395 27),Z5453,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2336,Z6496,Z2336,Z2336⟩,⟨Z3257,Z7170,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3539,(R (R Z7463 u47 47) u104 104),(R Z163 u8 8)⟩,⟨Z926,(R Z4754 u8 8),Z926,Z926⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R (R Z2618 u35 35) u52 52),Z6790,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3786,(R (R Z7594 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1134,(R (R Z4867 u8 8) u100 100),Z1134,Z1134⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨Z2837,(R Z6924 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z669,Z4090,Z669,Z669⟩,⟨Z1249,Z5159,Z1249,Z1249⟩,⟨(R u74 Z2161 74),(R Z6381 u47 47),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R Z3074 u52 52),Z7070,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z774,Z4442,Z774,Z774⟩,⟨(R u91 Z1428 91),Z5492,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,(R Z6606 u104 104),Z2377,Z2377⟩,⟨(R Z3289 u56 56),Z7317,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R Z7357 u47 47),(R u65 Z22 65)⟩,⟨Z807,Z4526,Z807,Z807⟩,⟨Z1506,(R (R Z5713 u56 56) u100 100),Z1506,Z1506⟩,⟨Z2455,(R Z6681 u47 47),Z2455,Z2455⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3596,(R (R (R Z7500 u21 21) u85 85) u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z979 91),(R (R Z4789 u8 8) u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z6030,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2695 116),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3854,(R Z7647 u47 47),(R u27 Z522 27)⟩,⟨(R Z1169 u21 21),Z5059,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1940 101),(R Z6273 u47 47),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2925 57),Z6953,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4210,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u74 Z1347 74),Z5315,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2262 108),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3155,(R (R Z7101 u21 21) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3433,(R Z7406 u47 47),(R u74 (R u65 Z63 65) 74)⟩,⟨Z824,Z4610,Z824,Z824⟩,⟨Z1524,(R Z5777 u100 100),Z1524,Z1524⟩,⟨(R Z2537 u97 97),(R Z6726 u47 47),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z331,Z3663,(R Z7544 u104 104),Z331⟩,⟨(R u116 Z1019 116),(R Z4812 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1640,(R Z6070 u104 104),Z1640,Z1640⟩,⟨(R Z2748 u85 85),(R Z6861 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 Z592 74),Z3881,(R Z7724 u47 47),(R u74 Z592 74)⟩,⟨Z1202,Z5096,Z1202,Z1202⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6307,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2948 57),Z6982,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,Z4294,Z724,Z724⟩,⟨(R u91 Z1380 91),(R Z5412 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6447 u21 21) u85 85) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3203,Z7134,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3470,Z7431,(R u65 Z115 65)⟩,⟨Z896,Z4690,Z896,Z896⟩,⟨Z1541,Z5852,Z1541,Z1541⟩,⟨(R u116 Z2578 116),(R (R Z6766 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z391,Z3722,(R (R Z7576 u21 21) u85 85),Z391⟩,⟨Z1106,(R Z4846 u8 8),Z1106,Z1106⟩,⟨(R Z1737 u38 38),Z6113,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2800,Z6890,Z2800,Z2800⟩⟩,⟨⟨Z621,(R (R Z4034 u8 8) u56 56),(R (R (R Z7811 u47 47) u104 104) u128 128),Z621⟩,⟨Z1237,Z5129,Z1237,Z1237⟩,⟨(R (R Z2143 u10 10) u44 44),Z6353,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2982 121),Z7034,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z759,Z4378,Z759,Z759⟩,⟨(R u27 Z1399 27),Z5463,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R Z6513 u47 47),Z2345,Z2345⟩,⟨(R Z3262 u128 128),(R (R Z7294 u21 21) u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z178,Z3546,Z7476,Z178⟩,⟨Z931,(R Z4759 u8 8),Z931,Z931⟩,⟨(R u27 Z1560 27),(R (R Z5978 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R u99 Z2626 99) 116),Z6795,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R (R (R (R Z7607 u21 21) u47 47) u85 85) u104 104),(R u65 Z450 65)⟩,⟨Z1138,(R Z4874 u8 8),Z1138,Z1138⟩,⟨(R (R u37 Z1888 37) u38 38),Z6160,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2853,Z6930,Z2853,Z2853⟩⟩,⟨⟨Z674,Z4110,Z674,Z674⟩,⟨Z1253,Z5172,Z1253,Z1253⟩,⟨(R (R Z2194 u35 35) u44 44),Z6391,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7077 u47 47),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z778,Z4458,Z778,Z778⟩,⟨Z1470,Z5506,Z1470,Z1470⟩,⟨Z2381,(R (R Z6610 u47 47) u104 104),Z2381,Z2381⟩,⟨Z3322,(R (R Z7322 u21 21) u85 85),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R (R Z7330 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z787,Z4482,Z787,Z787⟩,⟨(R Z1494 u85 85),(R Z5568 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,(R Z6622 u104 104),Z2427,Z2427⟩⟩,⟨⟨(R Z191 u100 100),Z3566,(R (R Z7482 u47 47) u128 128),(R Z191 u100 100)⟩,⟨Z936,(R Z4766 u8 8),Z936,Z936⟩,⟨(R u27 Z1571 27),(R Z5998 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2674 116),Z6803,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3818,(R (R Z7620 u21 21) u85 85),(R u74 Z499 74)⟩,⟨(R Z1143 u85 85),(R Z4887 u8 8),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),Z6238,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2858,Z6936,Z2858,Z2858⟩⟩,⟨⟨Z685,Z4162,Z685,Z685⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5187 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),(R Z6398 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3116 57),Z7084,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z7385,(R u65 Z29 65)⟩,⟨Z813,Z4542,Z813,Z813⟩,⟨Z1511,Z5736,Z1511,Z1511⟩,⟨(R u108 Z2474 108),(R (R Z6688 u47 47) u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z287,Z3614,Z7516,Z287⟩,⟨Z992,(R Z4800 u8 8),Z992,Z992⟩,⟨Z1621,Z6046,Z1621,Z1621⟩,⟨Z2700,(R Z6834 u47 47),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z550 91),Z3862,(R Z7673 u47 47),(R u91 Z550 91)⟩,⟨Z1183,Z5077,Z1183,Z1183⟩,⟨(R u37 Z1962 37),Z6286,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4238 u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1362 27),Z5325,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2272 108),(R (R (R Z6429 u21 21) u47 47) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3178,Z7112,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,(R (R Z7412 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z829,Z4646,Z829,Z829⟩,⟨Z1530,(R Z5788 u100 100),Z1530,Z1530⟩,⟨Z2558,Z6733,Z2558,Z2558⟩⟩,⟨⟨Z348,Z3691,(R Z7558 u47 47),Z348⟩,⟨Z1027,(R Z4826 u8 8),Z1027,Z1027⟩,⟨Z1653,(R Z6083 u47 47),Z1653,Z1653⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6873 u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3978 u8 8),(R Z7758 u128 128),(R u74 Z603 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5103,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z6325,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),Z6998,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z738,Z4314,Z738,Z738⟩,⟨(R u91 Z1385 91),(R Z5439 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R Z6473 u47 47),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3208 u128 128),(R Z7158 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,Z7442,(R u65 Z126 65)⟩,⟨Z908,(R Z4718 u56 56),Z908,Z908⟩,⟨Z1546,Z5890,Z1546,Z1546⟩,⟨(R u116 Z2583 116),(R Z6778 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z402 u104 104),Z3756,(R (R (R Z7583 u21 21) u47 47) u85 85),(R Z402 u104 104)⟩,⟨Z1111,(R Z4857 u8 8),Z1111,Z1111⟩,⟨(R Z1763 u97 97),Z6124,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2805,(R Z6900 u128 128),Z2805,Z2805⟩⟩,⟨⟨Z642,Z4058,(R (R Z7836 u47 47) u128 128),Z642⟩,⟨Z1242,Z5137,Z1242,Z1242⟩,⟨(R u74 Z2152 74),(R Z6369 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7057,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,(R Z4406 u56 56),Z765,Z765⟩,⟨(R u27 Z1404 27),Z5473,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R Z6550 u47 47),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3270,(R (R Z7307 u21 21) u85 85),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3343,Z7340,(R u1 Z10 1)⟩,⟨Z796,(R Z4498 u56 56),Z796,Z796⟩,⟨(R Z1499 u85 85),(R Z5604 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R Z6653 u47 47),Z2432,Z2432⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3577,(R (R Z7490 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z954 27),(R Z4777 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),Z6008,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2680 116),(R (R Z6807 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3825,(R (R (R Z7625 u21 21) u47 47) u85 85),(R u74 Z507 74)⟩,⟨Z1147,(R Z4892 u8 8),Z1147,Z1147⟩,⟨(R u101 Z1902 101),Z6249,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2898 116),Z6943,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z694 u10 10),Z4178,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5192,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3136 121),(R Z7090 u47 47),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,Z7395,(R u1 Z36 1)⟩,⟨Z817,(R Z4566 u100 100),Z817,Z817⟩,⟨Z1515,(R Z5749 u56 56),Z1515,Z1515⟩,⟨(R u57 Z2493 57),Z6715,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z297,Z3620,(R Z7526 u47 47),Z297⟩,⟨Z1006,(R Z4804 u8 8),Z1006,Z1006⟩,⟨Z1628,(R (R Z6050 u21 21) u85 85),Z1628,Z1628⟩,⟨(R u37 Z2712 37),Z6842,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z565,Z3868,(R Z7680 u47 47),Z565⟩,⟨(R Z1195 u85 85),Z5085,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),(R (R Z6297 u21 21) u85 85),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R u121 Z2939 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z712,Z4254,Z712,Z712⟩,⟨(R u27 Z1368 27),Z5345,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2276,(R (R Z6437 u21 21) u85 85),Z2276,Z2276⟩,⟨Z3182,Z7118,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R (R (R Z7418 u21 21) u47 47) u85 85),Z88⟩,⟨(R u65 Z872 65),(R Z4659 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1534,(R Z5813 u56 56),Z1534,Z1534⟩,⟨(R Z2565 u52 52),Z6742,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z380,Z3708,(R Z7566 u128 128),Z380⟩,⟨(R u116 Z1031 116),(R Z4836 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1657 u128 128),Z6094,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6882 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z3994 u8 8),Z7766,(R u108 (R u74 Z607 74) 108)⟩,⟨Z1229,Z5110,Z1229,Z1229⟩,⟨Z2117,(R Z6332 u47 47),Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R Z7022 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,Z4346,Z751,Z751⟩,⟨(R u91 Z1391 91),(R Z5450 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,Z6483,Z2330,Z2330⟩,⟨(R Z3234 u47 47),(R Z7164 u47 47),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨Z141,Z3514,Z7450,Z141⟩,⟨Z918,(R Z4744 u8 8),Z918,Z918⟩,⟨Z1550,Z5954,Z1550,Z1550⟩,⟨Z2592,(R Z6785 u104 104),Z2592,Z2592⟩⟩,⟨⟨Z406,Z3780,(R (R (R Z7589 u21 21) u85 85) u104 104),Z406⟩,⟨Z1115,(R (R Z4862 u8 8) u100 100),Z1115,Z1115⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6130,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R Z2829 u56 56),Z6920,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z665,Z4074,(R (R Z7848 u47 47) u128 128),Z665⟩,⟨Z1246,(R (R Z5153 u56 56) u100 100),Z1246,Z1246⟩,⟨(R u108 Z2157 108),Z6377,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7066,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z771,Z4422,Z771,Z771⟩,⟨(R u91 Z1425 91),Z5480,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z6564,Z2371,Z2371⟩,⟨Z3277,(R Z7312 u104 104),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7350,(R u65 Z19 65)⟩,⟨(R Z803 u8 8),(R Z4514 u100 100),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1503,(R Z5671 u100 100),Z1503,Z1503⟩,⟨Z2449,(R Z6669 u128 128),Z2449,Z2449⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3591,(R (R (R Z7496 u21 21) u47 47) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z971 91),(R Z4784 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z6018,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2688 116),(R (R (R Z6813 u21 21) u47 47) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u74 Z511 74),Z3839,(R (R (R Z7632 u21 21) u85 85) u128 128),(R u74 Z511 74)⟩,⟨Z1158,Z4906,Z1158,Z1158⟩,⟨(R u101 Z1937 101),(R Z6262 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2917 57),Z6948,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z700,Z4194,Z700,Z700⟩,⟨(R Z1331 u10 10),Z5220,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2256 108),(R (R Z6412 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R (R Z7096 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3407,Z7399,(R u1 Z42 1)⟩,⟨Z821,(R Z4586 u100 100),Z821,Z821⟩,⟨Z1521,(R (R Z5770 u56 56) u100 100),Z1521,Z1521⟩,⟨(R u121 Z2523 121),Z6721,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3639,(R Z7540 u104 104),(R Z322 u8 8)⟩,⟨(R Z1014 u52 52),(R (R Z4809 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1632,Z6058,Z1632,Z1632⟩,⟨(R u101 Z2734 101),(R Z6857 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3876,(R Z7718 u47 47),(R (R Z589 u10 10) u44 44)⟩,⟨Z1199,(R Z5092 u100 100),Z1199,Z1199⟩,⟨Z2016,Z6301,Z2016,Z2016⟩,⟨(R u121 Z2945 121),Z6979,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4278,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1377 27),Z5383,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R (R Z6442 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R Z7426 u104 104),(R u1 Z99 1)⟩,⟨Z887,(R Z4678 u56 56),Z887,Z887⟩,⟨Z1538,(R Z5849 u56 56),Z1538,Z1538⟩,⟨Z2573,(R Z6747 u128 128),Z2573,Z2573⟩⟩,⟨⟨Z385,Z3716,(R (R Z7572 u21 21) u85 85),Z385⟩,⟨(R u116 Z1035 116),(R Z4842 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1726,Z6105,Z1726,Z1726⟩,⟨Z2792,Z6887,Z2792,Z2792⟩⟩,⟨⟨(R u108 Z611 108),(R Z4022 u8 8),(R Z7805 u104 104),(R u108 Z611 108)⟩,⟨Z1233,(R Z5123 u56 56),Z1233,Z1233⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6349 u21 21) u85 85),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2979 121),(R Z7028 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z755,Z4366,Z755,Z755⟩,⟨(R u27 Z1396 27),(R Z5454 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2339,Z6509,Z2339,Z2339⟩,⟨(R Z3258 u128 128),(R Z7171 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3540,(R Z7465 u104 104),(R Z164 u8 8)⟩,⟨Z927,(R Z4756 u8 8),Z927,Z927⟩,⟨(R u27 Z1554 27),Z5969,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2619 u35 35) u52 52),Z6791,(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3787,(R (R Z7595 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1135,(R Z4869 u8 8),Z1135,Z1135⟩,⟨(R u37 Z1879 37),(R Z6150 u47 47),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,Z6926,Z2839,Z2839⟩⟩,⟨⟨Z670,Z4094,Z670,Z670⟩,⟨Z1250,(R Z5161 u56 56),Z1250,Z1250⟩,⟨(R u74 Z2162 74),(R Z6382 u47 47),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7071,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z775,Z4446,Z775,Z775⟩,⟨Z1446,(R Z5503 u56 56),Z1446,Z1446⟩,⟨Z2378,(R Z6607 u104 104),Z2378,Z2378⟩,⟨Z3317,Z7318,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7360,(R u65 Z24 65)⟩,⟨Z808,Z4530,Z808,Z808⟩,⟨Z1507,(R Z5716 u100 100),Z1507,Z1507⟩,⟨(R (R Z2458 u44 44) u47 47),(R Z6682 u47 47),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3599,(R Z7504 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z980 91),(R Z4790 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6821 u104 104),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3858,Z7649,(R u27 Z524 27)⟩,⟨(R Z1170 u21 21),(R Z5069 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1941 101),(R Z6274 u47 47),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2926 57),(R Z6954 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4218,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u74 Z1350 74),Z5316,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2265 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,(R (R (R Z7102 u21 21) u47 47) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7408,(R u65 Z64 65)⟩,⟨Z825,Z4614,Z825,Z825⟩,⟨Z1525,(R Z5778 u100 100),Z1525,Z1525⟩,⟨Z2541,Z6728,Z2541,Z2541⟩⟩,⟨⟨Z332,Z3668,(R (R Z7545 u104 104) u128 128),Z332⟩,⟨Z1021,(R Z4814 u8 8),Z1021,Z1021⟩,⟨Z1643,Z6077,Z1643,Z1643⟩,⟨Z2753,(R (R Z6862 u104 104) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3883,(R Z7742 u104 104),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1203,(R Z5098 u56 56),Z1203,Z1203⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6308,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),Z6986,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,(R Z4298 u56 56),Z726,Z726⟩,⟨(R u91 Z1381 91),(R Z5414 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6449,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3204,Z7135,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3472,Z7432,(R u65 Z116 65)⟩,⟨Z898,(R Z4694 u56 56),Z898,Z898⟩,⟨Z1542,(R Z5869 u56 56),Z1542,Z1542⟩,⟨(R u116 Z2579 116),Z6768,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z393,Z3742,(R (R (R Z7577 u21 21) u85 85) u128 128),Z393⟩,⟨Z1107,(R Z4847 u8 8),Z1107,Z1107⟩,⟨(R (R Z1759 u97 97) u100 100),Z6114,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2801,Z6895,Z2801,Z2801⟩⟩,⟨⟨Z622,(R Z4038 u8 8),(R Z7815 u104 104),Z622⟩,⟨Z1238,Z5132,Z1238,Z1238⟩,⟨(R u108 Z2144 108),Z6357,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2998,(R Z7036 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z760,Z4394,Z760,Z760⟩,⟨(R u27 Z1400 27),(R Z5465 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z6526,Z2348,Z2348⟩,⟨Z3263,Z7296,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z184,Z3550,Z7477,Z184⟩,⟨Z932,(R Z4761 u8 8),Z932,Z932⟩,⟨(R u27 Z1564 27),(R (R Z5980 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2627 116),Z6796,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3813,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u74 Z488 74)⟩,⟨Z1139,(R Z4883 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1889 101),Z6162,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2854,Z6932,Z2854,Z2854⟩⟩,⟨⟨Z675,Z4114,Z675,Z675⟩,⟨Z1254,(R Z5174 u56 56),Z1254,Z1254⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),Z6392,(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,⟨Z3105,Z7079,Z3105,Z3105⟩⟩,⟨⟨Z780,Z4462,Z780,Z780⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,⟨Z2414,(R Z6617 u104 104),Z2414,Z2414⟩,⟨Z3327,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u1 Z7 1)⟩,⟨Z789,Z4486,Z789,Z789⟩,⟨(R Z1495 u85 85),(R Z5581 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,(R (R Z6625 u104 104) u128 128),Z2429,Z2429⟩⟩,⟨⟨(R Z192 u100 100),Z3572,Z7486,(R Z192 u100 100)⟩,⟨(R u27 Z938 27),(R Z4769 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1572 27),(R Z5999 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2675 116),Z6804,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3820,(R (R Z7621 u21 21) u85 85),(R u74 Z501 74)⟩,⟨(R Z1144 u85 85),(R Z4888 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),(R (R Z6241 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2886 116),(R Z6938 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z686,Z4166,Z686,Z686⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5188 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z6399 u128 128),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z3117 57),Z7085,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R Z7389 u47 47),(R u65 Z31 65)⟩,⟨Z814,Z4546,Z814,Z814⟩,⟨Z1512,Z5737,Z1512,Z1512⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6707 u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z294,Z3615,(R Z7517 u47 47),Z294⟩,⟨Z995,(R Z4801 u8 8),Z995,Z995⟩,⟨Z1622,Z6047,Z1622,Z1622⟩,⟨(R u37 Z2703 37),Z6836,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3863,Z7675,(R u91 Z555 91)⟩,⟨Z1184,Z5079,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z6288,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4242,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1363 27),Z5326,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R (R Z6430 u21 21) u47 47) u85 85),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3179,(R Z7113 u47 47),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3443,(R (R Z7413 u21 21) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨Z830,Z4650,Z830,Z830⟩,⟨Z1531,Z5796,Z1531,Z1531⟩,⟨Z2560,(R (R Z6735 u21 21) u85 85),Z2560,Z2560⟩⟩,⟨⟨Z349,Z3694,(R Z7559 u47 47),Z349⟩,⟨(R u116 Z1028 116),(R Z4827 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1654 u128 128),Z6090,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6875 u47 47),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z3982 u8 8),(R Z7760 u47 47),(R u108 (R u74 Z604 74) 108)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5104,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),Z6328,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),Z6999,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z747 u47 47),Z4318,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1387 91),Z5441,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z6474 u47 47),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3209,Z7160,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3509,(R Z7445 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z909,Z4722,Z909,Z909⟩,⟨Z1547,Z5894,Z1547,Z1547⟩,⟨Z2584,Z6779,Z2584,Z2584⟩⟩,⟨⟨(R Z403 u104 104),Z3758,(R (R Z7585 u21 21) u85 85),(R Z403 u104 104)⟩,⟨Z1112,(R Z4858 u8 8),Z1112,Z1112⟩,⟨(R u99 Z1811 99),Z6125,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2806,Z6917,Z2806,Z2806⟩⟩,⟨⟨Z643,Z4062,(R Z7842 u128 128),Z643⟩,⟨Z1243,(R Z5144 u56 56),Z1243,Z1243⟩,⟨(R u108 Z2154 108),(R Z6370 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7058,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z766,(R Z4407 u56 56),Z766,Z766⟩,⟨(R u91 Z1421 91),Z5474,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R Z6552 u47 47),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3271,Z7308,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3347,Z7341,(R u1 Z11 1)⟩,⟨(R Z799 u8 8),Z4502,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1500,(R Z5616 u100 100),Z1500,Z1500⟩,⟨Z2433,(R Z6654 u47 47),Z2433,Z2433⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3578,(R (R Z7491 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z964 91),(R (R Z4780 u8 8) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),(R Z6009 u47 47),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2682 116),(R (R Z6808 u21 21) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3830,(R (R (R (R Z7626 u21 21) u47 47) u85 85) u128 128),(R u74 Z508 74)⟩,⟨Z1148,(R (R Z4898 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z6250,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6944,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z697 u10 10),Z4182,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨(R u108 Z2252 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),Z7093,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R Z7396 u128 128),(R u1 Z38 1)⟩,⟨Z818,(R (R Z4574 u56 56) u100 100),Z818,Z818⟩,⟨Z1516,(R Z5755 u100 100),Z1516,Z1516⟩,⟨(R u57 Z2497 57),Z6716,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z298,Z3632,Z7528,Z298⟩,⟨(R Z1011 u52 52),(R Z4805 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1629,(R (R Z6051 u21 21) u85 85),Z1629,Z1629⟩,⟨(R u37 Z2714 37),(R Z6843 u47 47),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z570,Z3873,Z7691,Z570⟩,⟨(R Z1196 u85 85),Z5086,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z6298 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,Z4258,Z713,Z713⟩,⟨(R u27 Z1369 27),Z5352,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2281 37),(R (R Z6438 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3184,Z7122,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R (R Z7420 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R Z878 u85 85),Z4662,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z5841,Z1535,Z1535⟩,⟨(R u116 Z2568 116),(R Z6743 u47 47),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z381,Z3712,(R (R Z7567 u21 21) u85 85),Z381⟩,⟨Z1032,(R Z4838 u8 8),Z1032,Z1032⟩,⟨(R Z1658 u128 128),Z6095,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2781,(R Z6883 u128 128),Z2781,Z2781⟩⟩,⟨⟨Z608,(R Z4002 u8 8),(R Z7767 u128 128),Z608⟩,⟨Z1230,Z5112,Z1230,Z1230⟩,⟨Z2122,Z6337,Z2122,Z2122⟩,⟨(R u121 Z2976 121),Z7024,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z752,(R Z4354 u56 56),Z752,Z752⟩,⟨(R u91 Z1392 91),Z5451,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2332,(R Z6489 u128 128),Z2332,Z2332⟩,⟨Z3251,(R Z7165 u47 47),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z161,Z3536,Z7451,Z161⟩,⟨Z920,(R Z4752 u8 8),Z920,Z920⟩,⟨Z1551,Z5958,Z1551,Z1551⟩,⟨Z2594,Z6787,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z417 1),Z3782,(R (R Z7591 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1132,(R (R (R Z4864 u8 8) u56 56) u100 100),Z1132,Z1132⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z6138 u104 104),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R Z2830 u56 56),Z6921,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z666,Z4078,Z666,Z666⟩,⟨Z1247,(R Z5155 u100 100),Z1247,Z1247⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6378,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨Z3052,Z7068,Z3052,Z3052⟩⟩,⟨⟨Z772,Z4426,Z772,Z772⟩,⟨(R u91 Z1426 91),Z5485,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z6566 u128 128),Z2374,Z2374⟩,⟨Z3280,Z7314,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z7354 u104 104),(R u65 Z20 65)⟩,⟨Z805,Z4518,Z805,Z805⟩,⟨Z1504,(R Z5703 u56 56),Z1504,Z1504⟩,⟨Z2450,(R Z6670 u128 128),Z2450,Z2450⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3593,(R (R Z7498 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z973 91),(R Z4787 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z6022,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2691 116),(R (R Z6815 u21 21) u85 85),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3840,(R Z7644 u104 104),(R u27 Z515 27)⟩,⟨Z1167,(R Z4962 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1938 101),Z6269,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2918 57),Z6949,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z701,Z4198,Z701,Z701⟩,⟨Z1344,Z5221,Z1344,Z1344⟩,⟨(R u108 Z2259 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),(R (R Z7097 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3408,(R Z7403 u104 104),(R u1 Z45 1)⟩,⟨Z822,Z4594,Z822,Z822⟩,⟨Z1522,(R Z5771 u100 100),Z1522,Z1522⟩,⟨(R u121 Z2529 121),(R Z6723 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z323 u8 8),Z3641,(R (R Z7541 u47 47) u104 104),(R Z323 u8 8)⟩,⟨(R Z1015 u52 52),(R Z4810 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1634,Z6062,Z1634,Z1634⟩,⟨(R u101 Z2738 101),(R (R Z6858 u47 47) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3879,Z7720,(R Z590 u44 44)⟩,⟨(R Z1200 u85 85),Z5093,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6303,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2946,Z6980,Z2946,Z2946⟩⟩,⟨⟨Z717,Z4286,Z717,Z717⟩,⟨(R u91 Z1378 91),Z5388,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3201,Z7131,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7428,(R u1 Z100 1)⟩,⟨Z890,Z4682,Z890,Z890⟩,⟨Z1539,Z5850,Z1539,Z1539⟩,⟨Z2574,Z6764,Z2574,Z2574⟩⟩,⟨⟨Z387,Z3718,(R (R (R Z7573 u21 21) u47 47) u85 85),Z387⟩,⟨Z1036,(R Z4843 u8 8),Z1036,Z1036⟩,⟨(R Z1734 u38 38),Z6106,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2794,(R (R Z6888 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z618,(R Z4026 u8 8),(R (R Z7809 u47 47) u104 104),Z618⟩,⟨Z1235,Z5125,Z1235,Z1235⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6350 u21 21) u85 85),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2980 121),(R Z7029 u47 47),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z757,Z4370,Z757,Z757⟩,⟨(R u27 Z1397 27),(R Z5460 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,Z6510,Z2341,Z2341⟩,⟨(R Z3259 u128 128),(R Z7172 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3542,(R Z7466 u104 104),(R Z166 u8 8)⟩,⟨Z929,(R Z4757 u8 8),Z929,Z929⟩,⟨(R u27 Z1558 27),Z5974,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2621 116),(R Z6792 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3789,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1136,(R Z4870 u8 8),Z1136,Z1136⟩,⟨(R u37 Z1880 37),Z6157,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,(R Z6927 u47 47),Z2841,Z2841⟩⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,⟨Z1251,Z5163,Z1251,Z1251⟩,⟨(R (R (R Z2191 u35 35) u44 44) u47 47),Z6389,(R (R (R Z2191 u35 35) u44 44) u47 47),(R (R (R Z2191 u35 35) u44 44) u47 47)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7072,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z776,Z4450,Z776,Z776⟩,⟨Z1447,(R Z5504 u56 56),Z1447,Z1447⟩,⟨Z2379,(R Z6608 u104 104),Z2379,Z2379⟩,⟨Z3319,(R (R Z7320 u21 21) u85 85),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7371 u104 104),(R u65 Z25 65)⟩,⟨Z809,Z4534,Z809,Z809⟩,⟨Z1508,(R Z5721 u56 56),Z1508,Z1508⟩,⟨(R u108 Z2462 108),(R Z6684 u47 47),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3602,Z7506,(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z982 91),(R Z4793 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1608,Z6038,Z1608,Z1608⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6824 u47 47),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3859,Z7650,(R u27 Z531 27)⟩,⟨Z1180,Z5073,Z1180,Z1180⟩,⟨(R Z1957 u104 104),(R Z6276 u47 47),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2927 57),Z6957,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z705,Z4222,Z705,Z705⟩,⟨(R u74 Z1352 74),Z5318,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2268 108),(R (R Z6425 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3172,(R (R Z7104 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,Z7409,(R u65 Z65 65)⟩,⟨Z826,Z4622,Z826,Z826⟩,⟨Z1526,(R (R Z5783 u56 56) u100 100),Z1526,Z1526⟩,⟨Z2547,Z6729,Z2547,Z2547⟩⟩,⟨⟨Z334,Z3670,(R Z7552 u47 47),Z334⟩,⟨(R u116 Z1022 116),(R Z4815 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1644,Z6078,Z1644,Z1644⟩,⟨Z2758,(R Z6869 u47 47),Z2758,Z2758⟩⟩,⟨⟨Z596,Z3891,(R Z7754 u47 47),Z596⟩,⟨Z1206,Z5099,Z1206,Z1206⟩,⟨(R u57 Z2067 57),(R Z6317 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),Z6990,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z729,Z4302,Z729,Z729⟩,⟨(R u91 Z1382 91),Z5420,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),(R Z6461 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3205 u128 128),(R Z7136 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3475,Z7434,(R u65 Z117 65)⟩,⟨Z901,Z4702,Z901,Z901⟩,⟨Z1543,(R Z5870 u56 56),Z1543,Z1543⟩,⟨(R u116 Z2580 116),Z6773,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z396,Z3743,(R (R Z7578 u21 21) u85 85),Z396⟩,⟨Z1108,(R (R Z4849 u8 8) u100 100),Z1108,Z1108⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z6117 u21 21) u85 85),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2802,(R Z6896 u47 47),Z2802,Z2802⟩⟩,⟨⟨Z631,(R Z4042 u8 8),(R (R Z7817 u104 104) u128 128),Z631⟩,⟨Z1239,(R Z5134 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2145 108),Z6358,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7054,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z761,Z4398,Z761,Z761⟩,⟨(R u27 Z1401 27),(R Z5467 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),Z6527,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3265,Z7297,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z188,Z3551,(R Z7478 u128 128),Z188⟩,⟨Z933,(R Z4762 u8 8),Z933,Z933⟩,⟨(R u27 Z1565 27),Z5986,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R u99 Z2630 99) 116),(R Z6798 u104 104),(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3814,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u74 Z492 74)⟩,⟨Z1140,(R Z4884 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1891 101),Z6164,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2855,(R (R Z6933 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨Z679,Z4118,Z679,Z679⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5176,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),Z6394,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3106 57),Z7080,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z781,Z4466,Z781,Z781⟩,⟨Z1477,(R Z5517 u56 56),Z1477,Z1477⟩,⟨Z2417,(R Z6618 u104 104),Z2417,Z2417⟩,⟨Z3331,(R (R Z7326 u21 21) u85 85),Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35530 ok35530)
