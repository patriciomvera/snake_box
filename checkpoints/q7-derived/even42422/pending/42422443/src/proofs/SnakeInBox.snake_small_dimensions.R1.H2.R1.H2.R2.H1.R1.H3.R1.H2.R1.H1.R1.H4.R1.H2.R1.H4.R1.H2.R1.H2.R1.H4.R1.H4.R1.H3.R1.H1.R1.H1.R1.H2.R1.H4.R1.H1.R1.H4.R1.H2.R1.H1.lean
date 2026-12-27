import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s41066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 9445399575458545303564) (lf 57349)) (node (lf 6912548903) (lf 1026927928028200990) (lf 6912548903) (lf 6912548903)) (node (lf 17114341567) (lf 963864887921655852) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194702) (lf 9371846805035894243374) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1155211) (lf 3342661) (lf 140747018862606) (lf 1155211)) (node (lf 846773498580074636) (lf 954858787842981934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7896134315035445444742) (lf 6198817663272125448220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843396968488) (lf 9298276029010826690656) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 954862087250813074) (lf 3187075) (lf 8781442897289941483546) (lf 954862087250813074)) (node (lf 93091568025196665124454420) (lf 1116999922857476160) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1679561) (lf 9371972895929856196636) (lf 1679561) (lf 1679561)) (node (lf 16980582645) (lf 12013748250) (lf 16980582645) (lf 16980582645))) (node (node (lf 86322065875085) (lf 900827138058944536) (lf 8117450194722365145136) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 1135032459752079460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101141145) (lf 9298185926231953539112) (lf 15101141145) (lf 15101141145)) (node (lf 115457138711704186634747966) (lf 8190984947447971807240) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3490077) (lf 120955675049996) (lf 1335443)) (node (lf 2751766537) (lf 900827139132686376) (lf 2751766537) (lf 2751766537)) (node (lf 11806492703664705568816) (lf 864793392700719162) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821471) (lf 8265006138411358617658) (lf 17248821471) (lf 17248821471))) (node (node (lf 43433863667727) (lf 3490133) (lf 8781541969884674048014) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 878307492533633076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1646789) (lf 9150341751067296202780) (lf 1646789) (lf 1646789)) (node (lf 1648378493358686254) (lf 16577003528) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7895918115861830975622) (lf 136348770959427) (lf 122056797306916) (lf 7895918115861830975622)) (node (lf 516119) (lf 1117002668079775816) (lf 516119) (lf 516119)) (node (lf 64327672045637) (lf 8412724190796216795166) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089207) (lf 14765416540) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 711654512359882780) (lf 9445624786226239815748) (lf 52228882915343)) (node (lf 35738221912093) (lf 1144052856904466556) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853147) (lf 8412526040109193527340) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841377) (lf 8781316786604770230280) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 8117414146134136815628) (lf 4764803079)) (node (lf 3959808045) (lf 1144021519011135528) (lf 3959808045) (lf 3959808045)) (node (lf 680003) (lf 1135017066924834888) (lf 680003) (lf 680003)) (node (lf 827461) (lf 9298167925027583557696) (lf 827461) (lf 827461))) (node (node (lf 97316511015049) (lf 3375457) (lf 130851816718356) (lf 97316511015049)) (node (lf 106114751783081) (lf 1144021519816441908) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794243) (lf 7379481341585722294300) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 806234502648332300) (lf 1007733) (lf 1007733))) (node (node (lf 828746454143238280) (lf 107214867136570) (lf 108864805060676) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 1117009268907638868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443416725) (lf 8412499016312405999656) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 1153019921904435236) (lf 16980598971) (lf 16980598971))) (node (node (lf 303139) (lf 954870333855924252) (lf 303139) (lf 303139)) (node (lf 139100906021037) (lf 1008892088102420508) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492372788973043740) (lf 8412616112101741101100) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249067233) (lf 8117306057544056471560) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9740205143286557491204) (lf 3440955) (lf 81373390077966) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 1026927928967725100) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 1144039659342381156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 9150611991234194735176) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1220629) (lf 3260783) (lf 9445624759837960749076) (lf 1220629)) (node (lf 7084346957107568115856) (lf 1135014320964337722) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7449862223) (lf 9298059818845317169180) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 806241099852414990) (lf 2056371) (lf 2056371))) (node (node (lf 8043618171440365453450) (lf 136352529252472) (lf 7231916400593078714404) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 1144031966183538774) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 9371810772940340330536) (lf 14430150857) (lf 14430150857)) (node (lf 141304224768221) (lf 1153029268759904324) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517145063587) (lf 783713205909569566) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298010295745849426076) (lf 810740301567524904) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976408625308) (lf 9371954890327439704108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3416479) (lf 8781541966586139164680) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 6936669403027247153164) (lf 548871)) (node (lf 11342766215) (lf 1134993976845107230) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 1116987275252531244) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918370892693662) (lf 9150620984139798331438) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 147336437276676) (lf 3293511) (lf 8117306060842591354894) (lf 147336437276676)) (node (lf 26941189316623) (lf 1008913530592428078) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 8412426952121298173980) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 9298194966416557129828) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080579607) (lf 3416479) (lf 7305793443383040573466) (lf 2080579607)) (node (lf 103915996881045) (lf 1144021520621748288) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101141137) (lf 9372062967922403770396) (lf 15101141137) (lf 15101141137)) (node (lf 16980549861) (lf 1071955127940530202) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 1008889888743620632) (lf 8191246178216592326704) (lf 121506572230797)) (node (lf 35738222026797) (lf 1144039662764933220) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008923978503880856) (lf 9371981909726180720680) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358985951) (lf 6051171642093026263048) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 872488965) (lf 3195173) (lf 6493992581253686394892) (lf 872488965)) (node (lf 92919941079177) (lf 963877533915988008) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 1135009370343440442) (lf 141300197744817) (lf 141300197744817)) (node (lf 2105569) (lf 9371846811632964010042) (lf 2105569) (lf 2105569))) (node (node (lf 1216014783430770703) (lf 3424599) (lf 6051225691885624573972) (lf 1216014783430770703)) (node (lf 1450033) (lf 963869285632622644) (lf 1450033) (lf 1450033)) (node (lf 745551) (lf 6641602571436743295004) (lf 745551) (lf 745551)) (node (lf 16040943791) (lf 882803942382665736) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261021641035644936) (lf 107212853870620) (lf 107763951239216) (lf 1261021641035644936)) (node (lf 1515687) (lf 1144024265844047944) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879316) (lf 7379472340983537303592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 15973376110) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014032031887) (lf 774704907143184412) (lf 8781650085962545086532) (lf 105014032031887)) (node (lf 68723570810925) (lf 864774701003046936) (lf 68723570810925) (lf 68723570810925)) (node (lf 14698569883) (lf 8412553061706957799468) (lf 14698569883) (lf 14698569883)) (node (lf 70927023611969) (lf 8117261021547782684680) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 8191237151226128269324) (lf 11208302727)) (node (lf 163831125213218) (lf 878300894926897196) (lf 163831125213218) (lf 163831125213218)) (node (lf 1728707) (lf 1144030863249358932) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 9372062987713613070400) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731940489) (lf 3539297) (lf 7305649324896429572116) (lf 9731940489)) (node (lf 12953460911) (lf 900827140340645946) (lf 12953460911) (lf 12953460911)) (node (lf 1925259) (lf 7084360458003596869660) (lf 1925259) (lf 1925259)) (node (lf 111830139851395718072385586) (lf 1112492471449255948) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845128286226) (lf 109964250185800) (lf 140750642741316) (lf 10404224882845128286226)) (node (lf 3825639449) (lf 1144030866671910996) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 7084360464600666636328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 1112510066051481648) (lf 16846250171) (lf 16846250171))) (node (node (lf 1017911383462019235) (lf 1026906486276390940) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139101174472885) (lf 1134992877669023772) (lf 139101174472885) (lf 139101174472885)) (node (lf 121510733455517) (lf 9371846803936382615596) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224751809) (lf 7305703361494888349704) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 84122371432583) (lf 3277117) (lf 9445399576558056931342) (lf 84122371432583)) (node (lf 4094009381) (lf 1116999921515298860) (lf 4094009381) (lf 4094009381)) (node (lf 1026937276964839618) (lf 1135043455203901560) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 9298194951023394340936) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 3482023) (lf 96767358402586) (lf 46732801187861)) (node (lf 417827) (lf 900827140743299136) (lf 417827) (lf 417827)) (node (lf 1827023) (lf 8265105201110486532124) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 891811142040076302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 139651064135806) (lf 8117414159328276348964) (lf 33537051025429)) (node (lf 16711622825) (lf 1035951072684589152) (lf 16711622825) (lf 16711622825)) (node (lf 16711950551) (lf 8486403086197690269736) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719037) (lf 1071977669606621276) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229436579) (lf 878304192522305566) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 954855489643642920) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701855) (lf 9371972904725949218860) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 78074720927756) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 8191048000041778364428) (lf 9518817198302440767492)) (node (lf 11745419399) (lf 878296496611885096) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 1026916382216585262) (lf 1581121) (lf 1581121)) (node (lf 1585337444088922204) (lf 8264979113515059462196) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 95118293082253) (lf 3195211) (lf 7305757407988951777294) (lf 95118293082253)) (node (lf 7449468943) (lf 1116988374428614702) (lf 7449468943) (lf 7449468943)) (node (lf 4899512329) (lf 6420223628153316507676) (lf 4899512329) (lf 4899512329)) (node (lf 24428642404) (lf 9372081021903331885156) (lf 24428642404) (lf 24428642404))) (node (node (lf 10671562903) (lf 3383707) (lf 8781541976481743814682) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 963880284506996808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 7895981169550786134046) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 12617932860) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730837) (lf 1035911486507892760) (lf 8117450201319434911804) (lf 121508719730837)) (node (lf 33539064504349) (lf 1135033563021803622) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867118911640) (lf 8264925065921484406828) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140203773386943) (lf 5682263782215928414216) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 6936768482219049484300) (lf 1409392645)) (node (lf 101716168319113) (lf 1026927928699289640) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305118384) (lf 1116998270368809024) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 9298185936127558189114) (lf 15369789603) (lf 15369789603))) (node (node (lf 6420178585566483398790) (lf 3195229) (lf 8781343814799604269076) (lf 6420178585566483398790)) (node (lf 35737416605737) (lf 1026927929504596020) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679555) (lf 7822194192156302082076) (lf 1679555) (lf 1679555)) (node (lf 17114718415) (lf 1071955126732570632) (lf 17114718415) (lf 17114718415))) (node (node (lf 1261038683667202056) (lf 107213659177000) (lf 130853695766576) (lf 1261038683667202056)) (node (lf 1466535) (lf 963886881576763476) (lf 1466535) (lf 1466535)) (node (lf 14295916693) (lf 8412490009113151242280) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 17180917879) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 8781650099156684619868) (lf 122608365592719)) (node (lf 106115557187765) (lf 1143997877900525592) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605909) (lf 7379562415175108132908) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926620958785) (lf 107761266884616) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3522869) (lf 8191246158425383026700) (lf 13355835527)) (node (lf 3288702989) (lf 878307491996762156) (lf 3288702989) (lf 3288702989)) (node (lf 55530236715013) (lf 1026943870007279712) (lf 55530236715013) (lf 55530236715013)) (node (lf 125909249589412) (lf 9150539933640156676168) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1204243) (lf 3195245) (lf 7231970434992514236436) (lf 1204243)) (node (lf 11879686313) (lf 1008908580441292858) (lf 11879686313) (lf 11879686313)) (node (lf 1679501) (lf 8486340029205837201436) (lf 1679501) (lf 1679501)) (node (lf 2007251) (lf 1112497969007476748) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501148690) (lf 117660831580246) (lf 140750776959046) (lf 10404369013426501148690)) (node (lf 8120705081) (lf 1026938375871692886) (lf 8120705081) (lf 8120705081)) (node (lf 12618104422856248573974) (lf 9150422822457658785832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067579) (lf 1112510066856788028) (lf 8658067579) (lf 8658067579))) (node (node (lf 29139809902597) (lf 1116978478823964700) (lf 29139809902597) (lf 29139809902597)) (node (lf 103915996946589) (lf 900806796556959774) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709890928797) (lf 9298113870836938735660) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249018081) (lf 7305757404690416893960) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 92919001391241) (lf 3440961) (lf 90169483231246) (lf 92919001391241)) (node (lf 97318390243469) (lf 1144021519279570988) (lf 97318390243469) (lf 97318390243469)) (node (lf 98530627489893313900199942) (lf 6641584554839210524696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016393) (lf 9372081006510169096264) (lf 8121016393) (lf 8121016393))) (node (node (lf 117108525670547) (lf 3252619) (lf 120956614574106) (lf 117108525670547)) (node (lf 1466531) (lf 963877535526600768) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 8412724189696705167388) (lf 16040714439) (lf 16040714439)) (node (lf 8121131093) (lf 12013699092) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569883) (lf 756688309610414104) (lf 8781532974780047196196) (lf 51131384569883)) (node (lf 4094124059) (lf 1135030264486920288) (lf 4094124059) (lf 4094124059)) (node (lf 16711868569) (lf 8265096200508301541416) (lf 16711868569) (lf 16711868569)) (node (lf 1153060609606975676) (lf 5682227753418909384712) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125906229502117) (lf 900827138461597726) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 1116985076229275688) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 9372062976718496792620) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 96766418878476) (lf 1597575)) (node (lf 1384489) (lf 837761898996252712) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 864790094165835828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321437) (lf 9298023803242437673012) (lf 15101321437) (lf 15101321437))) (node (node (lf 918828891648401546) (lf 3342667) (lf 8781532962685419290638) (lf 918828891648401546)) (node (lf 131403384938639) (lf 1144009972192886830) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 7895963154052764991516) (lf 110514274869385) (lf 110514274869385)) (node (lf 200119438573612) (lf 666607519627640840) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 14429642899) (lf 3539327) (lf 103365099356196) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 1026930675532202056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9371720695450234617886) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 13154312260) (lf 1040503) (lf 1040503))) (node (node (lf 990895282651873428) (lf 1134990678310223896) (lf 8781641074365243818044) (lf 990895282651873428)) (node (lf 68723570860061) (lf 1135043458626453624) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 9297942734051098345516) (lf 6376087579) (lf 6376087579)) (node (lf 9445881518900173848766) (lf 7231790284410349322248) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 8191147079233580695564) (lf 4630683653)) (node (lf 792726454291169416) (lf 1116999921246863400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1153027620231119024) (lf 963880281084444744) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 9298059838636526469184) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 3162463) (lf 107762072190996) (lf 7600842271574514024582)) (node (lf 1369129474381414440) (lf 1116999922052169780) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695939) (lf 9150359765465805717532) (lf 1695939) (lf 1695939)) (node (lf 17248936113) (lf 9395658764) (lf 17248936113) (lf 17248936113))) (node (node (lf 101715094446217) (lf 107214061830190) (lf 120958896275516) (lf 101715094446217)) (node (lf 2023615) (lf 1026937276360065108) (lf 2023615) (lf 2023615)) (node (lf 16443482325) (lf 9371720700947792756776) (lf 16443482325) (lf 16443482325)) (node (lf 8523833403) (lf 1112496871106445348) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459918) (lf 878307490923020316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399665325) (lf 783712106733486108) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718556701) (lf 9298023798844391161900) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304359002337) (lf 130851011411976) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3506487) (lf 8781641047976964751372) (lf 1122313)) (node (lf 368677) (lf 954870334929666092) (lf 368677) (lf 368677)) (node (lf 11953940565910645915652) (lf 1144037460319125600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 9150593976835685220424) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3342701) (lf 8191237155624174780436) (lf 10403094675)) (node (lf 106114751733905) (lf 1035930178205564986) (lf 106114751733905) (lf 106114751733905)) (node (lf 1695823) (lf 8265042150715703230492) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1153019920293822476) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 125357412974692) (lf 130856782774366) (lf 102815008776339)) (node (lf 12953526453) (lf 1117010368419266646) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 7896071247040891846696) (lf 14967038103) (lf 14967038103)) (node (lf 8658067517) (lf 1112510067393658948) (lf 8658067517) (lf 8658067517))) (node (node (lf 88255274378863047984037892) (lf 1144000076588236828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 1116979578671136798) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8265136760400524181660) (lf 9371909854331165917228) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3252619) (lf 8781532959386884407304) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900803498022609030) (lf 3195205) (lf 108861181181966) (lf 900803498022609030)) (node (lf 103365905588388) (lf 878304193596047406) (lf 103365905588388) (lf 103365905588388)) (node (lf 118210990497927) (lf 9371846792941266337816) (lf 118210990497927) (lf 118210990497927)) (node (lf 8120999977) (lf 9298276022413756923988) (lf 8120999977) (lf 8120999977))) (node (node (lf 117110136316053) (lf 3449251) (lf 6936714446720102334490) (lf 117110136316053)) (node (lf 33538661720085) (lf 1026927930309902400) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714383) (lf 9371954881531346681884) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 792714906264010772) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569869) (lf 878300893584719896) (lf 8781641061171104284708) (lf 51131384569869)) (node (lf 138001394393243) (lf 1035953267949748324) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711852233) (lf 9298167911833444024360) (lf 16711852233) (lf 16711852233)) (node (lf 1153060609204125884) (lf 6936606350433440595976) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1026919682631049378) (lf 963877533244899358) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341855) (lf 837764098355052588) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 7084387489496965791790) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260685) (lf 6936642381429482881036) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 84671790792716) (lf 286725)) (node (lf 6912598055) (lf 1035914785042776094) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 1008900884195442732) (lf 12819325103) (lf 12819325103)) (node (lf 8265145767599913156766) (lf 8486511175887282241582) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1171595) (lf 3162439) (lf 6936714440123032567822) (lf 1171595)) (node (lf 1433647) (lf 954870335063883822) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 7379409283991684235292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621351947657871400) (lf 9372063005305799114848) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 954862087519248530) (lf 3219847) (lf 7231970438291049119770) (lf 954862087519248530)) (node (lf 103916265447589) (lf 1135012668542779456) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843405) (lf 9150620974244193681436) (lf 1843405) (lf 1843405)) (node (lf 16712114405) (lf 16577151002) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186389) (lf 954846693215076376) (lf 8191237171017337569328) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 1135032463510175844) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711950489) (lf 9371972902526925963304) (lf 16711950489) (lf 16711950489)) (node (lf 115457138711704186634616894) (lf 8781280757807751200776) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3440927) (lf 122055186694156) (lf 1597587)) (node (lf 3288670217) (lf 954855489308098600) (lf 3288670217) (lf 3288670217)) (node (lf 11806492703664571351088) (lf 1008908580776837178) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1843421) (lf 9298023806540972556346) (lf 1843421) (lf 1843421))) (node (node (lf 1215997190170861574) (lf 3539285) (lf 8191345238716696985614) (lf 1215997190170861574)) (node (lf 1071961176731410574) (lf 900818890849321012) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13490495625) (lf 9297915703657241051164) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740299874350) (lf 806234502379896840) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1253401) (lf 83572548526104) (lf 130852890460196) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1117002671837872200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51132995510293) (lf 9298185920734395400222) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023655) (lf 16577691740) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777399830) (lf 878288799225069596) (lf 8191345268403510935620) (lf 10551960982613777399830)) (node (lf 68723839311917) (lf 702645114417414168) (lf 68723839311917) (lf 68723839311917)) (node (lf 14967070931) (lf 9297969755648862617644) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841345) (lf 84671522357256) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 8781496932788888633356) (lf 4764852231)) (node (lf 1342104577880981538) (lf 783720902490964012) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 811075) (lf 1144024266179592264) (lf 811075) (lf 811075)) (node (lf 827429) (lf 9371954901322555981888) (lf 827429) (lf 827429))) (node (node (lf 9731956873) (lf 3440993) (lf 140747421515796) (lf 9731956873)) (node (lf 97318524493969) (lf 864793392365174842) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925315) (lf 8412499009715336232988) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 1112479277309526028) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 105562781081664) (lf 120959433146436) (lf 1269787)) (node (lf 1515577) (lf 1135023663659057236) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 8486285992607378423848) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816747) (lf 846775148047990832) (lf 17114816747) (lf 17114816747))) (node (node (lf 6644080675) (lf 963877533110681628) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021021) (lf 1026906486611935260) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492374438441811996) (lf 8486403088396713525292) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249067201) (lf 8191093033839028895752) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9740205152082650513412) (lf 3506491) (lf 6493920524759159963662) (lf 9740205152082650513412)) (node (lf 3288703013) (lf 1035922481624170540) (lf 3288703013) (lf 3288703013)) (node (lf 954875284611965122) (lf 1117019161089736806) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1108016365720846502) (lf 9298185943824139583560) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004497941) (lf 3285391) (lf 8781641052375011262484) (lf 29139004497941)) (node (lf 1466419) (lf 1144016569262653498) (lf 1466419) (lf 1466419)) (node (lf 6375989263) (lf 9371846795140289593372) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 846775145766289422) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 138548129915004) (lf 8117360116132747804708) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 1026943869671735392) (lf 12953526425) (lf 12953526425)) (node (lf 16711868629) (lf 7822320299542938452008) (lf 16711868629) (lf 16711868629)) (node (lf 141304224768189) (lf 1112510067527876678) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905424130211) (lf 878297595452440606) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808193998979228) (lf 837761899331797032) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 8486529189186280128556) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 9445624753240890982408) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3375385) (lf 7231817308207136849932) (lf 286739)) (node (lf 15503532199) (lf 1144001176099864606) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 1135001673762045996) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 9371981913024715604014) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 147337511018500) (lf 3342663) (lf 7231916388498450808846) (lf 147337511018500)) (node (lf 34637904994319) (lf 1026916381881040942) (lf 34637904994319) (lf 34637904994319)) (node (lf 4899528773) (lf 9150296715071022415900) (lf 4899528773) (lf 4899528773)) (node (lf 16846282987) (lf 9371981942711529554020) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838675991) (lf 3441021) (lf 8117450182627737239578) (lf 5838675991)) (node (lf 134702859460773) (lf 954873081494143048) (lf 134702859460773) (lf 134702859460773)) (node (lf 1646737) (lf 9372080982320913285148) (lf 1646737) (lf 1646737)) (node (lf 16980549845) (lf 1112519960179884058) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730843) (lf 1008913529116033048) (lf 8191345257408394657840) (lf 121508719730843)) (node (lf 35738222026781) (lf 1117019160754192486) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867253227672) (lf 9298275998224501112872) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304358985919) (lf 6936615357632695353352) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 6936714439023520940044) (lf 1409359877)) (node (lf 97318121824393) (lf 1008898684836642856) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 900825488254632000) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 9298167921729048674362) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593105864873598982) (lf 3490135) (lf 6936669407425293664276) (lf 9961593105864873598982)) (node (lf 26941189365801) (lf 1008905281906409524) (lf 26941189365801) (lf 26941189365801)) (node (lf 745539) (lf 6862963500321660567580) (lf 745539) (lf 745539)) (node (lf 17114718439) (lf 1112496869227397128) (lf 17114718439) (lf 17114718439))) (node (node (lf 1261038683667218452) (lf 86871083409438) (lf 108863462883376) (lf 1261038683667218452)) (node (lf 1515671) (lf 1144024264971190339) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509764628) (lf 7822194198753371848744) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018101) (lf 16577839214) (lf 17249018101) (lf 17249018101))) (node (node (lf 122606218076303) (lf 783712106397941788) (lf 9445804930211334963268) (lf 122606218076303)) (node (lf 68723570810909) (lf 900803498022076440) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846119067) (lf 9150422824656682041388) (lf 16846119067) (lf 16846119067)) (node (lf 70926889590881) (lf 90169080578056) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 8781532961585907662860) (lf 13355786375)) (node (lf 1417261) (lf 837764098019508268) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 1008923973939626070) (lf 1859779) (lf 1859779)) (node (lf 134705543946405) (lf 9372081002112122585152) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879456909) (lf 3211625) (lf 8117306064141126238228) (lf 11879456909)) (node (lf 11879702673) (lf 954865384912748602) (lf 11879702673) (lf 11879702673)) (node (lf 8634058124478226382986) (lf 7084387479601361141788) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023669) (lf 882803942651101196) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033204142098) (lf 116557897359444) (lf 120959567364166) (lf 10404368998033204142098)) (node (lf 8120639541) (lf 1008923973604081750) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 9297969753449839362088) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 1071955129416925232) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351717) (lf 1026927927893983260) (lf 1351717) (lf 1351717)) (node (lf 106115557073053) (lf 1144000076923781148) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053766813) (lf 7896161321232462676012) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 8117360100739585015816) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 92918464454791) (lf 3350935) (lf 84671925010446) (lf 92918464454791)) (node (lf 3020201997) (lf 1135001673426501676) (lf 3020201997) (lf 3020201997)) (node (lf 1630279) (lf 1144050654458658936) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 9371981927318366765128) (lf 8121016421) (lf 8121016421))) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 103364428267546) (lf 83418980840616371656237060)) (node (lf 417811) (lf 954868683447631936) (lf 417811) (lf 417811)) (node (lf 1958095) (lf 8412679153700431380508) (lf 1958095) (lf 1958095)) (node (lf 2007157) (lf 1071955127135223822) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 702645114081869848) (lf 7305793448880598712356) (lf 51129237069845)) (node (lf 16711622809) (lf 1117015862219309152) (lf 16711622809) (lf 16711622809)) (node (lf 15101255833) (lf 9150485872852442087464) (lf 15101255833) (lf 15101255833)) (node (lf 141304224522429) (lf 1153057309057876060) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 99517413531813) (lf 864777999202385950) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 1008898685172187176) (lf 4362592287) (lf 4362592287)) (node (lf 69825364451359) (lf 9150620983040286703660) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178761) (lf 6493893502061884063756) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 8781343810401557757964) (lf 1138823)) (node (lf 15503581351) (lf 783718703467708456) (lf 15503581351) (lf 15503581351)) (node (lf 35738356260913) (lf 1035923581471342638) (lf 35738356260913) (lf 35738356260913)) (node (lf 193522637217886) (lf 9297996781644673400884) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 112711552868493) (lf 3244363) (lf 8117414147233648443406) (lf 112711552868493)) (node (lf 97318524477583) (lf 1116999921649516590) (lf 97318524477583) (lf 97318524477583)) (node (lf 1477220814650114056) (lf 6862945485923151052828) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 24428445740) (lf 9372081032898448162936) (lf 24428445740) (lf 24428445740))) (node (node (lf 10268893319) (lf 3408255) (lf 8191345245313766752282) (lf 10268893319)) (node (lf 9002857885867424759972) (lf 1008916277022687304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 8264916051025648255006) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 16577429564) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730829) (lf 1035935126880305176) (lf 8781532987974186729532) (lf 121508719730829)) (node (lf 68723570860085) (lf 1144040758518464614) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 8412499018511429255212) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 81372987424776) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 7231916387398939181068) (lf 2483134469)) (node (lf 101716705222793) (lf 1035920282600914984) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 1135012668878323776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772475619) (lf 9298194943326812946490) (lf 15772475619) (lf 15772475619))) (node (node (lf 7600770206283894702214) (lf 3277149) (lf 90169885884436) (lf 7600770206283894702214)) (node (lf 1369121227842879528) (lf 1035926879670681652) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1794253) (lf 8264916049926136627228) (lf 1794253) (lf 1794253)) (node (lf 17114718383) (lf 1153019920025387016) (lf 17114718383) (lf 17114718383))) (node (node (lf 84122774184073) (lf 94567664803884) (lf 140749300564016) (lf 84122774184073)) (node (lf 1466519) (lf 1008922874092453972) (lf 1466519) (lf 1466519)) (node (lf 121510330785989) (lf 8486276985408123666472) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 17181892736) (lf 2056315) (lf 2056315))) (node (node (lf 855771350710796430) (lf 837755301926486044) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187757) (lf 711654512695427100) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725987057749) (lf 8265006130714777223212) (lf 68725987057749) (lf 68725987057749)) (node (lf 14167680482238421467232) (lf 108860778528776) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 8781541968785162420236) (lf 13355901063)) (node (lf 401453) (lf 900814492802809900) (lf 401453) (lf 401453)) (node (lf 11953940565910847266882) (lf 1035951069262037088) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099004218327990436) (lf 9298113886230101524552) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812111379) (lf 3244397) (lf 8117414150532183326740) (lf 1812111379)) (node (lf 106114751766673) (lf 1008913531397734458) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738501) (lf 9150422815860589019164) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 990890333708189708) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 123154967126112) (lf 122060555403356) (lf 87421711769747)) (node (lf 3825541145) (lf 1035945571368353878) (lf 3825541145) (lf 3825541145)) (node (lf 14967038163) (lf 9297996775047603634216) (lf 14967038163) (lf 14967038163)) (node (lf 70926889607261) (lf 1112511166368432188) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 55528894308389) (lf 1116999920441557020) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 963857191340261406) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218653) (lf 9371900847131911159852) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018049) (lf 8117414143935113560072) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 110511187435657) (lf 3522881) (lf 96766553096206) (lf 110511187435657)) (node (lf 103915728511117) (lf 810743599766863918) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217785703672605851654) (lf 9297915701458217795608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016361) (lf 8412724220483030745172) (lf 8121016361) (lf 8121016361))) (node (node (lf 117110136283283) (lf 3375481) (lf 122056126218266) (lf 117110136283283)) (node (lf 1466515) (lf 1008911878976176192) (lf 1466515) (lf 1466515)) (node (lf 13893165199) (lf 8486511165991677591580) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 9933086740) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 878294296514854936) (lf 8117459195324550135844) (lf 33537050976269)) (node (lf 4228341787) (lf 1144037459983581280) (lf 4228341787) (lf 4228341787)) (node (lf 15101239497) (lf 9298113868637915480104) (lf 15101239497) (lf 15101239497)) (node (lf 9445872513900345000124) (lf 76974940848136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810742502202319010) (lf 954849991749959710) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8523341883) (lf 1134999474738790440) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 9372080991117006307372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 81373255860236) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 103363488743436) (lf 1204363)) (node (lf 2751782921) (lf 864783496760524840) (lf 2751782921) (lf 2751782921)) (node (lf 96718788228421268288241712) (lf 900818891184865332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345490653) (lf 9371846808334429126708) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 7527046286980976582794) (lf 3375445) (lf 9445615749340171108366) (lf 7527046286980976582794)) (node (lf 131404458745999) (lf 837768496066019380) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646791) (lf 8264898035527627112476) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 9127223304) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3178881) (lf 107763145932836) (lf 10671546503)) (node (lf 516153) (lf 1026930679290298440) (lf 516153) (lf 516153)) (node (lf 8043744303020015894674) (lf 9298023791147809767454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 16577495108) (lf 974951) (lf 974951))) (node (node (lf 990895282651873420) (lf 1135014318682636312) (lf 8117459212916736180292) (lf 990895282651873420)) (node (lf 35738221977645) (lf 1144050654123114616) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967087323) (lf 9371729710346070769708) (lf 14967087323) (lf 14967087323)) (node (lf 9408965512754617893054) (lf 7305577260705321746440) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 8781442889593360089100) (lf 4630814725)) (node (lf 828755251310133384) (lf 1134999474403246120) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1153027620096901296) (lf 1026930675867746376) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778806341) (lf 9371846814931498893376) (lf 6778806341) (lf 6778806341))) (node (node (lf 79724190736521) (lf 3211615) (lf 108861583835156) (lf 79724190736521)) (node (lf 97318524526761) (lf 1135006071473012788) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794255) (lf 9297933718055750565916) (lf 1794255) (lf 1794255)) (node (lf 1958065) (lf 12013633548) (lf 1958065) (lf 1958065))) (node (node (lf 10268876937) (lf 98965711314996) (lf 122058407919676) (lf 10268876937)) (node (lf 1368215) (lf 1035944471856726100) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 6641611585233067819048) (lf 14832803989) (lf 14832803989)) (node (lf 17114833147) (lf 891811143516471332) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552427150) (lf 900805696709787676) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665309) (lf 864776900026302492) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492374438441861204) (lf 9371810775139363586092) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304359002305) (lf 140746616209416) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 9445723834631716569100) (lf 22541666164743)) (node (lf 4094009357) (lf 1008900883859898412) (lf 4094009357) (lf 4094009357)) (node (lf 125907840344261) (lf 1035953268285292644) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 9298167929425630068808) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3162479) (lf 8781532965983954173972) (lf 14161191059)) (node (lf 12953460905) (lf 1116994971498381370) (lf 12953460905) (lf 12953460905)) (node (lf 6375989319) (lf 8412616103305648078876) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 12013649934) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 126453502009446) (lf 140752387571806) (lf 6862900449933387776138)) (node (lf 12416622761) (lf 1135024763170685014) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 8265006128515753967656) (lf 14430036119) (lf 14430036119)) (node (lf 8389566557) (lf 1112511166905303108) (lf 8389566557) (lf 8389566557))) (node (node (lf 88255274414894044026257412) (lf 1144021518205829148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 1134993977180651550) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811344028) (lf 8412724198492798189612) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293443) (lf 9445615746041636225032) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812294115631238) (lf 3227973) (lf 120955809267726) (lf 900812294115631238)) (node (lf 96768634421388) (lf 864786795295408174) (lf 96768634421388) (lf 96768634421388)) (node (lf 127007083520135) (lf 9150593950447406153752) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778593321) (lf 9150612004428334268512) (lf 6778593321) (lf 6778593321))) (node (node (lf 117110136348821) (lf 3473785) (lf 7231862351899992031258) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 1035933476740448320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1695945) (lf 8486529180390187106332) (lf 1695945) (lf 1695945)) (node (lf 7852564565) (lf 882803943187972116) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164998020038606868) (lf 864774700667502616) (lf 8781650068370359042084) (lf 10478164998020038606868)) (node (lf 855787295844221082) (lf 1035953271707844708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14295834777) (lf 9371954888128416448552) (lf 14295834777) (lf 14295834777)) (node (lf 2089087) (lf 7231754255613330292744) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631073957) (lf 1008893187278503966) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575611) (lf 864785696119324716) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612375) (lf 9297996778346138517550) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 6051225687487578062860) (lf 155655)) (node (lf 11342766243) (lf 1116979578335592478) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 1026915282704957484) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194654) (lf 8486529190285791756334) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1269899) (lf 3211591) (lf 7231862345302922264590) (lf 1269899)) (node (lf 3288719375) (lf 963865987097739310) (lf 3288719375) (lf 3288719375)) (node (lf 8486466154191170060422) (lf 7895918118056491204636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843396739112) (lf 9372081019704308629600) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 954862087519273109) (lf 3375485) (lf 8117414153830718210074) (lf 954862087519273109)) (node (lf 103916265447573) (lf 1135014321366990912) (lf 103916265447573) (lf 103916265447573)) (node (lf 1679505) (lf 9298194926834138529820) (lf 1679505) (lf 1679505)) (node (lf 16712114389) (lf 882803943590625306) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230805) (lf 954870333587488792) (lf 8781532981377116962864) (lf 121506572230805)) (node (lf 1548349) (lf 1144039659006836836) (lf 1548349) (lf 1548349)) (node (lf 16711753881) (lf 9150620980841263448104) (lf 16711753881) (lf 16711753881)) (node (lf 115457101795695841518534718) (lf 5460875831733246869512) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597603) (lf 3490079) (lf 130851279847436) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 954870334661230632) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691421873) (lf 1026922979286351930) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821469) (lf 8412616119798322495546) (lf 17248821469) (lf 17248821469))) (node (node (lf 1216014782356905990) (lf 3359063) (lf 9445723835731228196878) (lf 1216014782356905990)) (node (lf 8781505959783715618958) (lf 900827139937992756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13490495625) (lf 9371702679952213475356) (lf 13490495625) (lf 13490495625)) (node (lf 16040943847) (lf 806241099449761800) (lf 16040943847) (lf 16040943847))) (node (node (lf 13745439023113) (lf 107212585435160) (lf 140748495257636) (lf 13745439023113)) (node (lf 1515699) (lf 1135017066589290568) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879364) (lf 9371972897029367824414) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023639) (lf 14899634270) (lf 2023639) (lf 2023639))) (node (node (lf 87421577519247) (lf 756690508633669660) (lf 8781641078763290329156) (lf 87421577519247)) (node (lf 68723839311901) (lf 756688309945958424) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846151899) (lf 7084387488397454164012) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808609) (lf 6493947543058389352456) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 7305793435686459179020) (lf 9597689991)) (node (lf 163830319906850) (lf 783720897659125804) (lf 163830319906850) (lf 163830319906850)) (node (lf 1614019) (lf 1008922874427998292) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9298185939426093072448) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456911) (lf 3490145) (lf 6936714443421567451156) (lf 11879456911)) (node (lf 11879702697) (lf 878307492936286266) (lf 11879702697) (lf 11879702697)) (node (lf 1925339) (lf 9150368772665060474908) (lf 1925339) (lf 1925339)) (node (lf 958515) (lf 806241099718197260) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 107215269789760) (lf 122058944790596) (lf 32437673631771)) (node (lf 4362543157) (lf 1135023667417153620) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 9150368779262130241576) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816731) (lf 882803945067020336) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 1008892087766876188) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 1035913685866692636) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890978005) (lf 9150485875051465343020) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304358772929) (lf 9445471630853560107016) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9740205152083657170950) (lf 3522875) (lf 7305577264003856629774) (lf 9740205152083657170950)) (node (lf 4094042157) (lf 1035935128222482476) (lf 4094042157) (lf 4094042157)) (node (lf 1026932878649893058) (lf 1135033559599251558) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108012517094375590) (lf 9371972920119112007752) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46731190542357) (lf 3309935) (lf 9445723839029763080212) (lf 46731190542357)) (node (lf 434227) (lf 1144021520219095098) (lf 434227) (lf 434227)) (node (lf 7449731087) (lf 8412670146501176623132) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 1112492471583473678) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 138551552508028) (lf 8191147092427720228900) (lf 1286173)) (node (lf 16711688377) (lf 1026943873429831776) (lf 16711688377) (lf 16711688377)) (node (lf 14430150809) (lf 8265042157312772997160) (lf 14430150809) (lf 14430150809)) (node (lf 139105067049149) (lf 1071965574978715718) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413499043) (lf 810734803673841694) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 864783497096069160) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 9150611975841031946284) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 8191345235418162102280) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3408153) (lf 7305604284502109274124) (lf 548883)) (node (lf 11745419427) (lf 1144021518340046878) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 1144008873016803372) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9298276001523035996206) (lf 1843297) (lf 1843297))) (node (node (lf 147337511141389) (lf 3408201) (lf 8117360104038119899150) (lf 147337511141389)) (node (lf 61027123601455) (lf 1026927929101942830) (lf 61027123601455) (lf 61027123601455)) (node (lf 40136939708425) (lf 9371657643955939688476) (lf 40136939708425) (lf 40136939708425)) (node (lf 137454927306978) (lf 9298276031209849946212) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 5838725143) (lf 3539325) (lf 8781532969282489057306) (lf 5838725143)) (node (lf 134702859460757) (lf 954873085252239432) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843345) (lf 6346436652957855711262) (lf 1843345) (lf 1843345)) (node (lf 16980549813) (lf 12013928496) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386137229) (lf 1026904287253135384) (lf 8781641067768174051376) (lf 103914386137229)) (node (lf 68723839311931) (lf 1117019164512288870) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117010369560772760) (lf 9372080988917983051816) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304358887647) (lf 7231763262812585050120) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 7231862344203410636812) (lf 2483101701)) (node (lf 101716705222821) (lf 1008913530189774888) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 1008911879311720512) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504023779) (lf 8486529196882861523002) (lf 15504023779) (lf 15504023779))) (node (node (lf 96217938927759) (lf 3539287) (lf 7231817312605183361044) (lf 96217938927759)) (node (lf 35737416622125) (lf 1008913530995081268) (lf 35737416622125) (lf 35737416622125)) (node (lf 181425459019842) (lf 7084324429206577840156) (lf 181425459019842) (lf 181425459019842)) (node (lf 16040911055) (lf 891811141637423112) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330428896601853558792) (lf 107212988088350) (lf 120958090969136) (lf 10330428896601853558792)) (node (lf 2023609) (lf 1144024269602144328) (lf 2023609) (lf 2023609)) (node (lf 14832804051) (lf 7895981175048344272936) (lf 14832804051) (lf 14832804051)) (node (lf 16712114361) (lf 17180917811) (lf 16712114361) (lf 16712114361))) (node (node (lf 122608365592731) (lf 878297595318222876) (lf 8191345269503022563398) (lf 122608365592731)) (node (lf 68723570745373) (lf 1116976280136253464) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675162) (lf 9297996777246626889772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889590849) (lf 96766150443016) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 9445615748240659480588) (lf 10134610055)) (node (lf 3288703013) (lf 878304193461829676) (lf 3288703013) (lf 3288703013)) (node (lf 1613893) (lf 1135024763506229334) (lf 1613893) (lf 1613893)) (node (lf 134155788370116) (lf 8265096218100487585864) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 11879456905) (lf 3309929) (lf 8191093040436098662420) (lf 11879456905)) (node (lf 106114751766697) (lf 954870335869190202) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679557) (lf 7379535384781250838556) (lf 1679557) (lf 1679557)) (node (lf 2056437) (lf 1112496869495832588) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501156891) (lf 116561319952468) (lf 122059079008326) (lf 10404369013426501156891)) (node (lf 4362543145) (lf 1008923977362178134) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248672278) (lf 7379535391378320605224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372081034554964132026) (lf 1112496872717058108) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 29140078370853) (lf 1035913685531148316) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 774706006990356510) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890928845) (lf 8265096202707324796972) (lf 123709890928845) (lf 123709890928845)) (node (lf 17249050817) (lf 8191147077034557440008) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 6493947546356924235790) (lf 92919001325703)) (node (lf 4094009357) (lf 1135014320024813612) (lf 4094009357) (lf 4094009357)) (node (lf 56630687899719) (lf 1144052853481914492) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040457) (lf 9298276015816687157320) (lf 6913040457) (lf 6913040457))) (node (node (lf 99516071190675) (lf 3391859) (lf 107762474844186) (lf 99516071190675)) (node (lf 1482931) (lf 954870336271843392) (lf 1482931) (lf 1482931)) (node (lf 1695887) (lf 9150548916650155622428) (lf 1695887) (lf 1695887)) (node (lf 8389599349) (lf 1153019920428040206) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 878287699444989976) (lf 8117450188125295378468) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 1117015865977405536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711868617) (lf 9298059825442386935848) (lf 16711868617) (lf 16711868617)) (node (lf 139104664395965) (lf 1071978769118249054) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905692598437) (lf 878307491057238046) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 1026913083681701928) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418591) (lf 9298194935630231552044) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 8117206980551277395980) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 9445426597056309575692) (lf 1204359)) (node (lf 15503515783) (lf 810740301231980584) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010417) (lf 1116988374764159022) (lf 35738222010417) (lf 35738222010417)) (node (lf 193522637217884) (lf 8265006135112823734324) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 774704907479523466) (lf 3260747) (lf 7305793436785970806798) (lf 774704907479523466)) (node (lf 105015240155279) (lf 1135002772938129454) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512069) (lf 7379454319987958022172) (lf 13490512069) (lf 13490512069)) (node (lf 24428642348) (lf 806221308240166920) (lf 24428642348) (lf 24428642348))) (node (node (lf 14429659287) (lf 3441023) (lf 9445723842328297963546) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 1008916274136809539) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 8412490003615593103390) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 13153894451) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 846763051944411276) (lf 1116976279800709144) (lf 9445615774628938547260) (lf 846763051944411276)) (node (lf 33539064438813) (lf 1144040762276560998) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376104027) (lf 8486285994806401679404) (lf 6376104027) (lf 6376104027)) (node (lf 9445881521099734106302) (lf 6051198663690790535176) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 7305703363693911605260) (lf 4630618117)) (node (lf 6789194545579406164104) (lf 1035935127954047016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151800) (lf 1144019868133081152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 8265042170506912530496) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842263877932630150) (lf 3293533) (lf 96766955749396) (lf 7600842263877932630150)) (node (lf 1369129474381430828) (lf 1035935128759353396) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1925325) (lf 8412490002516081475612) (lf 1925325) (lf 1925325)) (node (lf 9372022478413690945710) (lf 806222408020246540) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893333) (lf 107213927612460) (lf 107764756545596) (lf 10268893333)) (node (lf 1564839) (lf 1008922877850550356) (lf 1564839) (lf 1564839)) (node (lf 121510330785941) (lf 9150359772062875484200) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523849851) (lf 806241101328810020) (lf 8523849851) (lf 8523849851))) (node (node (lf 999886538786652302) (lf 878304192388087836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187741) (lf 756690508969213980) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555767837) (lf 8412580083304722071596) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304359002361) (lf 120955406614536) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 9445624755439914237964) (lf 13356032135)) (node (lf 4094009381) (lf 900827139401121836) (lf 4094009381) (lf 4094009381)) (node (lf 11953868501719538221060) (lf 1117015862554853472) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099004218327990436) (lf 9371900862525073948744) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812127763) (lf 3260781) (lf 7305793440084505690132) (lf 1812127763)) (node (lf 12953460909) (lf 1026922978950807610) (lf 12953460909) (lf 12953460909)) (node (lf 13758931085) (lf 9298023790048298139676) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 1112510063635562508) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 123158389719136) (lf 130856648556636) (lf 102815008792731)) (node (lf 8120639529) (lf 1035945575126450262) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 7379562412976084877352) (lf 14430134471) (lf 14430134471)) (node (lf 8389615709) (lf 891820490371940420) (lf 8389615709) (lf 8389615709))) (node (node (lf 55528894341157) (lf 1134992877333479452) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 1008893187614048286) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053717661) (lf 8265105209906579554348) (lf 139103053717661) (lf 139103053717661)) (node (lf 17248821441) (lf 8117450172732132589576) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 103363622961166) (lf 110512261243017)) (node (lf 103915460010125) (lf 878300895061114926) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768159698950) (lf 9297933715856727310360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912811049) (lf 8486511196778003169364) (lf 6912811049) (lf 6912811049))) (node (node (lf 99516339658901) (lf 3408249) (lf 130852219371546) (lf 99516339658901)) (node (lf 1482805) (lf 1008913531800387648) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 9150593952646429409308) (lf 16040845519) (lf 16040845519)) (node (lf 8389566565) (lf 16577101844) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237020685) (lf 774702708119928856) (lf 8781541981979301953572) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 1144037459110920259) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950549) (lf 8412679160297501147176) (lf 16711950549) (lf 16711950549)) (node (lf 1153060609606779068) (lf 6051162634893771505672) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1026915284316102818) (lf 954870333990141982) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4228243487) (lf 1144006673993547816) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862871) (lf 7084360467899201519662) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335435) (lf 3326235) (lf 107761535320076) (lf 1335435)) (node (lf 26940786647049) (lf 878307491728326696) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806492703664705601592) (lf 1135006071808557108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 9298167918430513791028) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 3391829) (lf 8117459183229922230286) (lf 918828892453707914)) (node (lf 855780697969049742) (lf 878304193998700596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13490512009) (lf 8412471988117571960860) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 12013600776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3211649) (lf 108862657576996) (lf 14429708439)) (node (lf 466967) (lf 1035937874786959432) (lf 466967) (lf 466967)) (node (lf 1744981) (lf 9298059819944828796958) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 13289021510) (lf 974935) (lf 974935))) (node (node (lf 990895282651824268) (lf 1143997877564981272) (lf 8191246189211708604484) (lf 990895282651824268)) (node (lf 35738221977629) (lf 1144050657881211000) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853203) (lf 6862999537914772619308) (lf 14832853203) (lf 14832853203)) (node (lf 2105473) (lf 8117233999950018412552) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3326251) (lf 7231970430594467725324) (lf 1105927)) (node (lf 828759099802173576) (lf 1135014319756378152) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 565315) (lf 1035937875122503752) (lf 565315) (lf 565315)) (node (lf 6778806309) (lf 8412724209487914467392) (lf 6778806309) (lf 6778806309))) (node (node (lf 97316511015053) (lf 3277151) (lf 120956211920916) (lf 97316511015053)) (node (lf 97318524526737) (lf 1135014320561684532) (lf 97318524526737) (lf 97318524526737)) (node (lf 1925327) (lf 9371720694350722990108) (lf 1925327) (lf 1925327)) (node (lf 2105521) (lf 9396215820) (lf 2105521) (lf 2105521))) (node (node (lf 12416393365) (lf 107214464483380) (lf 130854501072956) (lf 12416393365)) (node (lf 2023591) (lf 1035944475614822484) (lf 2023591) (lf 2023591)) (node (lf 16443416773) (lf 6862972514117985091624) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 1112510065246175268) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 900827138327379996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 900805697045331996) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839366271999406669852) (lf 7896107278036934131756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249067257) (lf 6493992579054663139336) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 8781650055176219508748) (lf 40134926082057)) (node (lf 499757) (lf 1008913530458210348) (lf 499757) (lf 499757)) (node (lf 125908377215173) (lf 1117018061578109028) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 9371954905720602493000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3211631) (lf 8117459186528457113620) (lf 14161240211)) (node (lf 11879653521) (lf 1116999922454822970) (lf 11879653521) (lf 11879653521)) (node (lf 7449731143) (lf 8486403079600620503068) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 16577052686) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 126456924602470) (lf 140753461313646) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 1135024766928781398) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 9150449844055423057960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389369917) (lf 1071964475467087940) (lf 8389369917) (lf 8389369917))) (node (node (lf 88255274414894044227608580) (lf 756691608145297438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401697948) (lf 1144001176435408926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976811278492) (lf 9150593961442522431532) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3318163) (lf 8117459179931387346952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502150) (lf 3260741) (lf 122055320911886) (lf 900812294652502150)) (node (lf 103365905588364) (lf 900815592314437678) (lf 103365905588364) (lf 103365905588364)) (node (lf 127008023044231) (lf 9298167903037351002136) (lf 127008023044231) (lf 127008023044231)) (node (lf 8120770601) (lf 9298185957018279116896) (lf 8120770601) (lf 8120770601))) (node (node (lf 810733705035423890) (lf 3506553) (lf 7231916395095520575514) (lf 810733705035423890)) (node (lf 93091568025198314593337364) (lf 1035935129564659776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843407) (lf 9150611967044938924060) (lf 1843407) (lf 1843407)) (node (lf 7852564533) (lf 1112496870032703508) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478164998020038606860) (lf 878307490654584856) (lf 9445804912619148918820) (lf 10478164998020038606860)) (node (lf 1126004373065261234) (lf 1117018061242564708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711852185) (lf 8486529186987256873000) (lf 16711852185) (lf 16711852185)) (node (lf 70927023726687) (lf 7305541231908302716936) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1368103) (lf 1008913529518686238) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 900814493138354220) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612319) (lf 9298023799943902789678) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326221) (lf 7305577262904345001996) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286727) (lf 3326223) (lf 6493947545257412608012) (lf 286727)) (node (lf 11745435815) (lf 1116999920575774750) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 1035922481959714860) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 9150611976940543574062) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155085) (lf 3227975) (lf 7305649321597894688782) (lf 1155085)) (node (lf 7449485359) (lf 1008901983371526190) (lf 7449485359) (lf 7449485359)) (node (lf 8486466157489704943750) (lf 8264852999531353325596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843262521384) (lf 9150621013826612281444) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1237015) (lf 3391869) (lf 8191201130125690634266) (lf 1237015)) (node (lf 101716973625493) (lf 1144019867797536832) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843401) (lf 9298275991627431346204) (lf 1843401) (lf 1843401)) (node (lf 16712114357) (lf 1112511164086730778) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 963853892469833752) (lf 8117459201921619902512) (lf 103914386186381)) (node (lf 35738222026805) (lf 1144039658134208579) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253227720) (lf 9298194933431208296488) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304358985967) (lf 78074452492296) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 873787397950750854) (lf 3178789) (lf 140746884644876) (lf 873787397950750854)) (node (lf 97318121824421) (lf 963862688562855976) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744829) (lf 1116994971833925690) (lf 141300197744829) (lf 141300197744829)) (node (lf 17248821469) (lf 9150485882748046737466) (lf 17248821469) (lf 17248821469))) (node (node (lf 1216014783430647814) (lf 3408215) (lf 84672327663636) (lf 1216014783430647814)) (node (lf 1071961176664227982) (lf 954862086377865268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1646729) (lf 6420241642551826022428) (lf 1646729) (lf 1646729)) (node (lf 17114718443) (lf 846775145363636232) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 85771571781660) (lf 103365904662576) (lf 31337759285257)) (node (lf 1564857) (lf 1135017070347386952) (lf 1564857) (lf 1564857)) (node (lf 12544200348022960848916) (lf 6862963506918730334248) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 16577708126) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076311) (lf 878294296783290396) (lf 9445723865418042146884) (lf 122606218076311)) (node (lf 33538661785629) (lf 774702708455473176) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967070875) (lf 7822257251347178405932) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808577) (lf 7231817306008113594376) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 8117450174931155845132) (lf 10134560903)) (node (lf 163831125229612) (lf 810742500255236140) (lf 163831125229612) (lf 163831125229612)) (node (lf 1630403) (lf 1135023663994601556) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9298276011418640646208) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 3514795) (lf 7231862348601457147924) (lf 97316510998665)) (node (lf 106114751783057) (lf 900822189384204346) (lf 106114751783057) (lf 106114751783057)) (node (lf 1794187) (lf 6862999529118679597084) (lf 1794187) (lf 1794187)) (node (lf 1007699) (lf 846775145632071692) (lf 1007699) (lf 1007699))) (node (node (lf 50029859676187) (lf 109960827592776) (lf 130855037943876) (lf 50029859676187)) (node (lf 3825639465) (lf 1144030862913814612) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206549) (lf 9297942731852075089960) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816699) (lf 891811144321777712) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 1008913529384468508) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 1116978479159509020) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766869) (lf 9298059827641410191404) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050873) (lf 7231916385199915925512) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740205152083657170948) (lf 3178813) (lf 8117234003248553295886) (lf 9740205152083657170948)) (node (lf 3288702989) (lf 1116987274916986924) (lf 3288702989) (lf 3288702989)) (node (lf 1026937276696404162) (lf 1144040758854008934) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720617126) (lf 9150620998433449492552) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46732801155093) (lf 3342703) (lf 90170288537626) (lf 46732801155093)) (node (lf 483379) (lf 900825487919087680) (lf 483379) (lf 483379)) (node (lf 1695943) (lf 9150539909450900865052) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 882803942785318926) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 139647641542782) (lf 7231970443788607258660) (lf 15944730714125)) (node (lf 12416524441) (lf 1035951068926492768) (lf 12416524441) (lf 12416524441)) (node (lf 15101255881) (lf 8412616109902717845544) (lf 15101255881) (lf 15101255881)) (node (lf 141304224719069) (lf 1153030368271532102) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125905692565667) (lf 878300893987373086) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592315) (lf 900812294115098664) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 9298185928430976794668) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 8781641045777941495816) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3424537) (lf 8117261023746805940236) (lf 548899)) (node (lf 15503515811) (lf 774711504212951080) (lf 15503515811) (lf 15503515811)) (node (lf 9371810785588751483038) (lf 900815592649981998) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010329693) (lf 7084387492795500675124) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1206988891270258692) (lf 3162443) (lf 8191147080333092323342) (lf 1206988891270258692)) (node (lf 61026184060943) (lf 1035923581135798318) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528713) (lf 6346436651858344083484) (lf 4899528713) (lf 4899528713)) (node (lf 8389435437) (lf 9372063007504822370404) (lf 8389435437) (lf 8389435437))) (node (node (lf 10268893331) (lf 3359103) (lf 8117459189826991996954) (lf 10268893331)) (node (lf 134702322458773) (lf 963880280748900424) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008919579920498832) (lf 7822194193255813709854) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16443547861) (lf 16577331248) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572181645) (lf 1026927927625547800) (lf 7305793462074738245692) (lf 121506572181645)) (node (lf 33539064504365) (lf 1135033559263707238) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867253129368) (lf 7084333445201925619756) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140204578824415) (lf 7305550239107557474312) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 8117306059743079727116) (lf 4630585349)) (node (lf 97318121808009) (lf 1026913083346157608) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 1026926277821235264) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 9150611983537613340730) (lf 15772459235) (lf 15772459235))) (node (node (lf 96217938911367) (lf 3178845) (lf 8117261028144852451348) (lf 96217938911367)) (node (lf 35737416622121) (lf 1026919680415924276) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695949) (lf 7379472334386467536924) (lf 1695949) (lf 1695949)) (node (lf 16040911023) (lf 990890333439754248) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261038683667218440) (lf 92368641548328) (lf 122057602613296) (lf 1261038683667218440)) (node (lf 1564851) (lf 963886877818667092) (lf 1564851) (lf 1564851)) (node (lf 14295916741) (lf 8264916056523206393896) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 17181335680) (lf 17249018041) (lf 17249018041))) (node (node (lf 122606218043535) (lf 810733704162213916) (lf 8781650087062056714310) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 1134990678645768216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1810525) (lf 9371783753541599313964) (lf 1810525) (lf 1810525)) (node (lf 70926889394241) (lf 103363220307976) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 8117459182130410602508) (lf 11208351879)) (node (lf 4094042157) (lf 864785695783780396) (lf 4094042157) (lf 4094042157)) (node (lf 55531042054213) (lf 1144031962760986710) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370084) (lf 8412670170690432434248) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 792713258540826760) (lf 3178861) (lf 8191147083631627206676) (lf 792713258540826760)) (node (lf 97318390276241) (lf 963872584167505978) (lf 97318390276241) (lf 97318390276241)) (node (lf 1810637) (lf 8412553052910864777244) (lf 1810637) (lf 1810637)) (node (lf 2007267) (lf 891811141905858572) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426366930962) (lf 117657408987222) (lf 130855172161606) (lf 10404369013426366930962)) (node (lf 4362543129) (lf 1026938372113596502) (lf 4362543129) (lf 4362543129)) (node (lf 12618104419007622332438) (lf 8412553059507934543912) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 891816092325429308) (lf 2072701) (lf 2072701))) (node (node (lf 55528357437477) (lf 1035935127148740636) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472861) (lf 783713206245113886) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 9150539918246993887276) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224555201) (lf 7231970428395444469768) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 8781343811501069385742) (lf 110511187370119)) (node (lf 103915728511141) (lf 1144008872681259052) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768226848834) (lf 8264843990133075312664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6913040425) (lf 9372062992111659581512) (lf 6913040425) (lf 6913040425))) (node (node (lf 99516339626131) (lf 3539315) (lf 108861986488346) (lf 99516339626131)) (node (lf 1532083) (lf 963875882702389312) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 9371909845535072895004) (lf 14966972615) (lf 14966972615)) (node (lf 8121131109) (lf 9932529684) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069837) (lf 711652313336627224) (lf 8191237164420267802660) (lf 51129237069837)) (node (lf 1531963) (lf 1135030260728823904) (lf 1531963) (lf 1531963)) (node (lf 14430052505) (lf 9371846801737359360040) (lf 14430052505) (lf 14430052505)) (node (lf 1153060609606975708) (lf 1153057309192093790) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125906229469349) (lf 900806796221415454) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 1035920282936459304) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664186958) (lf 9298276000423524368428) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227913) (lf 9445372553860781031436) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 90169349013516) (lf 1335431)) (node (lf 8486285992611741450374) (lf 878300894658461736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567473) (lf 837768496401563700) (lf 70922862567473) (lf 70922862567473)) (node (lf 15101321437) (lf 8412580087702768582708) (lf 15101321437) (lf 15101321437))) (node (node (lf 918820095555379338) (lf 3293515) (lf 8117450176030667472910) (lf 918820095555379338)) (node (lf 131403519221903) (lf 1135014320159031342) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490512069) (lf 7822176177757792567324) (lf 13490512069) (lf 13490512069)) (node (lf 200119438573612) (lf 806222407751811080) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 10671546515) (lf 3506559) (lf 96768029491236) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 1008916280780783688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 9150359766565317345310) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 13154803780) (lf 991351) (lf 991351))) (node (node (lf 990878240020267148) (lf 1116999920173121560) (lf 8117459208518689669180) (lf 990878240020267148)) (node (lf 68723570860077) (lf 1135043454868357240) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 9150368781461153497132) (lf 6241869851) (lf 6241869851)) (node (lf 9445881521099733975230) (lf 6493920521460625080328) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 8117360102938608271372) (lf 2483200005)) (node (lf 828759099802173604) (lf 1116985075893731368) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1153027620231151792) (lf 954873081829687368) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8634112179769926238370) (lf 9150485886046581620800) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7600842271574581174410) (lf 3342685) (lf 103364025614356) (lf 7600842271574581174410)) (node (lf 1369129474381430824) (lf 1116991672963498036) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1679499) (lf 8486276978811053899804) (lf 1679499) (lf 1679499)) (node (lf 2105583) (lf 1112473779751305228) (lf 2105583) (lf 2105583))) (node (node (lf 10268893321) (lf 95667176431662) (lf 108864268189756) (lf 10268893321)) (node (lf 1564823) (lf 1026937272601968724) (lf 1564823) (lf 1564823)) (node (lf 14832804037) (lf 9297933724652820332584) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 882803944261713956) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 864776899690758172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472891) (lf 774704907478728732) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057693) (lf 9150449846254446313516) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249067261) (lf 122054918258696) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 8191345237617185357836) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 954857688331354156) (lf 3020201997) (lf 3020201997)) (node (lf 11953940559313576148996) (lf 1135030261064368224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134155788124324) (lf 9371909869724328706120) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10134659219) (lf 3309933) (lf 8117450179329202356244) (lf 10134659219)) (node (lf 11879686289) (lf 1026927929907249210) (lf 11879686289) (lf 11879686289)) (node (lf 14832738445) (lf 7822320292945868685340) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 1071955127001006092) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 125353990381668) (lf 140752253354076) (lf 120407194837147)) (node (lf 8120639513) (lf 1117010364661170262) (lf 8120639513) (lf 8120639513)) (node (lf 14967038151) (lf 7822284270745919422504) (lf 14967038151) (lf 14967038151)) (node (lf 8658067549) (lf 1112497972765573188) (lf 8658067549) (lf 8658067549))) (node (node (lf 88255274414894044227608610) (lf 1135014318951071772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905906333) (lf 1026907586123563038) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811344076) (lf 9150548925446248644652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9482770506747171569856) (lf 8191237149027105013768) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 756688309946753158) (lf 3178821) (lf 107761669537806) (lf 756688309946753158)) (node (lf 846773498580074636) (lf 837765197531136046) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 127008023060679) (lf 8265006119719660945432) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121000009) (lf 9298185950421209350228) (lf 8121000009) (lf 8121000009))) (node (node (lf 117108525703317) (lf 3424633) (lf 140747824168986) (lf 117108525703317)) (node (lf 33538930286613) (lf 1026926277485690944) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966972559) (lf 9298167905236374257692) (lf 14966972559) (lf 14966972559)) (node (lf 8389566549) (lf 738671710735466516) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569877) (lf 810731505138958360) (lf 9445624768634053771300) (lf 51131384569877)) (node (lf 105016045559963) (lf 1144037463741677664) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101239449) (lf 8412724196293774934056) (lf 15101239449) (lf 15101239449)) (node (lf 1139548161054572732) (lf 6493884492663606050824) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026919682362613922) (lf 963857191004717086) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8523341871) (lf 783720902826508332) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162911) (lf 9297969756748374245422) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 108861046964236) (lf 1597579)) (node (lf 3288670245) (lf 900812293779554344) (lf 3288670245) (lf 3288670245)) (node (lf 11806492703664705601584) (lf 1144013271063314484) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 17248821471) (lf 9298185932829023305780) (lf 17248821471) (lf 17248821471))) (node (node (lf 1171471) (lf 3424597) (lf 8191246159524894654478) (lf 1171471)) (node (lf 1071961176731410598) (lf 864790093830291508) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13490512009) (lf 8486258964412544385052) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740300070990) (lf 9127780360) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 14429642887) (lf 94567328669740) (lf 120957285662756) (lf 14429642887)) (node (lf 417815) (lf 1035937878545055816) (lf 417815) (lf 417815)) (node (lf 51132995625029) (lf 9371846796239801221150) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 16577511494) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 8781541999571487998020) (lf 1302559)) (node (lf 68723839311925) (lf 1144052853146370172) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846135515) (lf 7084360466799689891884) (lf 16846135515) (lf 16846135515)) (node (lf 70927023841401) (lf 8191020976244990836744) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 7305757406889440149516) (lf 1006706695)) (node (lf 828759099802157192) (lf 1144006673658003496) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 581699) (lf 1117002668415320136) (lf 581699) (lf 581699)) (node (lf 958565) (lf 9150593972437638709312) (lf 958565) (lf 958565))) (node (node (lf 9731956877) (lf 3318163) (lf 122055723565076) (lf 9731956877)) (node (lf 11879702701) (lf 1144013270727770164) (lf 11879702701) (lf 11879702701)) (node (lf 1695883) (lf 7084333436405832597532) (lf 1695883) (lf 1695883)) (node (lf 17181819056) (lf 16577036300) (lf 17181819056) (lf 17181819056))) (node (node (lf 12416393353) (lf 102264246198330) (lf 140750105870396) (lf 12416393353)) (node (lf 2023575) (lf 1117009265149542484) (lf 2023575) (lf 2023575)) (node (lf 14295802005) (lf 7379481348182792060968) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 1071955128611618852) (lf 16980599003) (lf 16980599003))) (node (node (lf 1335331) (lf 954848892238331932) (lf 1335331) (lf 1335331)) (node (lf 103916399599773) (lf 954848892573876252) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492374438441861148) (lf 8265042159511796252716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358969537) (lf 7231862342004387381256) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740061028098481635332) (lf 3391803) (lf 9445804899425009385484) (lf 9740061028098481635332)) (node (lf 368653) (lf 1026915282369413164) (lf 368653) (lf 368653)) (node (lf 125908377247941) (lf 1135032460087623780) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 8486529204579442917448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 8781541973183208931348) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 1135009370007896122) (lf 12953460881) (lf 12953460881)) (node (lf 5302181903) (lf 9150485866255372320796) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 806234502782550030) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539944263818) (lf 136349106659448) (lf 6936768495413189017636) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 1144031962425442390) (lf 16711622837) (lf 16711622837)) (node (lf 15101255893) (lf 9298023796645367906344) (lf 15101255893) (lf 15101255893)) (node (lf 114852675792889672658288700) (lf 1112519962998456388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 95119098552483) (lf 774706006654812190) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401632412) (lf 774711504548495400) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298154428528259072156) (lf 9298167914032467279916) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326211) (lf 8191246156226359771144) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652559497) (lf 3293509) (lf 130851414065166) (lf 900812294652559497)) (node (lf 103365704188044) (lf 900827139535339566) (lf 103365704188044) (lf 103365704188044)) (node (lf 8486466157489772093634) (lf 9371954879332323426328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361843396968520) (lf 9371972933313251541088) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 954848893111279762) (lf 3539321) (lf 7305703371390492999706) (lf 954848893111279762)) (node (lf 93091568007182266614972436) (lf 1116998270033264704) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1695889) (lf 9298185919634883772444) (lf 1695889) (lf 1695889)) (node (lf 7852433461) (lf 1112497969544347668) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478164998020038557708) (lf 900803497686532120) (lf 7305793455477668479024) (lf 10478164998020038557708)) (node (lf 9224227824150620029082) (lf 1117018065000661092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711950537) (lf 9150611973642008690728) (lf 16711950537) (lf 16711950537)) (node (lf 115457138711704186634747998) (lf 8117197971152999383048) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3154452519) (lf 1026907585788018718) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 954857688666898476) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 9150485876150976970798) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 8117234002149041668108) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc39d880f07061e543f18acb0d6621c41f3838715023bde15784189d330d7c1b5836506860c9c192871f010a25dc54f8aa90ada15a45518aab00ba1ebc3d48abb157e04bc39d880b07061e543f48a9b0d661aac42982e707ce29cc55981ff10231c6c191465780360d7c1b5810106ca154400e80130dfe195c38d929b01ce20442b6807d1d3201741108223128e3bdc77c82d703e52046172834315de204456751f385fa28ce42587e1101a04aa32bc36506520c9c2a8808323e628cc5778acf0cae07fc94e8a84946715448f9872d06ca12dc00f856d08c628cc573867b15ee28de316864c9467004c1b5856d00fa15a42a891f314664a6c07386ff00360d7c080834306560ca4193871f097e0214041801f146e1b743328663248606f494a86ab252d4a56589929513f54a5e3d787a915c61d045cf51f39466006c1af836b02020cac1938085010647cc0de9296946f0c9c1928085070615a42a88a332536039c37f83430652020c51b8ae315a2195c0ff8a87253b1abc1534ae385ca1ea4571881182560e1c40882fd0fca213a51bc3270e3e28da94dc36b06ca0c9c38f897b1322261c2b49299931249ac3d4899d0e7628de3558794946708045198657146e2b3e1938325010a2b3c1c187470e822d7c3d18b5aa52f004c4c88b531406039c2b6807d163a4a5602e8f9ea3e7006c1af836b020212dc00f801323e626445a980e70ada155c03e8463163a49b602e8f991f37122c7cd51f3840228cc32b8a3706560c9c19284c7097e02140418acf07061d1c0d9860a946f0c9c19280850ada15a433a8b13158e1ea41c18747165128ce1b28aef0ada19d457346578dfe0b941b5872d068612dc00f83e7070e0c8c42987e910920bf417d80e70396074c4c3898d0ada118c32b4551810a28dc38f9295145647cc50d926d0f521c0451f87310e760c94193834306d60d7c3cb8795070625c450a85e30d661aac50c82e5142628cc1f3871b0406154451385630bfe288c4ee80e7021204ac8f5c32323d6202a2a8c71b02160c8c42c87e5115647342a88a2308da15e450f51f3a52a28ac38f8085003a004c1b287310d9a1b4c37587030e021c143838a2f1476288c50a87a105ca28fc20087970f2a0e0c2f186b30d56286451982170e6e1c6c3158341020e1564513851123e6473294ac50d125d4a4e10986af0ccd4a4640788f910e14a3e3808730a51b100439d928ba45a1e5a54cca9914de09045715289879e066a943c6e1068148b626384bf010a020c00f801d0026180c91681b2a50b1c4418b4f9f810a020c7c28f9f03423e42151c4b7003e11944c48b3316c62aac589844f03a60a8a862c0e321894a0e0d98602824304841a05281842e0d0293fcff324fb05bc85e527b88da437a93cc7e5102149de2ff81bca4eb2dac26384bf15fe48c43d7872124e9472617791c8a4eb2e5c39d87930f2a1034301527385de1c843a386e8a4e349c40e781cd155d49c652f81d3148d49be1768312862f0bb418b526d9476286c3d78a2aa4d726244cc87af12f549a602e8922a4cf1d5c8c05265827601f2931c25924c547263a391c8a4c70204930c25f2051497e12f8694a4bb2444452525b8e761e527bac08104be3dd2151c05d1f7d0a861508335054520264718808a4b316840ae431185da0c423bcc7790d9a1dd292bc2ef0e820e026a4c3510696352292ac6dd0c9d494e177837aa4a31c2c3bb524f87d21084191924da3d621b2328c723041e18d4331443b8ca21b3c32b443788760c9c21b4d5d9ac2356c3d28d5ca4971c3c32647c58f8a10043cb524986ce08f2923c0f7248b020404b442f885e10a41a052438aae1202920d2150c82233643f86830fbb1f74466523fa422485491ec8d3247723c443d52398e3a154291bc4d7031e025a91ac8f910ad120e2238482a467020426a8098a4632e6c5b587a915fd48be1388098847f082c333423984720ca411f522d8222043c30184c7004d48ae04180b4a45319c433e8a32a44f084c3168662a44b287c3398b1ca447298c3398a0ea44300cc130921f81164876159921b8fea240c42051fb891e47ea90cc4d10102139c2238051017e1204013850f012e4754059811702a610242fbc5f7036d476604091d8a42f240441a5215887a19040178456a427022c3fb87d910f6115a908c6410d25483e3fc920d91c622ca905c43d0c8e115a904c43d0c8e00ec22b52078e121ba241dc7dd1075481601d843d08ae076c901c87f105b22fc4164837920620da900c28f014d209e8f08826a3ff029c8eed1dd106d47f62d384caa3af00cc8eb808aa3f7010403151f9850e09128fbc367046d47d61b18438a3e71b2445391f1921223b2441c901110520a641491ef92061fb28f6c323109247ae4888852a3d308bc03d51e7906a24043f951e58086029a8e5c40d0e76472a8f1c7f323c324043ff4815920220528efc81723bb240c40051db91ae22fc3fd51d989a202628ebc1d90fee20ae478882aa3ab13b405a51d3896a12f428751d1863a0c8420e51cf8b661bdc3af48c5918e23128e6c5110a99472e39085f90f721e5a8e4c4070705471e203874706fd471627c80b883c7078c01351c389aa11928e0c3eb084146fe1098668a37b0d2c1a88e16a377082c33151b98aba04542c851b7859e024414051b580a6121a8d9c1df004d) (ReplayFast.packedGroup 6 0x7c00d84c70a360cac19383250e3a2aa408589f316661bfc0738f910dba2b8c568874124e62dbc3d18b7295c71bfc38e8ae29f2302141c18ad115c70f9c54248eb8fd223ac36449f382160cac1948327064a0d1c38e854b010a1ea44f98f9f07062b8c7c88b4695c7042c38e86ff01ce04ac571880b0f2e1fa42f19269914a47327cfc10b0e3a1b747cf86650a22039c235812b0a9e3e5692e880a93e71ea400f801b098e146c1a389f30dba3e7c37f80e71f2a49cc94b4f9fa5021cec5a34f958f5e0d1c17286ff01ce04ac571880b0e761fa45c78adf10a6080493449f3897e1ea42638347010a0e0c4f986030f2e3e7a554c4c7097e0214041928292df0a8c2a5801f098e0c7c2bc857f06d60d9419583270aa20d1c38f84bf010a020c009896f090e3e545549283a4d626243d4899d1f3b1cec941879695530c9c192834705ca1c74042810b1f3a2ccc55492810f5204bc5a3880b0e761fa41c18853159649a61f383229f3b042c172871d010a144437f80e7025a202c40687e90fc22294425889d239a0bf42948385070e183c9298ad09f2b1c745758af312f6144437f80e7021604b4405880d0fd21f84452889d239a183c294496f863e15e42bf836b0e5a0d941958329064e0c942a8834705ea0b94151871f010a00747ca81f712de127c33286dd07063e74575897b15ee1bfc073810b03a604b417f924d9f0a20327cec01b05ea04041a3854b098e12fc04280832532042c58e8601037a3e743d48f9f968e1bfc0738ae29f3b131c2a584bf0c022ccc5b18b7313f6039c0e985ed21993e567cd862d158f125c326496f8a96006c17a810106560c9c00e81f712de4a645638f918d562cbe19483270f2a1b743314ac7898e12fc04280830c0206f459787a916662b1c4fd4b2f968e282c563c0e71f3d25be00d82f502022bac4bd8af701ce074c7ca431f86d60d941948327064a0a8c38e854b0e3e154425f801f0026120418f857512de042c5638675165e2bec7cd867b15ed2cbe02e84bf0026007c2408329165e3e447cd8b670f522e4a7cdc62d0cc93e4633d8b850f522d8a597c329064e0c941a382e5010a2c745b387af025e2e3c405873b0fd20e0c3ca885315b21acc1f38a8f03fe0c8a58ec6ab0ccd2b1e1a382e5010a2b9c58987af0f522c94594873b07061e5456386ab0d660f9c1c38b1d14fa08041578323249a10624b7c97b24d626244bf87a9133a1cec3ca86ab0cea264218fc2a30a96004c1b5807d06ca154417a871f003604042c4831f130625fc577896f165e14349344f859212212a597cb2f1f3e03a44b5808501022d7e3118196965f02140408617032e25ac0748f9295df0cac19389f3810a020c0d9431f896e007c231854b097e004c2408327068e0b9438e810b063e2c2c575805d155204bc40587e910a60c8c1f683e707d62d1c56589f30bf22b3e3a38796955308040ff8b3b25262a0218fc10b0a9612fc009801f09020cac19383470e3a021404186ff01ce49b4573831f0c3a06f44f783eb150b0d1c1728221043647b417f49878fd2214c191431f82160cac193871d010a020c0968f851f22202c3f488a5239a178c0d081bd13dd0a8e38f8551097e12dc00f801b00260a8c398836b06be0c7c2ba85690afe04042318b2f1552261c2408b0f00fa195e073926c863f1c7c15187310cae0c8418f835f06d60d941a183270aa23e6c2bc856d165e2aa4577898716961bfc0738acf0f5e1ea41c38b5b16be0bf439d884b0f2a1f84359886f15093e6e38f82a30e62195c1b58365064e1544009807d1f36158c5778b4b161e1ebc3d48b5b16be1cec3ca86ab0cea2d4a7cdc71f0e620d7c1b5832b064e12dc0428083003e006c080858908c63e745558b3313122c4c073810900ba3e647cd89fa9f3b1c7c398836b0b120d7c1b2832b064e02140418f9d25362a7c4bb87a902122afc93b89e4a53712dc00f846300361c7c398835f06d604041b2832b064e0214041929b15d625ec57380e70212017494f89ea9f373e6c0de529b896e007c231801b0e3e1cc41af836b02020cac193808501061ea494d8109253a27cc93b8b46a5370dac94d867512fd4a7604280830212039c94e8b291416017494fc1bd1f323e6e2ab8f9aa53b1cec3ca87970bfe27bc33a86ab14053e7600d8101098e12dc042808324d6175c0848e992502039c7ce8b0314121ea40de85ff173d3e763d785b31f3a2b9a940cb430f5e2baa74ccabb0f5e2a7a151c5510e061c1c1518aa9155e15b433d8aa285470074383870303ee1c143808551098e12dc00d80131d3215b42b4857100fa175c08082a325024a5659b867b16154a0694081d3131a2e0458c80e70b663e7602e8f9ca5034a044c6867b12fd4a0607390cb1f2a16cc02e8b249df326743d089989def007400987950f2e1acc355855925013a6638187010d9a1c7c2a88b4f16b63a645a587af0f422bbc5af84010cde1e543558b529d331c0c5a781d30e0a2cbc00e870703ee006c00985830afe04044c3807d161e039c02e8f948caf1c7c2a8832706860d941b58e990cae15e42b18575161e2bbc4c38acf169601741f383870f5e1ea45ad8b5f025e1cec40787950fc61acc4388a859dee2a1232bc5511d320dac1b28343064e0c9438f80850cae260c5978aeb0ada15a45858b3300ba1ebc3d48b43168e)) (q (ReplayFast.packedGroup 6 0x4a2a94dcab7167e1bfc17280850102006c95181970336038408083850b0215bc17e8b6b16ae213c2d985110fca22842944f5385460c7c2a884b7003e2c842318f5325362e5c33a8b8b254610ec00e929f03e54a8e59f8ab70036274408180e90b724a2a94fc0850102066c13783cb0d7e2bfc35587a317354a6e2a882a3164212dc00f846315533d4c3848aa8a52f1c2432690ab8dba1dba7cecb6b15fe48c43d78b970e763be6385876e901f103477c47e3a15605bc869431fa5360a8c94b89d11f3a2c8418f8551010a02040ca9281070a0f441dd83c70b02159c5338adb15fe26545ab82b105ce0d341f3871d0216106443688710fd21f8c429880f0646086c097529b85464a5c4e8831f2536064431184c7096e02142eb870d24ae2b6c94f923125431cec3b8529f96d6131c25f808506b210d420083ff1736181c50285e922764a761b890f2a5370a8c94b89d11f3a2c84042808103360f541e38b9715fe1ebc2838b6aa5331f9c439529785463e74590831f167e154426384b7010a020400d8165252e03fc09d858116d617642da90f1204205b47da913904420c2488f529782ca0a8c7ce8b21063e2cfc26384b701024a5c2ec85df0b02265407292991fe605b485b83d304be299a94cc085214d4a5e1518f9d16420c7c59f929525054a2e042808125154a5604280810b6a2dac2c0899501ca49fe93f90a6a51749fc8575283810a020481090bd02ce43c2940c4c7096e02140408197032a0f542eb4f9d8546154418f8f9ca4ef131c25b92718c461762935c6230bad49a633d8f9f95522df27cec489096e007c231867b16fa1c44554c675146e2e2a418d291025d204647c880e863f0bb41518551097e021400f8013063e15cc2af8b21090219d45c58811155220c456d8f9187f60dea554c3b115b620c6391867b16fa4a4c7cd8a91066a2aa2408c2a30aa20c7c2af8b570ae62c8425f8013003e12042bb899500ba19d45c587230e3a042c3898aff10222e6c3d183ed172e4a4c2e78a9103fe0abc418876e9ea719ec5be48318e460d4c36e87410cca2b6c19482e70646214c3f4880b106204b411280e103960c5a408c2a30aa2157c2b98b21097e004c00f84810cea2e2c39188110d561e5436e866090231c8c19a8b1c863f1c4c17682a30aa22dac18f8b570e4a15842898b2110222bfc91887af172e1cec37486750cf62e2c3168b7c90231544151831f16ae15944ca83530ac22c8402e872516d60bb41ac8ae3172e1e845cd84011dee1d1c56d8ef9140a0424097880b0fd2214c40887990d662aa454848118e8e2b6c77c8a0507e20b9c36e87250aae15643c7866106822e2c0fe88109df30214041811d24ed2b8e1ac871305da3be218fc2a316d60bb426384bf010a152c18f83390daa1c841c18601173648c456d87a10bca2e5c78383c906e23d4a18fc2a316d61c4c1768551063e0d645718b9b0f422e5c77cc3c9062a14ec3bc4ae38106100457187950e8e2b6c5548a9105920a82554c359155210d274cc0e102552b8e20086b315222b8c1e283b114ce090456d4ae386b21aec2194aa9878a25be1208a66863f152c91892750d562e2c18f89950ea715ec33a8b20863f152c091858f0a16257a151c551097e007c009871f0546152c18f83730ea615e4382857509022a8c3988aab06520d9433a8a9f15661ea433386ab157d1d4e1b9831f0546152c38f8551098e12fc04280830ea62aac4b787030e620c9c1958365153e3a643d48f9d157d25be1b98aab0a96007c00d84c70a361c7c264801d155e25bc3988325064e0d9454f8e990f522afc39d86e90f2a1aac31b496f8e3e1b343808e9915761e8455f84010f2a1aac3378ab28ea70dcc2a584bf003e004c2bf8481154619d455986570cf62aba32bc71f0e063e6c194873086e71c7c383835f0e610c7e151854b0e3e154425f84b7003e007400d801305ea0c7c39887030e0a11a40fb83730b0615fc080807d09024a543a9898d0cae2c623a9c1d30cf625fc0738641218d0dce00e82f50e3e0c7c398870303ee1c1438086eb0d9a154415183730ea625bc5a18b370f422d1c20087950d5619bc59d496f8aa20a8c38f831f0e621bac38187010e0a007417a81f70ea60dcc25b84c70bae1b341a3854b00362aa45c087a1170a10043cb922d020226344b7927105aa10e2554c4b7098e175c2a5871f0cf62aa42c28b250f422ca4200928a9553074c1a382f5003604044b78ef908021e543378a338d5626424b7c2e50e3a042c07382ff2196212430787e924d11d4e25b84c70bae007c234834705ea0b9438e801b16662d8c5b7851103a619ec58985850202262407382ff2196431c42487530c7623aa1b9c34705ca0dcc4b78b3316c62dbc0e9839f05f6212c3f0880d0cf62c4c2c2926b021627ce073812a92df0dcc1a387af25022e040e9896f24d6161433d8b2492df0b9408580e714660bfa1b9c4b7098e175c00f846905ea006c5758af315ee2c0c0e985b322da113c5738585020249ac07390ca863f154417a82a30e3a152c38f84c7097e0214041801b064a0c9c19583650e5a0dac18f857f0af204044b789f315d62bcc4bd86ff01ce042c5548ac315c62c1c7ce8aeb0dfe2bcc26384b7010a175c58185b3215e0dcc5424ae38e3a0fcc5424aa9810a0e0c3a0874716061e8458349f38a96) (q (ReplayFast.packedGroup 6 0x4a9c200877913aa0e54954843306b207cc3ec81cd21f14aa616f8962a1f3021404090f8a54f1de45cf50f9a2d243e40b7902aa5470214040819aa50309045434af3a53610da0e8c2a3098e12dc00d81d10bb2175c579819102021c347ba843706b210d4200928125370b7c4a952818f4a49a616f89669eeb4a7c94d929f25422dca59fc7a505aa29ba579c2a303a212dc26385d70bb202140408af3032a2cce1e783d724d12bce15181d1096e131c2eb85d9010a020400e824b032a4a041e783c303e64a7c57987b1153e2bac50d897b039a039c8594af3849600740f987270b16164438b8a2b166626245b98ad115562bcc59f86f1101e073407383e7094a27ec7ba810915090c66176831883a30a8c296853b0a6e14e40e8529f8f4a1e9c57950c58d660a827c8ca19147e1c843ca86b311f7090450948e9810a0bbc7c84833906623a447d4b2185be24ca539c08104fa29ba48fc2ed06b20c520e8c4c7096e021404081d1032a177448f8b21218a4a7c21b92a312ea29cc952c2d5135125d616a8974a5470b5452350c5810a02040ca8aab131229cc4e24b21810a495c040819501060bb418a832706560d640d9929f138a2b4457989fb07162c8248fc085096e131c04081950bba495c041891f05da0c54193832b06b206cc862929f8f4a4a6e3d892a1160d431604289c515a22bcc4fd83a116430514875491f8496021425b84c7010206542ee9257003a07cc48f8a2b155626244e281cd247e431248fc24b003a07cc0428081032a1e9448f8b210ee129ce0718a7296431cec5908abea47f0e9c1c789b294e702140408ff3214e05b485b491f810a02040ca8971134a28541d380e3216d074628e8081003a26542ea876503a225c451589a50f62286c1e483cd142a283c0f980e32166095c7f941d1870a0d54539927f03a22aac4c489c505ca1bcc07182fd10961f8485c880d0262017491f41d186aa1d3c00e87a50f624a2c1e689a912ea247c52381f301c642cc85c81d103a61a5491e8458a5170e140428083153e293c583897b136e0b9437983c101c62b0c17e90a7109605143f089eb101a10340d98107025549fe1e483d324d3293c3d88a5a94e7132400f801d049629cc17683c9077a49a457987a716e61c84374927f062e0c9c3ca86ab087618da93fc01d03ea18b43398b66a4d30bb4125801d0f4a1ec45838ac30e421ba4934831703ea18b43398afaa4d31c8419387950d662e3e1208a7a94e7092c00e81f3167e1ec45908a9f076e29ca59fc67908762d8a539c7a516422a6c55f872108021e54359824114e52c860e68679087627244c68aff81c642ca4cac31f124328ac3d58a3a8fb32aac3d58aba8ea73e1447a45518aa22dbc3d68af28aa31eac3d88b02863f19cc33c831f0f562d8c51b8b66863f2e0451b8b8e85470214040801d0aa20a8c18f87530fb224843118b6b132a14ec2ea8537032a2e5c3d78aff0796299c0f9868f08762df24cac995156e131c25b80850102007400d8b3f0202175c073819507ae299c0f981cd216524863a987d9098e12dc042808112422c840ca8b578a7649aa590c75312424a2c151831f156e2e5c37c8551068e0b9426384b7070a49fc53381cd05f6212442787e90fca22944508b210bae14e49344b218b5e021404186170aee16042b581b5167e2c845ab8a050e3a1444086854f0916149293fc7d9079649fa945c4c7096e007c29b85d70b02118a93fc2a312422e5c3a98aff0f5e188c5b549218aa20a8c18f8ab70ea61f641a382e50baa2cfc37f8921070a0f3c1e183d715fe2b6c53383e7039a0ac417d884b0fc221bc20c5277881a06ca490c2a3063e2adc042925715b624841c3838f15fe299c554c2d5086d248615180850fb2154418f8ab70ea602040ca80e10baa2cfc37f85af068e0b9417e884f0fca22842958529089a14445ab856f15522c823ecc753063e24843ec52698af649a45904921803621ee29d810283730ffc0d941b5836a0cdc0dc47d985461d4c18f855124ee2adc4e8927f01023fcc49084c7096e147429b8539217200d49348b2108aa15cc43d85dd0fb21d3c469925ea4ff12fc0428081003e004c07480e3167e265429b85650af61204590927502ce407c245901ca4eb43b424590ee8ea70a8c04280810ea6065c4e88f9f97163e7694181751ea705ac8014b8b810a020493f47539ea60a8c18f8ab70aa214fc2a08f9d16421d4c94586fd1f3d1d4e2a882a3063e3d4c7ce8b2125362adc26384bf010a006c4e880fd0aee15945b58b570ea64a3494f86011736495c2f28adb072244ea3a9c5650aee49d491886ab0ea62e2a94fcb5716d62adc26384bf003a0f3453381f3039a4a343008b9b0bca4482946c72125194a6e55b801b172e1be494580fd0aee159409e8b6b0f421ebc5cd8aff0e42100421a922d08721e5c16a874707c14a2e070834705ca02140418081033603dc1c2899505fa017442587e1101a04b4083810b02122d5c502855f0366203c1ff92309f3b03847a9855105460c7c55b834705ca0214040801b0af615844ca80fd16ae066c08583851f3a0f3c5cb86f923e53e762b98f9c9ea71544151831f1ea62adc1a38b3f25160204042801b0206066c94d8b97079e0f5c53383c315b604042b7858124ea48c4359929584822a42945c0850102065c4e880e9252a) (ReplayFast.packedGroup 6 0xffc3ba410783a214241518357137e2ccc042808316762794096810702122b640dc89a095b30214041801317163e4c30b807d036a159c3ba49e583a214241518357137e2ccc042808313ca0ffc0d98107025d27961ab89e51433143449349e581c62794084812e937f0a8c28481d1101a1f8442589bf0de214741ab801b166603fc59d851d003603fc042808315b2185c0da8b21135e28644f24b2185ca039c17e838511d210dc22e923f16412b6628e88fb05ca1f6407389a505fa0bfc1c281cd254a10da4dfc50903a22b644df8b338ba62cca4dfc01b01fe26fc59d8aa70c461f6259dc2ed07920d64386831495b32624151850903a2173c56c8b33810a02049444ad98ae62b64573c67d13752b662b985cf00362b8c07e87d9140719f455149898a12074404280810036288c2e78a0315c6066c4c44a8f8e463e6a4c8c5731595142609081d1054614244c88ab30ae62a3c3d38a3f159719f45944a8f951e286a559c0850102006c07f810107aa066a547c57314af19f457349918a1226444bdc081010a065c3d38f9f13b1142604280830036185c2e985cf036a03fc28487a7133a27645a38a191415142600d80ff010a020c0da89b715d625ec50c89ea8243074415181210a1128660728a0e940725c400d83cf079226224c8c0850102065c7cf89b691f72a9c53989ae85c70b5c13d4121824228cc39d872100360b8c30b85d30b9e1e5c3c980ff080e102c35588fb1322280c5078a57143227340728aea94af26cc0728aca943302144e6838b028a039407190eb15022a9c1e9824114ad273633989cc941f02140419061217e068485348fb803603fc0428971143227744d28a23028a039485342e38e761c8439382e307de18743c943ef866e1cec39084bf00261e44355850709061dbc368870b0aba1632171c73b0e4218743cb412194661cec3a7872108021f1495389f70c2e048450788fb1431048639087c50bea4a9c20089f70bc61e543558b330eea0d5c1f782e305ca04841ac8ab287df1c5c3398a8f15b22d4c0ff83ef064621643f288ab239a19f459d8573244925d648888f28a1307444ba86230a112cce4b889918ce62642501c673140525d6151897512c61eb44a14adf81060afc86249758a1a0742284c1d112ea142428689328a130744284850d254e24da537c43906520a72284c1d114de020c04080130a1201f4555c2df019d29ce0728b8a94df10044fb8241127d28ce04280830bf206d2090c7210036004c3ca87971dee4a6c2fc812093ef021417787470705277e0e6911692eb074404180810036004c125845d078a0f2c07e89df12ee25ac4ba8b8b01d2260c2b9807d019e248a4efc45d03a20a8c00d83c5079603f41d983850802021404092a705aa277c21c8aef13ee2a6c4f289af028a2e2c9418175200527de1ab871705ca1bcc3ec89ab136626840ff83ef02120c8c42987e910920bf4073867d137e15cc4dd49df8036262607e8a15134a1f660718b8a8eeb042c08489f688bb020416a827c83a30a8c04081d108ba277c515898914b60d545198b4b0eea154495382d5150e07fc13e8b6f0dda154438b8385078a0f2c1d987d9138a2b4417280e307de47b417e477594b628cc4c48a2b003a006c39d87750ede49fc59987091556271407e81f716c6038c0e990a894674ab45b98a47253d277e22e81d105461eac3d28a33141e277c59f92ab14de0f345394a0f9476283c523c3cd0ef1277e519840105461eac22e8717010a0d544ef8a6b13324a9c54a81ff148e2d6c87c812f10161fa4429832307de2b7c17783b306f543e604282e305ca0b9c3ec8adf078a0dea5adc05d164a142c4b14a47821604245ad880f1411277e51984010e421cec3ca845d03a20a8c39386ab13be162c3858773079a488a4efca330e7611740e882a3101e291c77c89de948f100439082ed06b23bda4efc01b02021de40428b33076e0f3452b89a91496277c52380e90b6a05148574a3385461ec43d2845d03a2006c2a88a4f14362c1c1aa873b0eea0f5c93f80fd251511761518a33253e1174589cb070f622dca22ec2a3146615440e8872721f228ac33e8679255e2c4c5b1858b08ba4a5a959c871256323e447b50f98546154439d87b11f23286c39086730cf22bec57b8af38d5618b433183350f2928ce0e882a315e63e4495692b10f5643e495692a7152a2bcc51989d5076a090456f52b185463e4495689210e4e19f433c92af16262d8c2c5870f08ba0c7a87cc3b106b243e2957c7210cfa19cc33c8b1316ce2d8c355862d08ee19825a5c10b02122d2c40789faa55b4aac5b9879f16dd4aae3d587a5173d43e687c87ab15be4a9c1208a94a54f020c16490c4a1f3100487c529b803a004c35586b3042d43e694d8438946705944908af30496007400d81f301fa1f641f092a714660fec39087470f293e4615181d115e6092c00e83cf079207cc7c890f9254f006c07e92a325561e944c492a715554aae4ce8abf254f038c0e690a8a54727143d289d8a1f3006c07e872108021cec3ca90f9146619cc35589cca1f31aac559c673156528ce0e686732152038c51950a9810a020486590a902de3fd27c8c2a303a22bcc1db8a2b0f4a28fc200873b1f212bce57987ab21f21de451d50f995e61eac47490f90ef22b7a87cc24b15e61eac3d2801d2546)))) (q (q (ReplayFast.packedGroup 6 0x286e16e899094331cec39082ed0e1a0f54374876f0c6e176429b81ef0875283e50287b115ee19ac57d4a0596c619ac5b3480f820e212c44e873b0e421e540428083101e06cc195833b0222163c35d8a03941e041a4f2c1071096021404189e5113a229454887e912de280c502880f081a06cc195833b0222163c1208a67142b0b44507c4a70479280e083884b13ca020c44e88a515221cec390845d09920214040801f003a090453383d307ae0b4413d86bf131227440f686ab0e16051431b876f1e0227de29686e893df1c243b749e5820e212c22e836105b60edc1e68adb14ce10e41fe929493bb0ffc21c49a1898e12dc4d049d9a54627424dfc6e90aba1d942c78587027615224d0c52d0bb1229620586b3040e0a9a22ec45d06e6117438692a1114925be56d8ac30f622b4222ec10708ba212e38f8369251d11760429257020e22944b8884b058a0b444b789a10f62117456849a1958629ec1208a4e92df2b6c4b78a90933b1c243b84999866a0c9c11e4995810209f24c4c4c7096e006c4ca484b820e22944b8884b098e12dc00d8989132b176408181d1138a26dc3d889d0931322940838971109626240418081019e257c4c8c9530f62250a4c4c0850102006c0ca897f827604024b8c36108020b6c21948a5820e142444ec89d2461212e0428081109617540cd484b8e16021492b884b2542041c452923112d71c7c1b48730914b041c1b088a512431c7c39848a586c2131c25f808516d62b6c55b89d117360e4416d843307fe281430385e9028a441a425c70b020e3dd4284c2db086d11769408a5a863f03e42ec42a392ea2292083c2a308ba1ec43d2831f0a12041c490884b147e19f4339867916522e4c5c2862d0e121284326484b86c6100442583cf0869212e1b184c7096e4a34200873b0aca203c42585d90edd2486490889c88bb0c7c28482a3003a28ac4b589710ce619e45b38b630c5a1c2432781f3079a11724b8c509020e0c7c4b584c7096e2cec57183c901ea17643bc496b85461424515831f113a1cec39086730cf22d9c5798b6292431cec7c8482383460c8c91a8822913b4a7c589485182ee403a3f2c01d123e0c5c1e281f4863f041c3f282a30a120c7c428889d0aa24ab420089f7254e1c841b184c7097e0214041801d002610d421c81b305aa0f841768341042e4a6c3cc87950c061b742ab8660913b04d40e84853896e007c2b2856f08c521464e287ab13a907460e88b8a863f1f9415185090aa24ab42008721020e0d8c49084b7010a020c040801f003a066c0cb83c7079603dc09a81f30366212c18f846908c615bc91692550f2d212e39084c7097e1b3436987971dee180a3f2c2a30a12131c25b85d70a6e14e44ca4509820e0a8c04280810a121f945af47e9880e27da3f2c085010618740da856b0b0215dc07080f502761f9437886f3154d1f964b584b7003e118c38b87e51446287c5138a1513ba144408682fd0fc2229c2a7848f09163ec217ec2e5010a0204425889d05fa14a41c285af03351f964b58a03097e004c00f84810e2e0b9442887e5070a0bf442487e910a619f433c9225161e27bc58c87231f36043494981fd06460fd453e47e585ca0214040819b0b5e25c417f884f0fca2284294867d0a222c3a4b8c0810396073433e827f14a5214633e8b0a8fcf1f9c428496b86aa0d2c50a457385ca0bf2284c1070b020a8c2848ae7134914262b981070b0215dc151801b0a1225ac4b881030c4614344bf49838e421cec3c9497f8e1a25dc4b387a714ae286a4bbc73b0edd25c604280831716185c0da8a0f12ee27724b5c57312d625c24bbc67d13dd25c63118b8a92d7142400d81070aee040c1e487d98c461de23bac6dd0c9914262b981070aee0a8c26384b70bbe2e2c09d850916861eb4575892f129514261518107171604f43ec85810a121dd43d68a568a130a8c0838b8b027a1f6409d85810a122b2c3cf8963125f020c0408aaa91f7242444e4509820e15dc09e813b096e007c2c084630ad612fc0098481080210e416f840113ee28cc0428963125624fc2dc81450a123ea23ecca3b0f5a1e7c50d8a3f080210e416f892e8ae71f642b989a48fb3041c2c082a315ce15ce31181d08a130214885910f091a251a0e8c0e1010a02047ce412182d643b2083c2a303a2048408385090fb225ac3d3879f160628ec2b988fb13aa131c25b8b430bbe29ca47dc085010602040cb88fb0c2e174455d81b51686039c5078a0892d7142451f8b9f0f5a2c1c4c88b4712d6039c0728abf11f627624b5c085010602044b581970c2e06d45078a0a92d7131c25b85df1716276247dc08501020f1c0ca47d98546048408381d100361f6451f8b9f0f5a2c1c47d899101fe0f1c934843691f7006c4c881008fb30a8c08381d100361e9c3cf8b0314761f642b981008fb3006c3ec80ff078e4aa421b47d9947615ce2b987758cfa2c92284c9990f3e2672083c1d10546006c2848b33020e1f643ba80fc8fb3188c59d8977166625ac4b88b8b01d2260c2b9867d12fd041e0e8862303a214245998a1913422cec08387d911f5041e28489a11676041c0e88b330a3a15cc4c4805d15461f644dd49a183a21424599801b01fa14240e8801b16661dd657180fe820f0a8c1ab850903a2006c4df8b33020e038407e80ff025a0f241ac855f086a) (q (ReplayFast.packedGroup 6 0x131430149fb8d621a9c26549e18e42101c56747978e421e5a1bdc3c10e821dc2189c2ef07720c54189837b03ca03640134975894a119a4b7c3690479258e17680f506ba0c524afc08512670bbc499494b8382475a3ffc7ff12021faa49fd01902de44b249bc7fd10d6226644c84ac926710141bd492b810626fa3f7c8f10fdd06e60dc87d512ea02148749133129610dc507895f08720fec4958937127e05141208927079624ca4afc1b912ea25bc1b2895f12c525be3f48401146625bc49549758a1a06e60419073010a43a44ba81b9036a44bc0d08a0913f6282c3d091330d6e0a84898829113c125d651580810106033c009850b12e928ae0419073010a43a451581a1225e06e43f4840112df0214874808120320074041893f06e20514893892707960f1c499824104ae24dc88b896f03e528ae0419073010a24ac0da894b10ba06e43c68937052244c24bac96706c60d8403e490f92ea243a513c801143f240c46842fd8f3a0bf250ac08501060ffc08e81b294271c144b541b9898e021425f80830c0e18042ac81b892cf10043e1843892bf257c3cf8966941f020c1fe8a6e94070ca421c437585ce05141ba49eb85ce0dd24f2c32b064e06ca4a5c0850106252a488c911121d27562cc81a1029526de19b8438935f23240454879920621e242ec085010621724d0c883119d264691e845692970ffc21c832b0365250e0a5893b902a1fca47bc8f70111248e29d85d891ef1154464c7fd10d62202439c10b249d2176204829d067606ca398c43f09be010c23980a50beb221c4788802803f007c47b445da3c6029200fc01f020e1cc449187e908ba250c53b8a1305ce0e3439b834d0bea10744368873122221d442e88c906ea1cc40428083127626444f081b51466178c4a54991834214344a5c613150d24ee0419080924728ec1578a9491ef007c08391328e63020c86245f585620abc4998adf126d007e00f89230fd2020c452845d0e42254c4b1893f0f5e23dc2fa873712be0da41b9873112761c141a2894b083a473c4a7c87310ea2432491c01f0fd2020c452845d0e42258c49f88f705ce17d44af83690aea160c2b483730e62252c491894f12761bac1a7810b01ce47ca47bc7ad11ed154609d8078803f020c45285510e420da439887050e06264400f484d91f2213200fc01f096e11a44a191490a162a0453e844f151526462a8872106d21cc43828373098e12dc04280810036020c28685d7019e01c408081d1032e27543d789c48beb0e342fa494781ce15ca2a8c551172e251c3d7850d16d525ee488885c928f020c4528a911287020c84082852265154604188a508221fa4286855108ba020c840913311ee0a1454a45f581020e141c38389157617d453548f786a21c5c04086ed0e5223dc47c8871083a0e141c6839f07462a6c52585f583d609da22ec3e707d229da17ec2fd08ba141c286894685fb117431181071096117417e850d12bd0fbe0b790ac85fb041c4d0845d00360bf41a8834b07de2ccc16d84370792040c0e889ae87df14344a142fd93421174083801b05fa15ac1f78b3306c20b6c07f8439086e07441fe83fb079a26ca1f7c45d05fa15ac39289a1020e212c0428081156607440cb89b712f61cec2fa879707de260a17ec9a1020e212c22e801b0a1a0bf45078a0305b610dc1e489908fc302141de925685fb041c22e89a1109612242c6850d097e004c00f8481010a020c0408b330336065c1eb83c3026a0bf44f581b3081228543d389e5171e2b0a17ec489097e004c00f8481129e287c0868081010a065c070819b07aa1c5c5758a9f0de2144417e87e1114e47342f68a1493d7122425f8013003e120450f89ea944741dc0d090ec936726ac4d982411351287e3d38a14943705bc7d14a0f891212fc009801f090212dc2318a0e942b12dc00f848908c62854507ca0f252e281250ac4b7003e122423192970cee2e12507c7210d5608fa502c6710cee2de24d0c45d0b9e15dc3858107109614344bb89a105b6280a4d0c50d12ee212c00d895f12ce1e9c4a18b33086e0f244d089269407250c4af87a712cd279652787a714cd27661058664937f0ff44b749a181fa07424c8c10303a2249a4c4c337028125be10382c10539203e38f928e88bb041c40782db08ba1afa44ec237066a10e222ec107101e0b6c22e83c9079e0f341b0884b099212fc25b801f003a10e419a840107fa08dc11e89d90d6a07e425387090c5a1934231853f0a6e0742407c9e5020e212c22e84c9097e12dc0418081003e0074009889d0e421cec45287e912de203c193832f066a0cdc2068a05143e288c3c8899107b22624168827b142a1c2c3b7823d03da120c23289a10c6e26fa4c8ca23020e11744f280831096227445287e912de203c19a840d140a287c19b83270e760f5c50787090ede175450d89911406161a511c10713ca286c35f4a1f8e42131c25f86ab163a260c50cc5570c05281693f8b8f0f624a02407ca1f003a007c25b84c70992041c22e884b113a1cec39087950d561e5c25f880f0c06154c50c855913ca4a7c040899104960f5c13d898903da159451187b11409288e00d80fd153e0d2c9454991820e212c44e86ab0fd21cec4f2845d097e12dc1ec8a0f0e121dbc2ea819114461644285899094470d9c2b7814100e2143a50fc10713ca) (ReplayFast.packedGroup 6 0x1d1c203837ca45f0a3c8f252298342275400280a4a44b0a3c3515213800e02aa115c22b04660d028e6c4f300a202ca8dcc0a7000e09127cfc28523c92e5e14280a6961713dc58548cd887a2332571c4f515c52cfe36a8b9695b300d49094ad18c5a193a4a1c725237124260188942920f13e456c4903887a2cfa3f2c3590fc92406248924091f310f491f48f182ce49f2477c4ef248523b6040922e91b748a49124455887a115222cc43d08b1114e21e845288af10f422b454d8e3a1532463c71d23991ca638b87288a9f1c742a747838e321e0a3bfc7190efd1e1638c87848f031c643c04475887e11d2237c43f08dd11ce21f847286030b9418042fb85ca0bea17fc2e505fd11c621f8470913f0bbc568487589ee3e7a30dc4f50c35219643a8864902721d4409485591f22152435c8f9113d00464358010907b21ac41e482f90d620ba40ec86b1039201e4358806911f240c44748ab918e22aa450c8c71141208646388209173242447648979212241a42fc90910bd207e484881e910f23c444348579202215a44ac90111b5224e48088b88d9323bc36444ad912a12b2448c8930959223e44884ac90b3225c2564857911e12b2191c8590645215642b83228fbf215419140118fbe00423edc7db00214a560428083036948b621e84910c8200bc91651e589be47924bac44512e91826040860893b31c8c4ec525b8e42496a949c723252525c63e189708f8b1c843e25259810a49626a4c3551a91489e3919226847f1c8c11f415f810a057a0adc08502b50586042816082c702140b1521589224852243c447090d11fe223847e8163020c05851c58106471205cc083017146d622391b48f271c843c9438385de0e0a1c0c2ef07011e6e390879a8f2b1c843ca415d810a057228dc4490a35026e040809a813b020404e409581020252231c44508c51e66390879881bf0bcc06f431585da0c52332c7230cc946fe39191be8cd31c8c33446618e4619828ddc7232375198e39186628ccf1c8c3334485888e1212240c447090118de225863688c311142304469888a11a2233c44508cd072617881c8816f020c05b40b3810602ca8eac08323a9026604080988abb1c942ae5237888a4a5205ac4f9016929de36d8a76946711145194b0789da2c1a8e1c7c71095041e3ce810691c7020491b48e1888a470a45ec6a30be2238447188bc9287059c0698943011d4a6e43c87eca52b134c2a1864b08d14a3e27884caa38f167c8e3527f887a49fa555c4d3155528662778a18a51b190494548e585260d0245fc8bf11c94a2e12f8a2aa5131df4351528389a6111429b84a508c54a0621f848d24ff097c59f523f806a09ac3239212808f011c91f526984be022a91fc049068148d632d867ea463097c047522d88ae488e91e86928fe321ac3f8521b888a134c29b8462a3e30c8c36491f110a902d6041804f053202d28f9c7090eed47be0d28340a38f1674374485b864621d442d48179206205a8cac445099a118a7cfc0830b4e06ac7cf510fa03644e40b790eaa2171fb43fac9030fe9441e0f6823888cb111423250f9a3221d5c8ca50a980522d9a548c0851521429617791c691672bd458487a5160121f645988e310f93e7e0ae801501653e767ce905702e240427cec16d02f2444a7cdc7450f2d3e463ae86949eeb00a4111808b24360ae2589cd8b1af21e946c64835962620d277bc00304892e7e022807695b3020c56c4b2f86c62cbc0a0437f85de10141bf4b9b973605e40b89002973740840b690f0812f020426880bf012d2e5e36e868b0cca1ad25c9cc35185a1e946184ad9816602dc00c8ad8971f0bbc1bf4b8b8eb21d748524b738a76175a5b7c6e915f6112c2654b6b8eb21d748ab43af882e0eba423c86b108d248e30b892296cf088c8fd48ed91da1b225a3c4a9168d2d7e0a7800b04912d6e0c080d902052d4e00b81f49697005c0f94825918e20925a3c3af029a20544334b438c721a4a59fc0350c82484a599c78f0dd12c9600c84ca80cf134c592406580ce00040324b2f866e10c24c8d2110c822642592c4450bae150c2998b02964315843004b1d81a6053a589c90110ed22a647c88a8961f081c14f4b0b8ac2180a1bec2ef06f92c1e0418045018602ca54fc78d153d02ee02280bb00f52c0e2658afb8d161a243744af3802e09f40fa4aeb83ee0c1c1a04ae784a61a52571c59b0c364a8430348d1a3de234256fc02309952b6e36786dd0eed2b6635484ca95a31d041be4acf88961ba2565c36308612b0e30785be957f0c1c0804abba42e233a55bc7cd086d2ace05f91d890d323541d788e310d11ff643587fc955714dc2ec4aa790820ad2551c835120220fa458c90311612a7e30f86068c37166c3c6861b0c0d2a6e3858770952b021406c9258952303642d3815c950f00a40454a818e4a1c843054a7d896612bc53dc7250e42180253bc3310dca198a539c7210e5e2cba466c8cd08ad206647188188ec71d8c3b486e894df1cbc2c74a4f949e022a535c75d04da05e4533c69523b6023252dca0b1169295e17982f1004d294e0448a4fa3b61a5246bc8bf11ae1a52525c74f08221f5a51fc0290446487a51dc6b30fad211645f884491ef00d447b4a3389a615142314a2b8062283e04791db0d25282e45f88d68c13135404e46058c1212ec3024a09897a))) (q (ReplayFast.packedGroup 6 0x1abca21c2130cc5510608583490256202c406925d1f0a15343618572a87f169c0af543d804e295c10683408e7f1cf439f84caa87702b40dd445b88b61932a1cc3f70f0150de00b81f8a86b0a1c12353ff8066190c9ff47b98e761ee43b754338e7227aaa18c6f70b721d7aa17c3c7086950b602884f3245550ae39a8780a8531bdc1a7839f128d509e3ab9142a84b012c240856b00f1508e3d1942187da1072a0fc3eb083950764fd8794a83713342324e6787aa258a730c70d12c5397e08489f286ff05541bf4d679cbe35ac6b4866b1acd397e73086790ce6397a730ce670cde3982a0cc3eb25671eb41a8872925661072a0bc73b0f2d026e065809a9587165456153f1834216649f880a4a82b166c27a84caa82700cc135808aa3af190c8eb4891887e2242341c6830fba2222a08c40d0f35503e2ec85e10b261d3c9d6c857119e1a52504c4bd141218042068794a56b4eb495a540d8b421762a05c18f013950260c092b48f1b13d43c652f9a5f21faaa03d20d0b755016371868ca3c7478c951401181a6165c008482f905e2362448c8912579252e12b894aa807088412b91d6a80300a49ffc69327fb476c045531981a64c629fdc03101154fe68f0883ea7930a148f092172402001c9e2520b888e4f2241ac03b106a482a4c8c43d13214fde00a807ca7eb169c0dd53f3818e4c229f8c80711312a460d58a90a7971c449e553ef83820762414c22110514fb606b8340a7d74b0442c537385064dca9f4c37d0e92132a9f2c287277d2e3e3a08b8ea6a7098c9f24829805a190c9a9882903b14f9e31c88e0a7cb4b749c753bf9132207441e93bea407480c0ec53e3804e03bc0fc53e184a648429efc7f100c54f769888456a5b3094c96c41af835e02ca9edc62d0dd14efe9df814aa7b3094c96e869290b7216c47f53d78076191c22c53d592261e029e9c04309be0292448c88711214f4640093cf90f248529e6c55b0901248e2cd818f12454f2e0f8926ea79313c458153c7851e02a29e2c25304894f0e1428244a6ab05849aa815ca783012c223849f11dd4efe0058244a403139490053bd89ae062492253bba64e21dc9dcd1e1276f0a448f253b586760a7a9d9c633090d4ec62ee85d90e161cf437453af8e8e101c3ca53ad880a0582993c039264d4eae2978afaa7530a4497b53a780aa198c23f53a58fd64e8e44192bca74320049cfca1f0d254e7696891dd23c94e6e05493998d424e5e45f8804a72b14dc9c9c49708c54e46107863503914e3e3238692a71b185c2eb538b868204e45cf4137827e04dc1a053898e12193a9c3c4e110ad239605988e524554e161ae8314a707113c57c52b78276011406092b6a703166c30b85d8a6ff06bc0d8834091cb1024472537d808a03048f4537b830a4de606c8160a6ef132c0b0874906f94dd612f87fd01154dce0cf80b8a6e31fdc91d9214a6df07a4013536d864e06da9b5c59902954da631285d6957f04f455f5367809a013c1a051ef835247ba9b2c5110a9a14a447d88a6a6c7005c0fb536195f647f209ac13d026a0d029afc05506814d7606c853b027603fa9adc5530a354d662459344a3fb02148fe53578bbe05849aac405113d4d4e11091fa80c300fc0305345806a19049a28088a6a3183c2dd534f850a4bc23edc83b0fb54d3646492c4901320243fc534b89c60684054534983c2009a9a3c0fd0e2603fa237c4dd0cb611ba9a2c8c908ad4ce601a8285267247929a1c71106314d0612b92d183824b4299fc251126e2a1a999c677194122ee44788baa1534ccc854530d89ba4c32996c4e326594cf601081f4a677137c32d829108e617d48f2533990021fd499bc25101154cd62d486e8a6671fb4998c7f525514cbe201889ea21742a48858a8691ef05d429188f6a65b0684052532b800e11ca8dcc7fb0fe620ec8f091b8a65300cc0e0808f23cf479c8fc53278a461152992cf9f10021fd404653238fe6023a990c4070e8e1e6a98fc287147d4c763168662a547139495152bd89ba4af2969c4e525a54c6e111849100c64a6c22a53198b32226440e814aa62f14bc29e86e8a62b2204989c7fd01114c36322848b26194c464418876a61f19142488456a61b115c32d8877110611ca985c70b0ee5028e00380a2a61309c404a53078c8e070434b8abb04894b6e01c92daa60b145c06f530389324c0602580788f1b1e3430052ff81a605ac0a552fd86824bee08b811b004d4be68f080a4a5ef02ac97ad1dd04894bce3ab8698a5e3070412252ef90ee165c42b51fd89ea47f2976c46325d71c3c32752e9894a118a973c04b004d4b8e12992e2a5cb155c23f52e3850a4b8440080a6a5c320dc142888f001e0912008c1c10022226296fc28523fe490a96ec857119d4b5e96b8244a5b71a4c91e92c4a5b3215c4679210a5af20f444c52d589aa4912969c03f24014b461488244a59f196c35052cd8b2a2262965c1c5004d05362cb814ca59305d4018808ea58f192432586e8a58b148c22c52c38e062b42960c8bf0d414afe025849900f54af632d8472a5771a8495cc8bf11114ade1178076a56b03640ae52af80520222956c4d30a8a11a2484c59912114aae01f80a4a553099c54352a789e21202952c4f9016d4a8e01f8291014d4a7e01f80a6929f253c3af527d89e6014405c5243850a091a920c607247f) (q (ReplayFast.packedGroup 6 0x27fc81390f7034205bc050915b22ae452430e8aaa92ff44fcac691332b12297c04089c907a20f5caa38aaf17022bdc1a286f912fe0a14545885d13fe3fbc17d81cb04f53fbe1e88aaf068a3e14437941e92ff2724ac684b7010a020400d80831fde255c06784a708ca426c01a944f0fee48ec22c851d2b2225fc0cb5591898e12dc935483182120d3c418941eab1f15f407e558dab12297cac5c2d712ad5626040825f204d55f652f82592af9561e37c8572ab0b0214040819b13920e2c88755838de60beaac0c3592aff1c34937557d810200740fc901704be297aabdc24114bd55e607a8194aaef41d41b8906aa9bf1bcca6f5553810a554aabac40b0f3155ce3d195718e6a1e0aab7c40307054abe1e9877888bb1174957556d810a0f0492b556b837a27fa008c037002155a61f68f8510de1072ab3d217048d5596394875f2a33225c47a52b389ca54620a3c6ed256502860a38145087a00d404587fb0fe620ec12380a110ad540620594169277165ca80893b011928560428083036a131c25f8a150f9e1eec30055638ed61772153c33b054d1b0e39c87828a9b1b0c2a65561810a02041ea85d30335557e1ad871103de0c5aaaec7390bd21e0aaadc3ff086955661af8314aaaf0d7c383926eaaab0f4c2ef4277810207ac1688276923f1c4c07d891ea60f09641489306aaa7100c929532584a24c92aa8c1752515254e4aa8953004d517e204945eaa9f03248ec554d8a761622aa5c77b0a961802aa4c70312d5477e0d089d523be51f2aa3c3cb086d4fe69fc82b4aa8b064ca97554383120272aa0c1c123f154fe3b686e8aa77166c274953a81ab0354084814aaa7b0144013553b8c32181aa9cc181248954ce969828f2a654aae27192aaaa6f0a14a9acb972a674fe4159553184ea0262a97c275013954b619d8234aa5719ac5f8552986ba0c42972c4ef25c95466a8c80a6aa4f155ca685525809601eaa91c043257954862618026aa3f0a5ca16551d827601faa8dc24b05c1512614b9448a3c7478c5435519900a22fc35152bb802e1944241447389ba4aec23955178d42545641e88e6aa27139c24e95118096120aa87c62d0cc153de27394f6aa1b01148ea550b8a961a7c32c847eaa13478495153a58082123c9d291faa43b4874046550590021fd4a29400d89560034a8283711036541e41d8248aa0b0dc40b8814eaa07060c548550182de052a45ec0b32456067c14188bca9ff0d2c17f54fd89f2014432e848295bf02142d5837915bd53ee26f94fa90b309741b884ad10b2206441d8b5ea9d3134406588eca96b1874a5a5425894e0324273942529d14ba626a92e8a9f7220c8f0804308e202942a5946aa9f3139c31194f78936143a239c04108e553d61428a3ea9e7186428754f18e865072a77c45510fa16eaa76c87f14161a42a75d1ed28514e4e2669392a9d3134424e93138192143a45bc5bf262622daa73c6e30d9e539c2668548a9cf1b8c367862d08ca1522477c447092e23baa72c0510a57111c47745278a561b0c29349f3869227caa71c10d118d04c62d986f70a5504a6098831d0251538639a877ea9bf0d2c39454dd89a249129afc05326bd536e06c80fea9b31354231540d83125032a6bc33b0479535603883670281534e27384e90ab953462cd84ef0c01533e253813b0b21532624d94c8a99b250c2c354cb80420402a64c5570b0d531e048827ca98b0b7c21b54c38a2214a2947c3ff297d47c6223928e8c5718ac8f854c180a213cc2405365821a4d92a5fc363086952f62b58480a97707dc13c54b9978e52de5e1867917692b7e56f8160a96b13a4287498986c6262421a54b38ea60bfaa58c4d308d152be1698436a61f00ec98754ad820252ae01081f6a953152c26f8470a94f0a3c15952ab83424aaaa52c4ed0165528e0c88104a9431bc43944ef98b9e3be2a4fc5f9293b10343cc549b8c861904842549989ae064c04e549787420e9c1ca8e0e9b3b367497c8ca9070e32b297ccd9d07160e446cf4da5807e4be4031487b85da0bcc43d4d9d995636741ce8da49b5b525c6dc8da3070e36b2a4bd4971b4a0e4c6cf5497871a0e7c6ce54958bce4d92a43c0f9290d043e089810f004d524e01a808aa9231abc241548f9dbe00fc751548d8ed6176a914c81523c2138c914548b807e010c7be529ba53647eaa44c119004d521e3898316a05340a4818515f84da09ac8af5485822e009aa41c73528561d7c44b89128d931f9c36454818bca231aa3fc9111181493e15781ff249d51f602184df015551ee133826304ca40aaa3cc7e7121951de4bd8904a8eb00fc031502984d240a298dc02f26352b6621e8ad8a8e719043218f36a8e34d2c8ef89d4a7db041407f82ed27d951be22393c111de0144067445d807e1172a36c2670d2951ae0cf8602a8d305bc2cb814aa8cf05d4a29920f0b7917862cb85be8bb7176c25985e0a8cb102414f40a384a60a1415a8841107e20dc8f080a32789518e3a0837ea8c301e403d820723ed517e03c807b040e04daa2ec25f14a5516e276850ea8b30d9c11d4471808611c2a2bc75d0b814bfe2cb92fe9a37105c68d545590fa1702a29c03102ea0222a28c04108e1513e01a8088a89b10f401a8175289724dc0445259802a16840c4816124b202742ee84050782227aa24c4f92455511e1b981f2a88b) (ReplayFast.packedGroup 6 0x6149ae5387822206ea9b8c25725ad4d5e388864ca37718b48dd5265893e49929a6c035269a514a476c4d511d92a560c28a94a65f126423252cb8946506a94ac4cf0c46516a93dc263271d498e2cd938c9257030c4955219819a47a2901c4cf29f12c1e0618b0728ca5432887c19d176d423601a9336a063139c2404fef89de132a7f5c0c929b9398641588389a9303b40134b9b83821914a014b8591d624143af4b8189222df61338902959f11245674b79805e097c9b8808a92ff1244111897f24292dce26880bf013213b424d8051285a48648e68483041a102415f86af053d2d8e0c48096969f135c0c780d90b424d5ca044b3789422382581c4450a6617145814b198c72506a57bc05111dd2b562af847e955f196c61e4aab887e1654545c4db10ad297e2fc8796945f123c44844618c72118250ac49908c52816269939493ff135ca0649c9a406115a238c48d08e126fe29b94d8932b138c052498d8fda20dc9a7497fa7be22024b8c595270d257e24792bc92af0114060944892570114583945f2a19229606991de90bb0f04997485b81b2056a3f4c44700aa4b2a2acc5590c05117e22f864c8fcb1cdc3af47e18dfa15ca3c0c08501021dfe5cd910e84ef179ca7141bd8e2603e49c240a18e2603e43f2401f8752075417d401d810a007c3ce80a1170200741c2925715aa06f452f8389071e0e5457b8aaf13921f2413b891f1cc22df448a8b37131a4ac4153c357294109de04280a1170200741c2925704ee2b520dec01d070a562c4ca401d81422e0400f892b01422e0400e8ad52ada1f84abe401d90ba2bdc1f6801f0f3a0214041885b0e7221b44bd891128661b0c3c085e30d361dfc545801d0fd227fc20482a703791fa60508b810bd205145b189c92ac255f200ec77f15160afc00e477f803e1e7442e8af70efe216c43892b1003a02845c0824114be1f1c16883d316fa2abc6a486f30e5100760508b81003e1dfc3b5885d15ee1e740408083003a2b541f3885b10da25ec48887e9170a1ce4a1987810d360a84545824105220a1c52f8feb211a0f5c0b789c88fd3007c05087b717011dfe0508b81003e24ac04280a11702495c56a87390efe217457b83e7003e1e74041899514be22943f482ad10da2a2c48882a10d361e02452c77f132a297c040825f20611dfe42e8af705521dfc4368911010a02845c0925715aa0f9c00f95850c4a2d8c452892b8f6e2e12474c53b0629229600f879d0d86178c2f4929513fd217600f80a10f9a2e0242dc3e70fd302845c0801f0f3a10741a887c716f900760508b81010a0074ab687e10e820e0c52f81f90806498c1568a8a8eff02140508b8124ae2b5400f879d07ce106c1a68351145e470c5be427781422e0400f879d0f9e1eec50a8b63170a27fc1f9955c8143007c05082770f862bda284c059047509de05087e915aa0f9c1c68277028e2df213bc0a10f7a007a050c50915ee09dc54580a1070a0e3442e40a184ee2a2c2848af70e9e007c3bf87d70e5e216c1a6834f145e263410382c50141216e42d877f8c52007a13bc50915ee007c3bf82770c52229213bc3a304ee297a452c01f0a121d3c3eb8b6315ee2e1439a879d10b60c741a7898d0afa15c459b8b4f239e5204439d25d1209216e42d850915ee508c5c2485b803e14243a787d716c62e1457b83ed10da216c4888b372ae6158c2f28b4e84ef0e141cf8277155d216e5c2850915ee0fb439a801f0f3a21b44378911112e55cc8e785e9070a0e344ff895f15a91dfe2848af7170a1c6400f879d145e0abc0ff834d0efe1b1437686f716fa2cdc2b1857d169e21cc4c6477f945e22944e4850915ee0abc1a6877f16fa2e141f6874f003e1e74042808310b60e1420d886d122255cc2f187d1036a2d8c2f489fe914b142457b82af069a1dfc5be8b8507da1cd400f879d074a106c43788970ebe16dc3e88b6290b7131c25b80850102066c0ca862516e51dfe5c2850915ee0fb43a7801f0f3a021404087270e521f5c47f86252532106c1c283a503362722284cb850e32007c3ce877f15160fdc284834306ca0d8c1ac836115de2df44c68aaf145e27fc376872905ca07fc084885a8eff2e1439a801f0f3a0214041892b07fa28bc3e982c916fa0a8414e86ed06aa1a6c19d872911e624443c0877f07f2178cab54509970a0fdc39a874f003e1e7404280830faa1f4c5b18b7d0dda142451783550e5223cc48887830bc617a42f289ff169e0ffc08e81bc8a13007c3e98b7d0faa2d8c3ce82db03720a1ca1c8915256222a4394831d06ae2634050820b140a2c642bd856f166e52045a740a1847a01c44ab401f8992004c25f801b0106028408382fd1702007c5c287a30f3e1e8457b8b7d16c626fc1b083730b0615fc2ba856915162abc490898d16322cdc0808b4f09021b3c07389d916f21ad434e927a803f0284083801f06c2100421c80a1020e007c16c8956803f1fa428480a105fa2e040838af70f5a2df400f837305a20f6a284c0a105fa041c04188e915aa14245c2897115ee229400f8a8b05a255ea4b8c509170a02844b881068a13028417e8b81020e1e8c2848af691d30bf45c087e911d22e143d18af6814302841c2958d22660214041908121ee0a141b88a8b10bb554c56a40a1810642044bf81652b1a44ccac484c7010a02041428a8b10ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd02b55cbb50cde2f12b54c4a718755a9e29d948cad4b133c2d092718a7649c2818c04b093a40c2b51c13700fd0846a1e821106815a86025849f00fa25ac2c8566f89d21864b3744a989522d7a409c81302555a7e30e8a18aafb095cabe569d84ae447a50dca1b1f695a6e11780cd2a3949960259264ac9b0bccb265663806a598ab4cc2ed05e207ca90cc4a724315476253951caa4b1274a925697894e52d2b4ac51d2cb92baeaf88017009a2baab22c2ed2c891e3630f878cad2724443c1569186e209240058148ad1f1964972568d82220502b45c77b17261e9c3d48c549fc712442458fe2ad1317543bb5687abae2aec90856858c8e5a0eaeb8e6127dd5a063ac8694aad309bcab448c9a59223249624f0b8eae3c2ab33ce7d1d1a1ec47224f0bacce57aa784cf091e160d02b3fc4e310ad59f61b981f6a5ef070497b55afab5e1feab3dc4ad2cf348342e0448580961212b3bc6df0edd59d636b8340a5df4bbc9935673a9da115ab38c2ed05de0f62b37c59b29f559b632395fb241138de3d1879f1c6d59ae3a78a52acd3097c5435667806a4ff2b32d35f0a55598e2729567852246e68dc808aa6470dc40b69567264504f609e85410b2127de29c89f6acc300d42eb85dd0a3a05945cf565f8b42062c2ee55ab861256aa5abc4cf16ad56d60c295b49ec7562c7b1565d899e498ab2dc3712acd56462d39590acb306442ed548d83225232a2bc5230b2a515a44fc3fb076e227ab2bc1750eae294ab2ac4db2b115756aea87faaca7099cb28c64109162b62b27c44b038e009ab26c2ed020156ee01a93372b761feab25c55d0b0d59263848654a8ff1e0ca3f8610ac8f04ec29d8590856b0e3415a564586b20d02b21c05109e6120ca16821328c959063a78ae6ac7f1384ac4563dab1221dab1dc37128694a6e017921504464a6ab1cc541061e0402b1bca5b0d3158b6904864704d258b2b1ac307020958ce1298990ac631c943908604ac5f09943ae8698ac5b1d74afd562b8e9e14742ed5629850e070496b56278f76496ab12c1bd062a1c342ed56238e3e163ab10c22127dd587eafd8456ac3b1d3c2ed561b89ba215ab0cc4dd111d585e3ea8436a5b310f496c561584ca1d749d6560b88021e62298c5312c15584e29d95c8ac2321dc90a560f899658363a48380ac17036c9ad47ed8fda21e49875609838e18dab03c6590905581610c81f690d3105c434560380722642b00c1f70042040a9bcc18126f14b0626e92c0906b20d4aeb52c18cb64b02affc59527b157f61e881f6a583190422b9223119a21fc15592c0ab7b190401c95bd08ad4ed619b93b4abf756bc43f55f9a42e4f12afbc3ff079610c2afac6e30c9957ce01d864704c6488aaf8c2ed05e207daaf7c64112b157b60f5835b07a20c42af5c6410d3157a60c68094abcf0bb417886d30dca19340fb55e58cb65682af1c335036d578611882290681577e0c18160abbb18e4adf55db82220d02aecc1910bb1575e12c92f0ab9f190412995cf0006488aaeac8bf2b41574e3a994deaba3165c0b88858ab9f4f8455d93c4ab9b17fc3eb55cb804207caae4c3092945571e14d927cab8b102c1fe87d6ab1713ccac555c3941656faae0c2651f2155ee27b81ab2af6058aadfc2530d2556f643f95bb94164f82adcc283285956de9f79555905e1a5a305c60b0ad6181a434c2650eb221a434a4b4f96b6060426b85a1281655545a755adab5a1a62aa1c4d72a854d4e21e9352ab6b16842ef55b3830e09e2ad8c2872b4b094cad255af94161a5aad6c2b910bf287c42047df90be1f7aad5c0d9030603f2ad4c1892b4f16840af55a5a5e22aec93d55618b4e5582ad1d3b1099551968e694652859568614386a0ab3f0ffc218559d830e06daacdd5990bb21db48e355998bba176c29c91c6a6f716849bd55978106011452b48f191e2565c0ba90f0ab2f23c4853559585da0bc40fc5593833a55840cd41af809a06baac8c1ab238a00540b148e5809e2392ac6c295016d562e391872500a2121a85bd58b02f205d485b558ba27205cc85e4b9f811e232422a4233846601fa4e4c64503822722119c233018250b414a8293239a13cc2238957008a020c52b950d090e1c8c3288b9eab13166442b558583f650dc16e9583858a48aaab4c22d2ad1560617982ef02c155f688f816f21cd55ee00a80b28fb71f6c121557381b2060cab6c30902054cd62d59334aad700940f95569860607eaab0c0d902c555761fd889eaaa71c4493755458d9a1b74329550d8e4a04741a0548587b605541f1528989c24a225cfc04501065214115413382662e7a4e4c03b1391525e3d09568a49f0d3492753f189c64fc296fc25325bd4b8612992e0931b09344c6493b82de24ea92cc4d724b14be6a4b92f89cbf0d2472f54198dda50629ffc26b27fd4c3601d930ca6530944994447189be11c200fc6f5003d0036007800ca9931874a6454ff84a648b28afc26722bd50be1ac942ea8771024a1d48f7887a23da962c039258953e61a59582a9bb0fb4ab946c387e61b0aa43c6f329fd026e268809aa8670fcca19535b8b464d6a491c4d71245488e9118456a817135ca05545f89ae5512a24c0c32a19247e1e3891ea81b0f24ac0540389aa11a29efc35d290d399e3868e66a72b31ac61a87ad18d94e3e24592bca71b012c24e9218a6bb) (q (ReplayFast.packedGroup 6 0x5bd61c996f4ad5f0d3ca0f53a389164e8a09ec72d0279595621f9654a44b13949125541849a5502664c36519914ad606c92b485ff1bfc17f54f3899e53ca2d4c5a92d5d50eeb7c96a2826700d40994b03822250ea45ec4e1117917362e68b02a6ef02149bb489189ba22429d8c4c527615d3e3a184caae9b1384ad0554d8d5618024c6c6232a99209e7cf882713194c6e01f931aa8e3034c0b59470ae9702fca16973f2e255d2624f8550ae8f02fc47153bf850a138c0d092e1277e200400480aaa7cf188489d508389c21a82772c43f2c353b8e24d94e49047420c7728ee3258d0d4e00193c280c700b410e8062824b0fd41a981ff024a208a4c6c98d043a093424493e727dd5d1632d828708e55d0e3249316a7734ee43f953c789ca4f1a989c4a326255d062e894d8937f12844df573f8d5e489ab9ec0c523a9559e12f9566ae7703249de521b8942486a2d8c641087a287c43c888f0b621a42a91c03301154ae6a9192b92e73196c26e86a0ae6f1adc15055fdabfa07d2b9ac6b32e67102c3ca46558e1242ac32a5731802a01eab97d563053d5cb620482a49c8b1024a864e1f8f3e1e947204e179c2e39141cd8e1e9c2f0e8c1d48e16ae5709ac1339160a62b00d498a8458a05b40cc131902cae531904321902c8a7f128429f4b4f8a8a2d3ab93c447010206242d086232d5e132c92c93b10c66120a29fc53f23295c9602a96e8ae4716840c285d8a717030c9c555df8b56577aa2bc17728ad5c8623284630e1e5c7e317864eae3b099c14291b89fdf169c04284471fdd5c6e8f09200ae33012c24191bb00f5576630c95d8ae2f015498e8464ac53063492254f389d253cab07c1ab0c0d4be61c0874b2c1d4026651809117e536760c3952e8c6b083c31a866499970934b144cc98fa6248217fc34901ce0bfa663cd9d25f2332c66383891991332e1cd838f1995044e088811301653fe68208ff902d64022b8ac79f18654c16b458c5881e3045c0a980f12609558e91584090165046628c811901bd2d7e3129562932b00fc4ca483d903a20f45af571380a213cc241414b902e052a4c6c21d13195c4604184f9164a4712b87c00323f15c3629d8104931b2634a3a570984425c22a9ec08305e20bcc223953cae17087c7515709843e3a92b83d1f9050e2a8e55182b2adf3020cb7c570591ea1ca2b78c2872de13db61438f6c9ed30a1c7b45703843e3cea66ac2ef05da335466456f1850a3baa778c2ef2de205e40b68ef11e424dec78057018dca1b4c17882ed04ea5c02ad2c2852b49575e8ee95d698430bbc1768c19983230841c98c3291db1b9436982f105da09c447697018c9a07e2973c08125cd5b4604096d0adff039c60e50c9838200dc864558184e606629fac32f06660bbc179815b27ea5602b7ec22f2d315bc60b2817502ce3c84b788f00a5cf0bc4179844725cd5bee0c496f0ac9b14ecb26557b8b4e55eab7cc0452da1335666a839319955bde0c596f0ac9b04ecb2656f58df21f92b79c143032d5bc62d09580addf00d404796ed8ff6282c90855df81b20de4aef56eba39a0b2c93e56e98c66198ab73c7110dd15b96181842b06d95abe2aa96aea747264490880012746233ab71c23f2a1e19440fa56e184d21d7481747738e821dcab43d687111102f605e8956ad5f0374b57562586ba5892b6fc1ab01715b76244921a92bf01044af535ba4c64d6ca9f52b784aa4adab6dc0d92bbd4ade1b892b6adb3165c517c04109ba28ba988c041271e4c4490a56d78eae1a42b6ac48b24fd026e13981870135268612c8041091e190c95e89a10d254cae317868c8d0b137435088dd11be20dc443932b048902ee05d8045243103063ee8684817702ec06086d70d96193c96540bb818202ec78d56d38cb6545ab67c82f0d2503060608083008a5b3cb68c44514ad5b3e05d8f16a6e307049b856cd919e1a4aa8bd51725e15a8e251892a8527096412f902c81830304162944881830304a248293052a129cb5156cb8c865b12b60ca4903a62982af4c6432d814ade0e08248a1930be40ed4133806600c486340bb81764adc099495784e657a241ac87f105a0aee12c93ee82670aec09945b18b62114a119c03b219104ce05d8045018204cc2448550826702eca248293052a0a0c11980c1106a3b0c76082c5026502eea2489570176553a4abc0452432255ab63c8dd11be21e4443845700024af24abc9572d8d5a1612e969092af255c15dd54f289202ee15d84a701754b6e0cc8619036d06be27b81aea19309644c84957a8920a0cb6589570912030403f821900760964b424957a8920a54149895725b64324a8952db8c8e08cc060938b091609647fe92db209d5b2ea2482831069301e32d8c06ad9315dc03f56c78466405ab62cde31a6219cc6f2510582ce4412b5fc4a7125508ce119927ea717129c94a50af8e4a162a3f1c7e302da05e4857413382664e2ab43c8bf0d3d4df608881b6a1931c8cb5f42338912512414a8293050603049be804512ae4a542a890c92b1608ccb5f9512a193122c12f96c52d0e4322b62c25f22965b0e32092daad8309ac51556bf94ee04daa9fc7652a7d4a1e36a9286ad7b1dc4b5dc6cf0d195ae61cf8cbaad6f126c2d3969f0a5606b49af56b5a7ea0582b59c3d102015ac6021930cad5f14b428d56ad8b362862113c22d044e) (ReplayFast.packedGroup 6 0x18e410782df0d72500ca588e5108d212cc99e81611b0d1ae616a86b89313129c0a046b990a21604107863903ea07145a988510d724a3ca5f84011c5a03d490c89889c5b4c24244856f0c0a38cc7168d110c823a1e12e903c9c67181493f914504be3442716c6412091361e3bf96aa8d732144244820f1ca206f4176842f0e461b2c4b187cd2612176c64386b91c663b2493f8f4c90a30b7c7168d8682e705cc4288ff102e23ffa428c16910a105ce0b987e29ceb39d46498ca3072e323a73ac6051f3a34441d683951aa538b633d867717e1361e61f867917cd359e64a867919bd358e6c28d66996b0c5436880de924f1904823478185aa07d2107c1bd06ba54a4aa99557281a03d410784b7098e00742ef8cb5037a503410784b72a5203d426385df05b21e044934cb58f02274433c89a4841f0d7493786cf0d9654a407a940d2aae554c72881bd05da083cb22842f0802358c12582db1b0e199422393911a9211ec23382df012a5d5412f97291969361e16f8d871cea38b467d8e871d123a2c1ca879f227d39d673a8c5c9b0f38cc89f8d870cde54aa6c3cc630cf2361c3cf8d889b0b5ddc336867b0cee3612bbbd7770ce219d46bf57779afa19f47434d6385b654a407a835d24de1b3ca0695572aa6358c332844705be0b549c88d4908f65ddcbc9cde51a6219f46e0577797fa19ec5ef4d6385aa358cb6246b9997219ac65b420f86ba49bc367952901ea03b4a0695572aa6394435c8205041e0b7c16a80952f265ddcb625793aeaa38cc65a577785aa358ebbb97930cd619e46b157939bde32e41cc8daa9bbb34bc33c8ddcad6b340c3378ca09c6738cc1cb83ad192619e46694e339c660e5465186791a0d38ce719866f1aa532d665a83ad072a38c2747ce8f1d1a1e8473d4e758ce62fb2667d6b502b532d667f8ccf072e32d2107c20f1ce91ae616d802500321ae416482168d73111c19a86610d7252fabc8c3972ea9520e2dc85b7166939d610a8d489ca30fec1ae94bf0d7a10c2622c5b90b6e31126ffc5b90b6e39d26b1cc9f1a660eb46c34cef9ac6520c33a867319be37fc7378e511cb2371473685b707ee1a7437b8ceea90730f433e8c629ac72fc45f786711a7e359464a8d6d1ade34a46b183f70d3a16d43768cef875a520a674c4e90c01323616a86b92a1e07d2643cebf1e4605e47894c85990a321c67485ed19f1321e2f485e719dd32166438c850bca3232a52c04f29495e3ebc68bc10b662efabc6cbc9188e16d462b4cb384da099481c4cb1996632ec2d98cb0af1715bc241855caf134dbcaa9420584120812b96c207015a5cb2a96c36729aa01c4a9657878e7224441439438af0b3facaa78165049658dc2e157838d660a7abc0c68b09952b0e3ab8ac2a9231234b37546b80a2139ca48942c814b478442b80a50b2651aa99dc04309164ceabbfd2370ee15da62d09768a78b20dc4478287001e4f12bacc1eb2eb15df63778728840b081401354d18e861e4a93bc43d12e119fe348879f0cfd286630b859b0aae14ac50c94d100a649da0eec5d3079e1de20ebc1dd0006075abbdd77b22c6088c7e0577b843e08847e552f98c5253da4abc0cb11c64be44ab86bd16d5255e97c80cb11c6255c89c87570d7a44fabbcc29125715dde3219118aeeb459c1b890faa4ab1b3492a4e1d9c3a0e1c72057738dc61b742d65621805a5882b3cd67911a95dc61b890ecaed71134bab4b2589da2c948ea5769888e139c26557578c82190c88d52f98196238c4ab92f90d7a1de297cd76901965dac634896509a254e44ab808109f65d5c97c8c28aed3032cbb5976918d15dae06594e912ae1344922816523b25dac1689008aed7555c60e976b18be074c29f864122355dae29f843aaeaf032c8ec82d518661af4268953912ae5da42838c570f625d5c89f576981964764268924502ca0b44804867d18812d3e19a8327046928ce26891332ed6456c5198fbb0192238ca9c962922ae43dc89f87790eba2d3c84081b503422f6a5a7c0c911c65da48ab4a33aed6456c8998a3322ae1654bb48b4f21015da604b81812ed243dabb7c27923b136962ca8b4f89c600fc9714a3391c602fc84084e3007e5dc4892821d2ede00b48a48a33169e122487b81a11b495dbebb788e2aee3517c89f92df06de4decbab576b8a7e452489994091f765dacbb7c0bf21025db601f897f805e25fabb5d1330a7e4524a048fbb09a21874a7b929b22a1209e0168826aed3165c04b80bf02ca06348ec913f04961d741b88ae72ecf20f446c5765857620bcadf540989a25d929f4c5a728124de40d68d9d27d15d960649696aec7287c34c57618b4e2862bafc4cd094252d2baec55d0b1d51362ca84e32899368e0218010826f01fc03d8049026d367e14d91c48fdb1fb4a3a43a79b46367c1d683a71c31367e6d18db90756367a6d1c3a1074a0e746d1575b8e1e1524371924aaeb30d6cabf4e45840e3912474c35f11d15d5e1b890f6a4c30bb41ad834088470ffc0dd441f83d6555a18dc4230636107a707c7bd2e6937661d483971c1d375625d84bd0e99344e12c92609a2334446ea8d130bda3782688cdd91a22179468c4dd98bce17a46ec4e1387120e8c1cd8e12aeab097c12c902aaea7012c24c930300f615948dd84848183030444457518932012c03e5313899a4c4a70fc7a71c3d))) (q (ReplayFast.packedGroup 6 0x1b4438395290c4a498c9b484c11916009c0f2954e99bf337c67386770cf235b46a683971a51339e673867b1c4e39b41cb8dc499cf34d46a883971b15337e66f8ce70cfa379474683971c5d339e7318e25072e370266fcd811a9e0e5c6984cdd8cf235ba64ccd390cf237a2645c04b00de592a644c6fb041e06f421b87cd2c2e176a640c35529411bee37d87cd0ef11bee10786fb086d313e3d587a11a111bee67a847d19ae33e40b983ff1d12083c6b392490fa603840de8c4f0c72340466d85810ade33746428c8119ce322c6838ced0df635c2640c6ef0cf2325c6408ca31ae23262627c0e106ba06f46278cdf061e322439c8a371313340466d47398e722622644c35d037a16042b78c8519124f2c59d4c8999fa32246728cff19ba33ac3768d718b664d9266fc1bd06ba554c6808ce519fe327466d977b0b02337a6b3c13b19e93406680867b2665340667e867d193933d61ae847d19ea33e607a819888fb335c1ff8e5108fa12cc0af80f509a2133c0ce4cb397fa302433b8c049907317c6348677188111f60de847d1cce258c07a87810d9e1c1c388952919662b1c7168c8319ef50942538bb29967083cb0b4c8383d6535404c4bb38cca358a563c5a10bad11f6107961708fa0d747288cd707fe216c18a87110e0e05cc7448ac7176653546598cdd0bd2320c6458677191132ce6848ce30cee34025d9cbc1176617a45e54ac79ca2335c1ff835d10b60c543889529287e05cc107913b19662b1c13e8cf59fd60502677c90f0d85336e6b38cda99670d740f5809d047a32cc0388bb699bf16cc66eccf519e219e464d447d9ca2335c1ff835d10b6083c0a0835d10b60c54388807300ea491413e8ac682e7083cb0b816519ae0ffc1078e51037a10dc0b9885b08fa1dfc3e685da99b333642da85b71ced336673985b91cf9313ea0193cb0c110e5689a8395228511f60b2808102e6083c21b835d1fd61344922809d279611f435b84370fa6142c11e8c258cce358a23ec437037a0d74223849b09ce1f4c35b8587047a4aec6b1847d1a912ade1078ab69677134404e439582e243b20b9c20f086e335c1ff8ccd1d12394459d835d062a1c1c0a081652c4a074436786d1037a0e5403980690b0e05cc4a186b70cc6544a5e9c00725ad05ce0b296252a5250fc5e98ca102e602740f2802709721304303439582ca58941ca943f17a649140b94395aa520d740a081652c4a074418a87070da206f41ca9245012a12c425981e502be3284013806f009653321cac1bd188a0594b128c2502b6057c00a84bb245609f41ca912721a644ec82090930062138cb8e4c4582ca3114bc64bdd9ae216e46bc4bd3895e12cc30346518ca2313c5ee85e517a5313e2f385e9189d335e1ae820f08613336107835d07fa10c2661c25b264532d61ff81b699430d740768cb4991b1e946854c4b99ea33dc3cf8cf88f030d743c04c2582ca58940b94bc582da43b2563c85b02b64cf4a944a99838a07d23f1c4b1098217620b9c17315321f8c0ba9104953305cc7fc445b89ca559a1d6c85b02c2116c2144395875a30a41ca8c0a875b0eb41cc8bf891b717b4a71485399c61e7c66f465198b2312c2f68bd4890b121424084f10ca121463ac90f88eeb335c67085b319b11ab623e851a841f083c25fc7d306e5116e25d88e4885f33846668397195d083e16f820e88530ffc681420f837a10bc3888963097e10a435e845b19421ab4947820f26120d7418a8e5105aa0b6c3ba8e8910a1116e2ed899d0dba167c22d85d890a31de442d885110b615bc3bf8e750ce62f12428c56f0efe1fa63028c8522751dd619a94be8d5b1c4431694bf066a2b1c3324429897e083c217871112c60d7418a8e5105920b5465082db037a21443bd86ad085252fc3ce87cd19dd10a639c930907fe10a442d91950efe176c3ba899c8e731ce4338867d193d1ab625f835d085e1c4418a820f03d206f431688db0fd20cd433186651c661ab442984808fd3083c0de84bf085e1c8c1ae8711062a03b40f482db0fd1214625f820f085e1c441ae831501da07a472882c905aa328416d81bd10a21c8c31688db15321fa6b22862d0b0e52fc64687e910a7214c3264a99866a100454c8e3291b70854332847d0b0d214642884010f8652fa39ccc950ce6337225fc42f0e220d7418a82c919420b6c0de87d5297e4a3c19a84bf0b021ce2428cc430ce219f46c44739827615ac8ca864d0c5a13f405b847f00ad146e28d874d0dd112fe3ea94bf066a0d74388831501da083c2c0856b097e593c9b786b9888a193225fc4bf11b61204547442f9ca2083c16482d519420b6c35c81bd05da2d4c42880f503ea4c240e28e8918c210bc2c08d630c6a194427894bc885f314461287a50e7210bc64e8cc319ca0d5433986f10e5233ec479865112221a6ca1c442f85aa10bc89f8395180910be21787cd0bb6321a744c72108025912428c2d5041e0b6c5a9835d10a247a40a048338f4a1eac748422586aa089441987289c6703b4b278d49088e19926c3c06f08f6015c952866699430b247288c2705aa32846044d03999e06ca650c2411829262666f8ca10cea340a428c35d13111e0607a81408d730b6c31c820f10a20b7c35c84971b0e18d43c0497592ea05026c3c1bd0c720b7c35c9403296238b416a8d869c5b03d40ce4d87837a) (q (ReplayFast.packedGroup 6 0x18d41d6806d02e60f141e383c9124e12fc19a8427084a0dcc23e81f5038e21cc2b58485176521ceaa78253206e40cc320820e88fb0dcc1e283c707922624286954f08f912fe493835d29aa0eb40368173078a0f1c1e488731ac60b7c23b87232c8a2a6425f820f17ba1a3c33d86791cd912fe129825922c511f68168d1308fa12fa55bc64322d9249e1ae814112ea535431a83ad00da05cc1e283c707620f244938427156e21ce38f870710e6591255bc173084e10b41ae814112ea535431a83ad00da0f141e383c91ac61f543918c972c8a2a64aa79729206e40bc10f8d30924f0d741b982df08720ffc493815b02be4cf4259809d2e525e4a493cab70a1a10e420083ff131232bcaa7892698473a042da8e78970b54643f24635875a01b40b983c5078e0d7431a8b8504be3284a6a89751312308c658d14302ea42e2650cb8502e60c24650807105b208e2657cda91bca376c4198d15028a4452650c17307920f1c1e283ad0c6a2e1412f8467156e01b48a18c23920619046f2867d1a612ade2868c9681d700c407540b187fe0ff4058422b878a0bb42128ab7062e1b2c1158136970b18d41d68173078a097c6594ab7845e2ada4e6c73706ea51dc0f0463582e627340b9863506ba050418485710b06021c03683c5078e0f245c283ff080218146118c97193b34448a94b8586ba1f4c21c49cd885a0dca439ca99062d18d6383871f075a05cc1e2835d02760c5c31a80711532591421383728c6b0d74383813b062e1c7c0b983c505da2adc1b984272bc10eb62c28173078e0f242c089cd146e18d44e6856f0b02129c5c2817306ba050407683c5078e0254212806d07620f241c282ed075a3a24b22878104d63b521d6c33d075a300412c8872980310a40db84f711c92e160b9835d02820c24036911e939b0b7c31ac50b02e60e141e483b1078a16042b783c7146e2e1474487810c6a01b41ae8095097e0c240a08075267a3004b2283ff084e1814328815b139a444a600c2671da91e066008c0b17f2300c64d8c9d181a24142f28780970b05cc1e483c70b0228dc31a856f00da0f141d8838506ba0cd421c80950f3a328425f8c051802302c5fc8bff193a1c7428886f505ce1cdc4858b8510d618ec2924ca182e60f141ae8309153201d40a048739802302c5fc8c09176e2ffc6018bcd0e6e1eaca18887304ed23e6958886b1902530c11c8d2c8c6b05cc1e4806d078a0f1c31a88f90b02328231ac58100da05cc1e283c707920d74184814112ea01d4039849f03ea28dc04a8635230240dc320825f2d8923e62c088f90b0212848c08643041d23e62448645041e23e459d90369943458c10784a10c82458264fc3c7079228da107ccd9041d325e6588c97193e377a64bc5b90b6e37325eecca117ba16dc2d98c96994335cc6bc85b51945326e3d587a11be112fe13384be97bb2f7464d4c9f8b6a374264ecc0b17f2302437687e489931324a904c95898e13040134c8b988e317c2278c40988b096480b4c2787fe108c05d843898470944689406d8c4601b25edd6450e46358a5a7cb4f087101b60b983c707920d742ed80f9028205cc1e383c90bb64f7c1e2806d045308a454c406d82e60f1c1e485db27be03e41e285650a5a15f42bd8c230976131c26085a101be01b45ed4c2382e60f1c1e484cf0bb92f6e5a9964f17b312045d9406d80da4d225eac11901be145c2c34ab796a601ea4e5c71f0e4a19447838f6f1013272c40448e5867a239223dc04f08f528de622978e939b20244e589cd296d274607c8140939b27340b7816b2001273682d816721c9272e4e589cd028a2f043d58bc8939b30a43d58c2293972f543d58bda90132f1c613814517b11bee3d58bc68d5b40dc25fc24d205d11ee19a833d08f511f63208cd888f7020ca1e922a88f3013c05940eb82ea514c40480ea88ef1f5421c420f99fe33942d98cf082e70d741078173066a10c2217c7350bd20fe4a3f437587e20dd21cbc5e907f255c20f0c3990fc905ce25f847d0df655e4650817319ae0ce4744820f1ca206f41ae8ab703c20e5c25b84b1096612d4356842f2f1211ea217c35d037a39447448cd7067205cc23e8ca10df655e455b820f03c20e5c25b84b1096612d435683ff199a10bc23b847919b510be1ae81bd1ca23a2466b833902e611f465086fb2af22adc10781e1072e12dc25884b3096a1ab466693cb0a0232542178cc1195e0aac89346ad85da122468087390e225e24547862d0d5907861ae8237249201b403a81ef03c2146c4dd867713a6274401349bb93960074013451b937626f4013439788fa1becabc8173072e340423dccdb0a1652e223cc50b1b0d11de23b96b519f911de23b8c9d0cd6327a23bc6730cf233ea1cbc47d0df655e455b81bd041e585c2ed8ca102e6335c1ff8339199a3a24728835d279628dc23b847b0a3601bc27d850b016e015c23c87e9191639d43398cd11a0a0e5c65b451b86ba1c44aa981bd05da5e24b2784c1098615bc28d447b93a227344d244778e220bb4547862d263a111c23d84770d4a5e24263851a946f1c4423e86fb2af205cc0de8463146e1ce25dfcbbf0de22f1a058c045016133ae129912699cf0aac5da4c8b99a6341c1cb8cb899131bc437b8d068f03244436146fb88fa328410781bd01021bec26b8c891cce258c07a8781086e) (ReplayFast.packedGroup 6 0x25d405e83b107920bb421c8225199e005490c4225841e176c2bd81370d863afa0fec35d02e625d405e83c5078e0ec41e482ed044a15942bd81fd016201ecb9884290092056c7448605190a273421289cb026d273621c83fd225e2ee46738bb683fb0d740b989050612089403281e912ea02f438883c5078e0f240fe8069139a325454c936f134a26ac4d482df055606e254cc449088a12c42ee8548938b271c4e2936e939b0ec41848711078e0bb428b80df10a626ce19c83ff2b4e057c2a485ab258d08961ae8173120a0c2405e848500ca1c441e283c707620f24176822503fa01cc03485870e4a214c1ff84011366132408c8519287e057c2d594d313134f6cbc544c983d21c44176936f099232543ef422586ba050c0b98905039625d402c80bd090a0f141e383c9044902c605d80b1087108965dc8bb517922efc5e38bc1176e0aac0ff87ab04492416032835d02764a1244ec2ed2c8a011c10b48618286259c35f885b89d61ad23efc74d159d02f61ae80650c5202f40f782db11391b0e78181671de902f6361862902e60f1c1d8835d0c4602f40a08feb0b021f7a05ec173078a0f1c1ae86290a1a025418480ed0c461b0c05e83b105da218442d890490c30d742c0862906720cf44308438924f3104632846d18992416abe8c4490cb1e7c5fa486182e610941e283c70aee143404a83090d8602f403287110762591436b865308c612ccb6d957d1d7d1f7e10787df0b4e50fc0b083ff10a65cc242dc85b08f60ffc429c2df08711f7e613815b0a1a5cc2361c35d0c52050c0b983c70d8632443ef858119811f7e0b983c7090a19f466246c3817a18a42428173078e0ec41e4835d0d862ed45e3867d0b022ef2361c58105be10e420087df05561b0a3efd1330fbe214c651879f1949214e430867d10a5218633e8ce08fbf090466946c38482324a05ec6290aee12140b983c5078e0ec41e4835d017a2edc16f81fd194e323c6558cbb197210e42008cbd0f3e44ccbc388f3124d07f61fe82c70871050e1fe82c9087102f62428173078a0f2405e8d371bde19f42c08dc6817b12140b983c5017a050c0fe856b1bad07f62428173078a0d7431483b11b561cdc36183850fbe0ffc0fe84388fbf37c468b837510c222a446d46c392ce07f616f8c08828702f40b983c507620d740fe8d27028636bc4b382df17f1050e0b9857707920e143cf8735028507f605e86f70b7205cc1e283b1070a0d7439b81fd0fbe34e43cf89cd286224144bd89110d851f7e4b382df17bd07f639b82e70e2e1bdc2dc8173078a0e141aa87df07e20dd44308865121a07843cf867d13123a242b581fd10aa04342c08dbc931305cc1e285811b911f7e314857702e60f141e4838506ba26243ef8a98931318a40b983c506ba10044c4843905be2f3254ccd1907fe10e416f8c0c8fbf1cdc3cf814397b250c205ec6290aee12140b983c507620f241c2835d1a56373c6d383550e6e1f7c6e9879f17b62a641ba94331a1e050c0b7816b07fe06cc81390c3017a10e254cca9910c11f7e2bb817307620f146d382e7090a373c38b8629070a0d74744856b131207f46e58d0f07e20dd408687de97b715dc0b983b1078a369c2428dcf0dda0f240f08bd992162a669588926939b349c4e68d0c931310042fc8c270f2e32d4aef814092eb019409d955e924f0d542c087290de21bb433e8e528d8750cc36181430bc632d2356c6ad04a2095c8b14873a0e20a44891484394363dfa3dfc4010f2d1dd6304843a8c6b2cec067448580ca1c44664447d88021efc21c447980864e3a114ccb12039083e47888732041028627b847880db402c823816b1ff50196107857d041e03e49ef8173078a0d740328425028208a4117857b17b501960328173078e0f1410780a1079215dc2bd806d17862edc3478bc880db320c659868f0b6e3142032c06504be02840b983c5041e15ec659406582e60f1c1e280a1012a01b42088123206e094c6028c0908fa086415c88430fde19dc659806500ea3dfa23ec3c51812301433c8bde875b1eac60140a1841e03e49ef806d02e60f14a6a85650aee2a641d680a108fa3a2481b8ed504a659141ff86051a22415a23ece891e4644b4133964507fe181464e40a1875a05cc1e2820f01f253549ef835d02822a645a980a1267a593c03985770aca147403683c70762048c23e842929822eca23ece89078e0ec417a815b0c0a11f407588f1190a42fa23ece890c0a0f1c4398c8520450eb60b983c5041e03e4a6a93df06ba050454c8b5301424cf4b2780730aca0f1c04e84af17b1048609090b8845712143ba420f88fa25d44938173078e0f24115850d041d08ae115817306120eb423386352e5125d61158173078a0f1c04a83ad08ce0c2431a9729045605cc1e283c7012a249c076863507620f241ae82ed041e18743148ebf204e11ec3ab8cb52006348c67f81451c6111ee42d96db085247bc25d84c108f5249e31a806d204211f60b983c5078e2cea23bcab70c8e447a115c173078e0f1423e809500da18d481083ad06ba11f40b983c7078a02544ba86350792327c11582a908ee322c80e44778eae11dc213902684570d740b983ad0c6a11f40a083c7078a0254115901890e73d4c7f944bf84a6344a242c4850b7216d472d44859ca616dc726447d86ba0504034897529aa)))) (q (q (ReplayFast.packedGroup 6 0x37a0dcc8ed04e20b74b4c40edab7e289c5cb40df864a0cc40dc823d01da1b9436986b71242037c286850b1e1a08940ad864f1ac6238435594731b0635dc6bf87a51d6653fc7b04225864a0cbc21c8331047a1b8436982f105da07cc04882750ee23cbc17782ed044a3c443ac8cd51c460e4470c4225882e3c4206fc4d1064a0cc411e86e50da6037c11295310c9e3cd4b84864317d9089689986e10da60cbc19282ef05da10cc3b88f430eb203ac61040df864a1b4c49084d1066208f4370832f05da0894a9884330ee2037c1118bf117c22f945f9839f0f5a44fa112c6e50da60cc40ad864f17e22fb4112867728e6199424a8be683d3125447040df9d66037c75341b981da1b9436992e7037213ac35d80c903d23d1c3268f4509161904b54445fa8e6316c6028c5d05a219cc112429d927254d401e8a56837306e407686d3064a13ac35b892103d20a741548325066208dc36986e50c9a1b941988cf6853b1b4c372864d0192027c15486e106620cbc19297012bce0a7421987710432117c06f8f610c820a14608445fa26a190422f41e9819207a20dcc0ed03723b6a0f4c1e926250d4e4b4822b8f4e2582076c6bb01da3c320fec6930c724b2a076c1fd01da086475d8edb050a0acc42087f5106e0d4a076c1fd05e20bb407681f70c723aec2528eda81db07f407686d30dca193c965822b1dbe3b04a3984a4845703b436986e50c9e4b2c35d821f045511ee99b9523006a3cda1d6c4cf03c103b635d81fd01da0c94198823d075a11ec74a8e97094b56fc46788d9242e1ff41a9c353266d11ee23d8eb525521216ae187fa88f7088c22fc285085b56fc42f82b2875b10941d684278c72190caf88ea2884b18e432195f11dbd0eb631c86432be253d476040ed864a0cc435d823d1d8a03b454387fb14164ffc3498f350c7257c20fec331064a0bc417681fd0d763b149ff8f35075a03b411e802901161fec5058b4303ed0eb637286d32df2030cacb864d2bde3d12130c841106e4bc20fec2a90dca1b4c198832503fa19341d6823d2bce09821d6c6e5066254f433281fd0da6193419286b71242020c02280c314ae25744ac866b12c109860ad822ba8e609ec698422597e22fbc3358bec83fb54f4b7c8e9d1d7642a478e41e9894e553c37286d325964ba432781ed2d91078625386230a1d07467f5931309465d020dcc6b70da61b94b7c864d064a1b6c1998081065e0bcc0229449287a0a0c490833125ce199478b86412b9e2dec0b9c67116fd057e21f84df1b45056e111970a81db1aec75240eb983a0e1c61440df882e308205ec2852bae3e7a058c7fb09fe282c28e961d0d3101ce2ff840d023a1e5c36f855c80df0fd4084898680cb38f43d68e7a808f0d740b983c9078e0f140328711090a02f4023806f00e6050407c830901be03ac5a787750a7e194c316850b01621ab4bbd8d331a5219c469a40eb86ba05cc1e383c500ca1c4424280bd00e6011c0a080f90612037c07586350106109c1159645009e3524318853f0ca503ae392850b0b0d037e16f807281bb17ec7cd407380de011c05e848502e60f141e383b107920d74176814101f203b404a80dd085a109451b8f2308f659140398c01201e202482d407386ba05cc1e483c7078a121405e806f008e050406e842d01f228dc03983092d3901ce039915681bb05cc1e283c7008e0d740a08095061203b407c80e100de02f424283b107920e141768a3701ba11ec3568bff176e302c5fc8c0900e61bc442181e1121621ac47c85270ade12445fe40dd8e4a1c847a48ed51e7a09843c0407398160eb4604406f808e02f40b983c707920d744e885da808f02f4242806502e60f141e383b1079201cc216815b120a0c240f7804701ba01bc04184b7098e06e45af81d1134a26a41559737135503760f783090f3a1c441c28023096213045af8a9902c2083c4e289c113a6275c4da89a7191232042d98b8480df011c0b98905061201940f4815b017a121438883c902460bd4013806f0dae1b6406f80dd0a3a117cb2f8ebf1e4603ac77a40dd8dae1c942c384a50c9901be482806503d2011c01384a702e601cc213835d07920ec41e38065090a02f421689050612011c0f481ef0e220bb403d8bd501ba01bc36e81fd01865cda037cbd501ba01ec21386e90b56057c061806f03763754300864d0aca4652037c0dd0dd216ac3c481bb02bd01a6129825f2065011e1ae8173120a0c2403281ef02b601cc21380bd090a0f1c1d883c905da00540378069008a011c6678723044a1ce2115c4450896194a0adc173078e3faa058cbdd04561ce433e86751bfe308a039c0bd090a01943888173078a0f1c1d8835d05da241418480b100e601a40ad8081013a4fcc25884b308724dbc1ff84c902be04642c344ff806a26bc22c415b816203340ad41fd8e220bb49ed889c82b702c4034807306ba07f40b98905061202f424280650e220f1c1d883c905da10e419c83ff0802056c26485db0b0e083c28c815f287e13fc2d589888993145c4d980de82b707a40ad84c9192a083c25b85dc816307f40b98905061225d405e8485078a0f1c1d883c9070a025405883ff08021094214801502b6083c2d785db0aca272c12f87809397083c2d786050ca21e0412990388853129c03d40b186ba02c40b983c7078a241404a81fd0612) (q (ReplayFast.packedGroup 6 0x1e940dc8d630a0e37720dcc3250da62484b624057884e01ac06f86e50dc21b4c197832500ae1af453b87951242544c0dc96fd0c9e4b2c19994731bc637a46f2869d0f4e364c1648db48373015c06f8a772a261b4c21386e50372091c32792cb052218c2032d667054a0192199cf6727463d82123c1b9084e01ac168805701be29dca8986d30d7a033437081cb04de57c4af38771099a128c03f84630aca0ccc12386e10dce0a44411433385223bb2123c7590522249c77441b9884e01ac16882d5057e015c06f8a772a261b8435e86d305da0ccc13795f12bce1dc431c84cd0946118c34988cf242e2254b9c8f671e9e1d6412381b90c690cce37286d30c9e4b2ca39829d864a1b4c4908d411c0e19cc702422585225b4a0dcc3871bed015e02b842700d6037c37086d3065e0c9417782ed0d7a1e5449081b9085a18e4112829d1d2e3acc19982bf05aa09bc75387710eb20a446fe8df7070e37ea199c427066601aa112c3250da6248419786e101be1e5453b842700d63ad476c822506675a6416282db0522363c6cd87a71b2d089621384e51db20cbc37080df0f2a01ac36982bf05a209bc3b88ec705221d641128e0d0ce6351a14ec06b037210b431c940083730cc403583250476037c53b86d30d7a2484372864f0372358c285845e83730cc4035832504761b4c372864f0d7a248406f8a770942358a02bc06b0dca1b4c198833302b65b4402b81b90539056e03580df0dca1b843698331065e0c9453b84b71d521af4a74864d0f2a24847b0823b1e6e5b2c6b1822105aa09cc283877102b512de37286d30d5a072c3298331064a1ab40e5823b00761b4c25b892101be29dc6c289908d5b01ac91694e91d4512de35e806a885b57c41689594884f037c79442f18eb23bc452941fd853e02da0adcd5d16261e8c3d687af1d0501ae356815b00d6037c198832f053e51240fe850b05e23b5c1438e9506620c9453b823d2e26088c767848f1a7d0bc603581fd0a160cbc06f8331053e51240ad832505e23ac41438a77047a109cb8986931d5a233c44a973885e301ac0fe850b01be056c53b9713263e1b6a0fec06b065e037c198829f28921ab40ad84ed28ca02dc0cf81fd085a1b6425b8eaf1ed24aa43fd8a0b108a56fc31c82f0896f165c0b7806b065e037c198829f2892056c3ba84b71d611dd60ad80df25521fec49d883b001647e436dd0a91ec91b66035832f01be0cc414f94491d2a3b5c76796d91da510b606f806b02b61ab41978331053e5124a3281fd0dca19a436c8ed71d9e0a1c21646d99d3a0cc4a32832f053e0c9419982ef25521fec3f98a0b108a56fc31c82f11ed20a1c784957b1eca2aac7b642f185e20bb45fb82b32c0a09ea0fec06b065e037c198829f09da02dc37086e50d1a020c2678b250b420ccc0fe46ad80d6020c06f86e50dc20cc419784d1017e0a7c3468b2500d602fc276832f01be0cc414f80b7012e055c0b28593033e5194356815a896f12dc75646ad9e523c7478084b7887e13749f242a590663a3a0adc06b01be0cc4197815b053e51220adcea502b6037c152806a88f7126cb8942b5892a5c4a152cf4b0d26233c441953d12be3d1a0fec59b036d056e31c8331064a190c3208f351e8a4b2c11e95f080d7037c035815b1e963b840fe8ea5056a0a948f18ec485e719bca3a42a58c7257c415242b582b63b840fe8ea5007e037c7a584e505e64e8405342a59d4a1b943698331066648b47a296d100ae0a7632781e883fb037c17980df02b63b840358331065e0a940fe42258d42382c70488dd0f3e5d8a0fecf4b14ee544c7a384b725725ce46a1867b0449056e06f806b0d5a056ca8982b52de20cc419782a51e5213940fe8081019210b423d829d2e0619d4af384a3181d11ee0648c12885b196c60941fd8dca1b4c216921103fa19347aa95f10cb611ea216c8cf11b22254b8d87fd2e7200040458ece856b1ab40ad951300d60cc419780df054a3ba4b7880df1dd6196c6a1821f1dbe57c431c9739044b4e7c46e415b80d6037c0ad8225056a3ac42138e95084b1a4c46788d923c21ff4900800101150ad6111803f09923b5cb788a3e844b3a5c21294011d69056e35680df0d7e01ac198832f054a1b9437086d30dce0ccc17782ed02b6072caf886390c9a0bccb4c96d104ea00f402b8495056a3a5c41182231a8634fc69d8d3d0ce20e4c1c382251a890ad62168eb11d4e13949e492df119e20fc15a8698885b088c216415b81be056c36c86db0c863cfca4784c88db7037c36986e50c9e056cb788d408db31b4c372864f1dd63a5c76f89a1245a3ba40f48ee68d5b037c53b447b81be11ec76b8f3f1eba191c252447b851e139435088dd0fea287c23d8ec124f63b2a31ac6e10da60bbc1768df51bf20e4c1c88dfd2d1232fa25bcf4b0cb63d1a179d6f11e960a44770406b864a0cc411e84a701be29dc1928331047a544c11b832f054a1b9436984b70c9a07b4222806b1e963b847a3865b05223652035c1ed01be0bccb788a4303c601ac5fb44b781be08641928331047a29dca8992cb096e3d2c7a293a31e8d12de9658635096e48449d188d91dd2211ca534635a5963d747b28641091630ec56c80c91dad18c677393a31dd1149e268953089930a3c2729534896f3b9c7aa804309be0a3ca9a42258fa61f1c6af40df8d76) (ReplayFast.packedGroup 6 0x3c7a42fc191061214d408145a389d2168c26548358a0e142c62a41db89422384ba194d883a3076c874825303b643a40e890ed106a124493a8fa3284a400c421c03527fa4f8241fc2232a6520e6ab181b6906b074487681db21d253fcae78fa305060a14a24906a894b0a14ae741d183b643a47818f0103a2400c2528835092a13347d1846503a2400c0ed90e925521fec50595dc906b3c0478181d12006076c87490ef21523e8c252d6a320d64b2c31c84a483a3128441c90ef099a2384a6c86390a3a07447d1848f008220d483584ed017e025c28785d121e24e7c44292bd21ea1adc87b867f296a43ca41ac83921de07447d18041107e076c874865f89be54da0e8d4d90a3a238431c883921de3c0c780892b20d6197c873883521ea13ac35b81d1262643dc878860d0eae5e1241ac4df03b620d4874465f91c2553c7808f03125641ac7f580c929b220e487784cd03b643a4a9881ed0cbd20fea6c883921de13340ed90e91e063c0410c8223043e3e8c873892b01923faca98906b0cbf01fc923828503320744b6e84eb257243d2241c0550cbe120a41cd4251f461254470974b20d64e4c387851d010214bc50290f103b643a401f82230c7212542668f031e02132487a920b0d6e43dc41c92e50b4a4b1c56848398cfe43ca41ac65b050e545a033c4f900cd208eaea93368fff2a8caa04685807e51d43ff92008cff165497987570c1e501c46a45cd84ba3e42033c5d10b92175403341db83b6129c2508fa30d0a43b227dd2332b024b520edc5cd21da14fc2e690ed232a13ec87381db2006429caf4853711e117360ed900310465b5487741db8cfe3e8c05d906b09f6439c4ab84d10d76553c85390f5049609cc01b81c125a243ac41c82f91056076c31c864708ca43b22a1c5430b9919fe41190ef09f6439c4d0867e9047139c411900312ae032c26894251f46126c287883321da536491992d504e617440cc4833a45a092c8ec482389f64ffc873468589f6439c01dc6470076088441a930e89f713ec33fc6bb21e913eea74900309f643bc9c68fa316f243b424a941b0c72097ca0044fb8d3653a48018f031e0211ac26e865b09f61a14419906b017603147d18b7912be123c23990ed110a22241418a1f117e1f74b9e80b72dc61a7c02786bd104643dc875867f0efa18e4879956926fd20ce27d868508d61a6ca7490032dc6097ca7490032daa43b426684450d0a196c7818f0114c61af487b883309125b74a0d919521e2192498b87570e7e37b2419c0430cb64af46e1888509461fd45438fa29047133422294e920060e141368a630d7a43dc3ac8ded0ef21cfcbbf46858cb61374125826f274643ac876868520d60a4435092b911ba122450f8b4328351a1605d8fa312be221450f86bd2d0243da27dc65b09ba10fca74900309d213b4879906b2daa43b427d824b05221a149f5848f0b2a3e8c94190f089f753a480196d521da13a4879865b08d61a6cb7184fb0d7a13f48ca90f70a6e14fc87888f1032e183c67945f5a54617d44af480984a25c3c99b442f8b661e842174789875603a421346f18dda5592151c6f111b60a8c394478186a21bc472f924d128d1dd61b289208dcf10047cd46e58612580236dc5b7129e508a204c40925f918c62f294dd0c6248e236cc4092bb51b1e37c839f05f51ab60fa95568d070bfc92689f28c9f1694300463587da1ea409587831222202a318c8ab122d14a63839558896f0554499410faa5a53540ef810e88bf1c1c1af8316823f047ca444457859a551a216c10b0a22039c2a78f9502590f0e1e18b8e841308248d944278dee15cc42787e71142243429486c70ebd0cce001808e85e7093ca1a42f181fe0404184819a853b1654517424789ba22620dcc4e51131056e12e81c10c8e4824b36920510fe0e4ca8340df84ae272202bc0df04be015a06fc0df02b6015c1258331064a094c7628f352d32553c11e415b82b6015c12f8eba82b70c9436986bd12421aec53b805704961b94198954f019653a411d92330c9e037c79f8ea31e6e358c988849b1e75037e12c805680d700bc24892a31002200c43c87ef05e6115a02bc0df00d6015c05d86e50da653a40ad864f166d037e19786e101be01ac35e879500ae06e416b82bf285a0b4453b84270176091c7678ead1ece00a414e826f05e23d3a14ec6e50da6193c79d864304420a746be869d1b05091e03581b9057e015cb9e803d064a1b4c35e892105a2037c53b84270dca091c3278d631b0a4af44428a1f094251cc3494247884e196c26e806b03720afc02b86bd05ae50b416880bb0106037c37286e12bce10b434684cd0c722c942c9824708be257c24788851112287c45f87dd0d321a7c3cf9234837301ac02b80bb018a06e4919815a8373015c27680df14ee109c03580bb01061b9437086d3037218e4327864d088a133415a969904320b6c34684cb0b260ccc22fcead087e586cb66433386663b3c4af865b091e1a0a199c2ef05da00a43498a2f11b21ff49188165198e59c47a742479d6628bc7b341b9864a1b4c03586bd1242015c27680df14ee02ec19882ed2b0a08ec12381b92d963d02123cde51a6a19bc6f541b980d6015c05d8331064a13b4176958504760cbc37080df0d7a1e5464c806b00ae02ec198832509da0bb4ac2823b0da61af449080df14ee))) (q (ReplayFast.packedGroup 6 0x308c73883a519c5016e1258351165604bc095802b1256016c17482e705d61f6a15ec42122660fa470082bd188524be1f282351ade397471d8e6f0126386c09488ff25321ec41a887d70d8a10841f483e7125d1b161c282a918023804621885d1c520e2c6718091050207c45fc43e5846a35bc72e8e3b1cde024c70d812911fe4a643d88351083a0c6c1f483e7056238047148dc9077221743eb913e846b397471d8c791cde024c70d812911fe4a6447e927905da1ec41a8835b046a07ac6e483e5083a5abc1f48d1f1c0239142c743e586a20e141d18c291ce2347c38681091d320c5211ac0931c360d6c72e8e3b18f239bc09488ff253223f493c87b106a208d41c2926f0e26164211ac41d063647441f482a9025e380402c8234825338ec72e87b106a22cb459494a11caa0f9463c87290dda1bbc7388e650d8a35bcaaf835b03de0384079957f040a0e1411d823700b20aa4094929106351b161a887290dde39943768e710d8a1c4c17687170ce639ac391973f0c5a38049c4924f03e2042c6e48e570a26090461d86e887cb38ec1a88e5d0f62528472a81bd07ca35bc6268dc90cf239941a887290dda19cc7388e6b077a5cfc71482411c010f9671d83510f62528472a80f92abe5df473240939cde397471d87b129be39bc71d8e5d18ca31e462a86f30f620d4447a88ff1f0a4a6417d857301c2507c18d841d1a3e0f941f48e011886044415481cb165a53540568b031ade06cc0e68dc904f60a8404986a923f9319662a86f30f620d44a6f88f511fa23fc7c2927925320bec18d91d103960aa40978059043a08e46b74c558f620d445968b29070a0e6c1ce839f070e37246718e711c5221743a094631c02347ca6f88f511fe3e1494c91c105520abc6218d6f01220a040e5948701c2043c63c82ff1caa31462ea9250989b528433c8e551cca07c49ef4c29874630a47384c4581c2557a341c10b0d0530ee3a08e2898530e241d08e2919c60f0e0aa84050785309e1e9975898470efc25b4c0185560abc6e48e3b078a0d645ffd3cb17f319e473242cd86c20b342184aef848238a24d3c359078a10c2497ce2910ba380216ccd6f05b2310a44ec59b0bb91efe37987a52ba615ca3c7d35f090d1b9e38287748d631c7419188ab247105f6ba7941c82f705ec0b3817c834705140d145fba6ce02e2211c2df08021f0c5fc83cd079610cc21182750126020420082df0f8610e41b2832b23ea142c28686e70bf61e5436687450e861ac22fdc2df08021f0c8fa843906560d841b280810a161434373878f0bf6163a3c7c6ab13f6111421d8bfe8dcf1f0c37387bf2c161b7c3a191f12eb9108e20082df0f8610e41b0842323ea1414285878f113a1b9c3df960b0e861acc4fd9711003201f4067489d85be10043e1843317f20f2c1e691f5084610e41b083650a0a142c3c7889d0bf614342c7489d913a130ca78489d8a16227400c86b100fa1b3406797352e221e523c7c01300fa24ba358c50d0a162274011859101fa2a62211cbf907960ecc3e1840105be10e41958aef18021a9c3588d030846008c2fe889c8d633004359840105be1f0c21c8aef06c20cac8fa8bf9079a0f2c1d984330d621e5c2fe85f92b221e3c28289a6939f42e40b3901c934f1aac4fd85dd004603f461089cf0ce6269a610c0bf041d1e3e20087c305be10cc5fc83cb23ea10e41958c010d621e5c2ff85fd0bc62bbc1b283850a0a27ec55c899713a62d6407194408d631ac4353878f184606da600c40105be1f0c21c836523ea2fe41e683cb0866582c3ca949f184217f42ff86cd00463002611c50515bd30863a1874508020b7c3e1843915de2274b054c1d8e36080c0374c05a562537a600c0fd1532162a5ffc50b1ac52fe63e194ae88670d641e2843297bb2794acf4bdb84e6553a5b7c4a1099a516a2a3c1852d4914d629a854716dd2f66267927097ab4b4c14784e527312e5e13382852e3a000c000824523ba2e5a5e6cbd5179a0864894911b050a09825eac4a720ee0114a2480c328c1078626780c903c12c1ea248207160d2f36125954f097d2efe9d1848b216256f48804bb984ba33aa318c10b0c61272e2cc93be9393272c4e44b8f8aba534c3034a138b12284c2c74b4f8e4a588a25dc4bb0966143a50cd4e514312d0e12f8f0a8db3081c36c4b25a55a036c9634ad18b3e1cfc2ef4aa3893e1974a884a9ba3c2215c0049200842b199c949821523a9298e3be84e114af196cb43895e94875664acd852d2a7d14ce29991c72b4528de392872308fd059e0b381d0944f3a0c74287ad1c85274619583270375273607485729397272c6dc879f1b6d272e3d387a31bdd27266f98dbb0f5a37c24e2d6b301fd26ce0c6952e935f139c24e971893570d641b081f69353096434949a58d9a19324c4d35524ad25d62459632929f19e4580493b8b2a1d5c9a8426184c20aca499c70d062920960c382730c110fc639f8a9a83470fc44f581a3104a218a495c7170436261c43682230841249e1f48146922f1654b3f49058eae58dc56148f9852209649ce44618a3a1182212c267084901ae9518805117e0a44272806b0d4123c6131912691db098c10e9532846b081c11a489d89d214142654899815a4312444c3cb0869217e12f8c4482974aac0d0859901a6052c40040db81b6217a435cedd2b16) (q (ReplayFast.packedGroup 6 0x32e63d787b11731329e6538b990f622dc265bc0e721a132ce5ce87a3173132be206925a8d8b1b141488287211532b689a8cab882e44a2654c7ab15e9329e3d687af16d9329658f89d91441328e3558660936f112c22389b715f9328633d867d16fd280e19a8a02993f112c2238b7b13b228c264ec7210e762b3a64ccb010cd62be264bc50702e51b1e1a286c698ab2e0c3368b268d6b130c25c83e506c2050c35a417398aa05cc58d4c558cda315264acb0d0cda2ce2648c0e7218d323e33986751645322e1208adc987730ec52a4c8996462c9c3cf8b2c990b111422391850cb645fa640cc2914792ca6594893098f3196c8254c65888a111c8c7865b2325194e381865298ab19ac5914773804a1dca626d54903e531161208a928da70c943698920984f309c5c84c3b94d219c45324c29943a1eb451c4c27971a1eb457e4c01972219d451e4bff973219cc51e4989964619cc58f494795d22c8c3d68b26925f2ab43d48ac0915722ac2238989125e3f8c93f48ab888e454445596d5131122ae4a380cd0032112c22384a700f61aec4ec88aa928f24bc2538947131244cc128848b14a92fe626f8b969657205c41b9684928f251c595902682c713040b14b2b888e45441259651125d2ca633989608c17130425c860a9157111445549b793b228724c4c947204d0eae260802313720eac4c48b04928f26dca749133128e24bc223915125363eea577c713063126de4a3892f15de032c22289b695df111421d913304722bbc3208a3095df088c10f8fc4936f10ecaf74947928e553c125892f088e45444db8a338072122c4c849c5a7062bb24dbca332185251eaa780c905a20064214492f888a4522495c66f163d0e261c48a51071e2a821c4c389070e292245dc4b101320f2c92248aba356196c4ae48a78fde2d9a450d20f0b812226384864c90ab26e456283991609213e27b80830b4a5e02418c2592b6d1fb611084910fd9207e19589b6901b32a4b5c8cac8fb712d4b904163804605741df81628ee75524a2346d98b2a183ca7743ef82ce0fbc86b46c5a30a0a1484c46c38e3e161a360c6c31d9917c636087828a9f04044e295568a9b138c2ca92e289935364470851d0c7258dc2e0445784ce13241478001243d109e3e3877888330d9c36c44138e761c043da877086431794488925d2ae20c84a4043f58baa4c2a1f2c36105b6259a16cd0b705b23fcc0bb902087431d043bb43238e06193217bc25320310bae54b87ad15250ba63db925a85b342dc80d42c18b4e13dcb0742bd84be3bdc9344235876a0dfa10dc3ff07fa02da0bfc10907d6261a098c6ed0f561ca200fc7d3003e1dd2097c7c90ee904360aa8382803f1c1c70d87051caa1c04738872b0e5a007c0868e3b02620e141c98e2907f610d2086c7071c36007c63c83490e0a3954073872b0e0239c410d839f28522124427925d11420af42b48e5d0b661ebc213401f8e561c1c70d87051caa1c0473885830ae2397472b82c11a3e09dc4569299003e38ec1a283eb073e04bc20e401f8e0a39543838e1b0582347c3808e710e56160c72e85b30ae2395c375810d292a03a46718277114e3e1445585e70c0a1c7417287031cca05fc70083f5046a007c1918dc903fe115c6b74235868e0bdc6b7913b08ae08d2160c72b0e5a1c0c73287071c361c1472a87011ce21bac16082e91c760ffc9478439070a0bac1a382d885d7007c4e68dc91112338a174c7051caa0b0408887011ce21c1c70d87031cca0d141cf86c70fc2074c0708d6f29aa310a160c5711cae14443808e710b0639742d986eb109e228429287030c82399211ac3b515de3722098c7071c361c0c7328e710dee31e407383490ae62124427925d24f2228411a82bd0ad239743208130857b31e437b851d1656395c2c485110216231c2a794c30c1a136c2ca88bb0be108d63838e5f1c35086e1b98e1b06920b94086819f07d608d472a87050aea158c4b58e5d1cae18146b7871d0bce0af4738839f0f5e5abc41888710436215215ec349057a510489d80e319c60f5c6e481cd05621064438884d1152153417d42bd870a0e741c38ce31c5217543b9423586e6386c1a486ff13e620347c2894728520e6c1c38e711b9238a4380837a821b04240868c790ae2395a0bfc3fd06ca1dd4367870302fe35bc160843882ff399433794451cd504be1b58583101e39743d78e708253016c2868c428127174c3e5877880b739bc71d80931c36016c1ae812f1b9204a41c293cb1cca05fc73883a519c603d4af68cdc82ff0d741c293cb1cca309c66e4129825e37240498e1b00b60d747378129184e0f4c5ff8d6e825304bc6e48e6f0126386c09488f5112e38ec72e87b11ce21f5c376913f07720f447148ce30b6e1f92097c05b1cde024c70d812911fe4a6447a881f1c7639743d88351025e08d473887d7227e05fc67183bb1c520f9c129841a82ff16dc18d82b104ce1a3c6b7817f188a399211ac12f06ba0bb4a0f841d0636347c1f483e7056238047148d6f0db20ef4789412f87460e847388e6719c5016e73780931c3604a447f92991c7639743d88351046a35bc1f2805b1b920ac461491c11a3d016e1f282351ade397471d8c791cde024c70d812911fe4a6447e92790f620d4449782bd08263004700805b0212347c0978e29071a1b14738412f90ba) (ReplayFast.packedGroup 6 0x2c04648c96b0e0a49aa4b6c3d507a22c143478a5091d30f8432a8af912da2c143478a5111d22c043dc81eb13af19e450e47b995f2112c012844703ee27643dc48e992da195415884c1096200944eb85d70e0a23a44b581f693af111445583e112da2c143ac82b10b02008c2e88aed06e6160c550897d020232da4b6c655056216041f085d315ea0f8457c802512da2c04425967c92db0f8445587a51612328c3dcc66b15f91956158844b088a222422284c10962112c925926a856316041f08445004a0ac44b68b050ef20f541eb89d707c225b4582877907ae29441ea8aa1088a19543dc8af892db0f84455844512da10ec57c8757156d2f3634781d314a20f44550496d92da22ac1f08b010f562bd43cf8b0919462bf4338850715d125b6222844b064622ac222875710a20dcc4b683e1004a2be4afe81f904320b4413a89b724ce411c33690a915d2129c7ea42b1856229764558445284d25b622284470eae466a2a7c44505a22f3411c42b18b02111401282b10a9e1de41ea83d712da275e94b81f892db1de41eb88ab088a25b41498a690f622974286893492db1de41eb88ab096202644b68a690f62143452e496d84b21bf22a7c2b10b020f84455896d1346275c2a7824b088a009465682752bfa18e434c88d90ffa023480e49d79732112c22381ed13b226f65c1866b184d268e4558b9919722dc44bb88ab07c2112c22389d9184e141c338894692ef112c222802503ea4d5c0f9496d915632e45b88773123b29b425884450526143404c477392ca0b8e04882e28bc30f4422285bfa26a32ac2a7c2d712c90ac62c082b10b7e17842a783d12aad153e2f08abd0ee6153c4b548d781ce11b486a454f8ca62e0c38288d70c86153a46bc44b088e16144ec8b27116319b45c84773957a194c5c18a3d03a61bf6222911a8a9f266c2228023168a153c64846538896111432945e188961114191802506e607dc225844713b22e4462a850b12c916fe01285bf0ee60dcc0fc45bf856229b42c0844b088a178432985be8bc31114aab845f031a0a4a2dfc2b1170629b43dc8abc85631604222802508921de4380876f0e820f541eb82b10d7207e42df85e115622d9453091c30b060a4c518898f031a07342a490c701ce2ce22f0c3d507ae009438086b903f211142f091c3142e073c88d45e187aa0f5c01287010d7207e41c28445068a1bf43dc8a4d238628440e7916d05f6212434a897b11aa50cc90685e08f7311140ea911a8d73112c35c45bf8e021dbc39d85810ef20f5456083d714e2009439388ab088a1ecc48e91c31162511c5208293039a061c87d85e122d90ac6380876f004a1de41eb83d50e7622ac25884450c1a1ea44978a712386511c52082930562073404c80cb22c116061f088ab1372339c2c089d30b7e1ebc3d489d713b61e0638089768b7f16044e985bf06e626c22dfc9c70b02274c67383e1098612c422284490972008c17a878112da03f43dc89d70ef21c042a4876f13822b7c3a080e707b2435c856824b0b2e16fc46b88b48f730bd42c089d319ce0f844dc88ab08961114224874f0f4621444ed83dd24e61d5c38290d701ce27023c0c5810b06274a2c0cce707c226e445580250032008c3d687b10f4e275c4e389db0ef21ee48e5873b13de0e14385870d134626ec4e089b10f0225b42c086771379339e1f089b91156130422584450892008c6738cf113a61ec43d389c713b61c848e5873b00ae0574a9f8acf214a1c344da89b1070e44d2678c3e11372339c455844b08921c7c31189c70f52276c676c0572a7e104a673c8ab098212c42ee89d70bbe1eb42ba89d299cb13043828a9899c73beca9f4cdd8302060c0c284352ab60fecac94cd3828a074245dc4b111762aa404c4cd193ae274c3d589c687c311141f08cd11176334c1e58ce307960f1c22288bb05b655ac149893499a7111466983e119a222ec0128cdd05aa0b6c18581f5052629a4508867914c133762228cd307c2334445d88ab19ba338e034893499bb22ec2608023078a0ecc1e68161088a008c4b0896512521e7c4e7896901fa0d8c4b34cdb8bf2278266cc445139d335e22289cf19ab008c07e85770205334e1b2880f19a2334c1e584450eea1c1425884c10bbe0f8445d8023076605841b9810300da24a2669c7750e060dcc1f08cd11176111401281f905260f8449a4cd1888a10dc25883e105aa026466789349947112c2238ca287c30f84a624ccf84be3a1a1f0c4c30896111c1f083cb079e0f1c16f8ccf13b20d844304ccf861655ac28583ef199e28443478a30999f11140e7916104a6295433d8a6087df28f4593867b17050f8616f83e08617112c22280250876193418581f287c30fbc1f084b1013a22ac22286bf0a1614340348ccf14b90f861b98365101e0f841fd8438999f2954225844714d230ec3d2867d13b21aac52043ef91560f34667850d07dd333e286802309820ecc0b083cd05a60f1445584b10bba308407e81030afa47d42008ccc984312c42228447139e3084090952f22da460484b80bd23350fbe4e389d708461e844ed406d87de01b2666cccd199e2ddc3cf8b70999f1e943d58ba0999b2e645ce87a116d933263858548998f112c22386af237d33160a29102839f5b040e681cf1561330691f8adc997f32f45d087a916e132f63d787a316ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5942608161096211143708b090f4a1dcc1e9830914a20274149477395ea059425887731163143492248a3a5ba2b9a3b9c4450ee62f1480e4773888a44d2370c2ed0e1a32740b284450f4e2b941c5913505da1c3464e84b1088a0f4c184809d052629c2360c1030a7618f2329c7210e76015c567463d8562059401181030e160f84455876f19aa1cec44d88e915e90eae45583e10562015c0b284450c7a2c243d28af50b9e2bb4074835d21a20e441d58ac48c7b1cec3908165098212c422584450892008ca9f8acf0e162bb42ec80e9239643440ae8391214a2b122dfc8ab0896111422487a70b7e1c2c2a485cf11361c8439d805713ed16fe1588165098212c422280230b7e1de4114809d248a09cc1e081611841174e1e0809d04510486222812121ad16fe1588165098212c422285d90b7e42e40b284c1088a008c2c091cb02ba42942e9863d153a03a4566463d871633122e9c9e701d227d22dfc44b08920d742c0872100ae54fa2c0cb4901d22b021aec44b088a112477e8ce2862f22ac15883e116020b8c2e78b4102ca130422584450892008c17683bd02c22b741c58581062e265c0728efd2a7e434218bc70d05da0594258844b088a11241ae9385062e54fca9786c0877b1c343a083bd0ee116060b2844515ba0e2c89a854f896211141e98309013a18f2175cb4102ca008c55c810301d20baa0fccb410ef20ac40b28445004a008c3b789ef0e1a2dfc55c810301d20bac1e081f914d2117e0ea90c685d7111486b81650982008c0b0812085c7059426084b1088a008c44d8b6d0e421cec02b8acf0e161c342ec810316822ae42da80e921ad0ac622f82e30a9e0ac42c083e11156112c22285bf0c9a1b343848ca70ba632cc6519735184e0bac3298c8103da29a41208add247e101c0c583828ca7141c64745d3888a22ac22f85bf08961934384854f194e1eb428689648b7f16fc22f82e30a9e0ac42c083e11156112c012844703ee276432987ad137a1ec4225844713b2174c45189d68ca716fc171802503f207dc2a785811156111432983d7125d194e225844705c616fc01281f713b2117c5c6854f1156325c65345bf88be153c158858107c222ac32986e1190216fc3d68cb31946309c37e866f16fd1bf6225844526ad16fe455845f0b020ac42a786530dc20b8c222897707a216fa370c8ab08be1604158854f0ca60b8c0f781eb13461eb42f0cb7f0d1e29a2292c2d71959117e171802508be59f4191c44b088a0c8a22fc52505c6153c455844506e624bc22f45258a4a1604171844b088a009419195fc8a4b1b8446b82b088bf009462681f885c70ac42c0852505c6555c0c8845e85c714942a782b10b0222ac17187ad0ca6329c2f0891c8ca722ac2e983d50df90b8e292854f05621604455865305c6174c37ec70d2542226a329c44503260f4431ec29314d10b8e455844517321d642c0916712c20b8c12c8a688a4b153c158858107c222ac22286530a4a18f437e8b9915721a3c3ac8a690ee6459c0e9892f19011dce2228193116230a40e9911a8dfb149432986390c7a160415888ab0a9e329c2e8871507c2112c22487ad0f4e2af45d0927315c20e1c37e877307b522c6168827a8dfb11148b381d303aa28f44978a6c8c7b22ac2a785250b020ac42e9889b0e42194c22584450892015ca9f88b10f622ae437e81d303aa18f4534892f85a232b2458cb6d116219e451648b18896111c4ec88a38cd62da244dc89b16ee1e9c5b6489b8f621ea45ce463d945a1ec451c45258a9e0ac42c088ab0a4a174c380863d0dc2104c4b58a2d0f522902370c71f0562112c22486d32a7d18f629287010b020ac42e986530c72153c45584450c7a1b8479b877107ae073a31ec7010e3e112c22284492a7e2b3c2098741125e074c8b3838715a61ea457245258ca618e4292863d07de18f4593844b088e2764458463d8562130425885790afe175a292c6530a9e0ac445584c10962149431e8cbd0bae19bc33d8ca30af22c7a31ec6530d1e16042bf863d14aa0b8c4a4463d8cf6194a292c6530dea153c45587af056216bc2c0875111ae285c51682e50ba215a45128a290e3a1444292889b114623ac3f3863d0d8d235e26084b11921194e2a782b10b0222ac22584450046111c4b6894f179a194c5c18ab114621ebc5b289d90ba215fc2b48b7b0b062ce458d8b51131e040446b4bcd888a10ec5c187ad16fd25b622584450ba625b4b2489d796ca1ec45bf496d8896112438f865316ca1ea46768b88929f153c15885af0b0222ac32a8b8315621eb43d786f916fe2d942e8856916722d4428889590a4a0b8c45181cf0fce1b1a32ac4450875153e222865508760f84225844715f2153c582894f143a27648e18c9915f9253e1f08af90a9e2c1422280570caa0ac42c0844b0892253c1eb896d2a7e073c79c494f87c2253c222865507c2153c58285810562174c57a89d71542074c8b387010ee21d045628389088a09fcbba80912779275e1f088ab0e1a555c3b88b010e7623a63d28b088a9f0f843478a510a9e2c044eb86550562160416888e9032609ea474c6550b020f848db89448a9f0f843478a5111561d6432a858111d2153c50e48e991d211148b3955703a62a82474c445179a446a32ac581004a195447495fd07c22be415884c1096225b40fc83d70f72) (q (ReplayFast.packedGroup 6 0x124421643d9888a0064223821900fa49b217fc73511561e8438c806d0dea0f642c2857f0af2262c2b68373166a2d3417f8aac87b322ac3d082e307b2144429286e7166914962ba844b088e19ec51289d90cda2cf2288cb170aea2c321ecc73511561e8438c806d089e0f6458b43ef8e3e130c26080230b061c1c567874d07f60ec4a1780ff0a510f66036844f0dea160c1b9856913022a9458882ff8a220b94322863b0d920bfa171c77b00e601b445583d90aea2bb4191857f15f2113c574407380da22ac20880730ef61e8c1ec88d70afe15d41918b2704072d142278b8280e701cc1018b9911561044171894707de19f464043ef973222ac4a3844b088e276418bc671184d0b8e10188ab0a0e329a101c32300e62e846518b910e360dcc55e82e5068a0ac45938579168a0b8c4b5856d0b0a1b345ae899b1c1e042c54b89f307d2080c8f542e3970619bc51e42b1970601b4244844f168a1c144b583ee80e722ac3d782e300e60ac465f97350d9a25ac2c042b180e60b8c0368575064615fc663854f0ad2102c3599735293e1e6436687330e8e178c2c1896b05620c5c1f585b5144a2cf44c28b310a4a2b322dac44f14622dec4c78b5115ae14961a68201021611b417386b0856328845868b1b13022c445648b1f069a080437b810b0e3a144417383e70c5501ce171806d0a4a01cc2ba82b10b6a15fc191854e8b6b01b4a4f857f064616d45108b1b0d5624aa2dac6ab0b6a113c2e9ca310b7f19d45bd45b5992a2cf2158c06d2a9215fc2a782b10d9a25aa2a7cb2d1712113c5a4407391561ebc036844b088e32fc544807307d22d3438e854f2a920dcc4b589d916ca2ab43828b6905ca0d1459a8203089e2c5c2c2898b021653aa2a7c8ab0b0232fa292c2e311561ebc2928cbf151227f42a785818b020c8c5b24581945a328c3378b688a9f0fa445587af00da112c223954906e625ac4ec8b65155a1c145b482e5068a2cd438d8203089e2c5c2c2898b285204248f6452585c615fc292850d129114962ba806d0a1a2534227845f864625621f0ca61089e29621d5ca8d089e2a0a18bca01089e27d20bfc34f0896111c0bf8c1d03fe25744ec893085d7112c2238ca485c722ac3d682e311550ac62068a5e83f3113c5b24121888a1124389854880db22ac22283e1056205940fc812105d6117c03683ab07b20c5c5d0875721ae15d42c04317915601b429284450562117c17587a3157a153c18b899a8a9f07e4455812100da0f842c183d88a4b0ac40b281f900da117c1d582eb07c222ac2228b0515421d5c86b80e301d225f42be8aec87b332fc5848b050f422bd2036c45f05d607e438f82b102ca1304258844b088a009422480230e0201b402b8acf2a7e1d040b083d9013a49148e1832305ae52ea1c8cb09158a2a844be8af10722038c2f2944087b30f640b3903d02d2402a1ecd0d1215a05b47fd406d83f21c0422f82eb056205941f084c30962111425c87790ede2b7c3a083d900da49141398c2088bf0bac0fc82b102ca008cac78102824304840fc870106bb1b4c64e412183f20ac40b284c109620d742be85df14ba0ac40b282eb004607e41ae857d020612c426085df088a2af45a280e921ae16d45b888e902410d761ae82b102ca07e452e83ab898212c42ee85750bbd0d76158816505d6008c07e844513362af418bc0e321710bae1b981f99156153c22f81f905c7329c286896083f3153c15881f908be2b741c583ab00460594260816111561114171835d2396281c0a28f05193a0c5c38682ea88bf153c1d5852508be16fc176870d193914962a788ab0f5a0eac01182b102ca13040fc816107c2329c6518525184e19ac5c186fd19ad153e1d580230562059426081f902c20f84455844b088a2c042a78b0510aa328c3a887570f56309c57a891d13da10342fc87970d9a193464c454f87c22c041d58057193a1c2457c86790cd626da22fc2b102ca008c37086c08757008c1588165098207e40b083e11156111444d845f16022c243cf8b050a4a153c1d5863d00d90eae1f0845f0a9e2a8458088ab16121e7c582889b0562059401185cf02060eaa2a7c8ab07c2226c22f852516022c243cf8b050dc21dca292c2b102ca12c4458445f91560f8444d88d708be188c292863d0b7d149645580230562059426081f902c2111429286e100d9117e45588d707c2226c01182b102ca13040fc81610962111456e838b00ae0d7418b82eb07a6153c4a742eb82ca111422482eb0e1633542a443178562059422584450892008c18b85cf2a7e2ae40818b4101d23bf21aec2b102ca11140118779062e173c55c8103168203a486841f9856205941f088ab088a008c2e9889b08be235c3a083bd1df2040c2df8b41157203a41ce81f906ba434222fc8ab07c2174c44d82b102ca11140118b0116121e7c5828741077a3be4550810315da0eac074877913de0f043dc8af908be294244dc89b1165174e1f088ab08961124939892f0ba6329c5808ca91609174e1588165098212c42228023077a1c2c08185d90ba61de24a7c09d00d924be158816511d2472248ecac5028a0dd4431882102f523a6260802302c2336c0ae48d799661eb43d38ba08a4b05942588445013a49141e985248ee7008c158816509820ef40b08cd88dc30ef415883e111560bb43868c9d0046) (ReplayFast.packedGroup 6 0x111c4b2801f0d6e19844ae8075126219bc22f8b288d83178c2f2868312a119a637986b08a23144451e46578bd224b2315d4f90ea652822dac44b08920bb4b73407592ca007c31480748b470caca6b4075896212e428784a70b4601d42da801f0f3a112c22389d912ba251449283610fa61f0c11e865712c225a410383570e521cd433489388b4712c425c850f003e16d426080250032008c25389990b4615e43de856d12de180419d8207245606ec4b48953129a10bc49645a38cae112c22389d90b6a08e40e585a312ba24f44b081ef0cd625622d1c01f0f3a0d143638f8511ea18aa03ac4b10972143c2da83670b0a01d432b82392492072c19d814101c21b042bd801f0f3a009400c802312a625342d1896106a252822d1c8f311ea497447d85a28d83007c3ce89610d6224f402389448d630d2ca5994de8d071124223811d823a1572334c90f0bed195e22584450dd61bb437a864d16fd18f61ab87288c770d5c1a78b008c571ca44b0461f8df21bb455c43218642230430845f982e6327c58f8677171917de34e94388bbf01cc2248447023a157430f95cc80e701cc00f8b048213007c0848ba08b6b259435e801e8b4715ec2b7894d12a216cc13b94c3125a0384b4645818bce2d82292c39f071a2a7220dc3e7071a106a288ca17073e287225ac4c51411120e205978286431e84190447d81762c1a236c24f2c7510ce37f89cc885b11242d142cb85962262123c43f048d108e247974487f702ec7d743ef87463762171c59b05c50e5e3d0839687cb13c4551409387ae024a1ecc36508f90f2e30b96ac878f133c9c042c385865cb20eec7cf03b904be380812e876b128c8ca43b189e2120a1bac4012c4d007e3a7801e86b3126cb9343498062595a1a3c04f15d50c5e25a93b085c7133caec41f384da5b820e6c43f2c31007e0e688ab003e0b8c0f982df068d07ce0128317039a22ac00f82e3199a0f944b3835903e60ca4200978306ea1aac1a48a3914d22a4c55c82ab13bd0dd6455801f05c633340e6840112ce0ca4bc1831707ca112c22393af0cd20bd41a4c7ab145a19cc5b44347804a006401189610f56254a18bc1cd1156007c1718ccd08021304258802305aa551c211843312ce10dc66885dd11760d8c1d980fd05ff058410742f595ba311453442e38a0e007c0e681091156112c22382e307ca27645ce8c890ce22e52171c01f05c6328c17a8a3914420bee3388a3485eb328c4c48ca30cfa19d45c642e3803e04244558b9d191219f452041f5856201b200fc1f50afe007a0e7c1cf1462285c0ea8a10803f07d42ba81cd021201b422382f505fe007c2a78b491582552432b85690b0629045ca8b61133e0d1c17142f5839a07d43ba86cd0c3a1f12158c9591292113c4a641f983f22cd20fac1cd02121304258802305f607d417a82b116ee007c2c28579133e175c5a4810101ce16cc85e42b186ca259c20087750d9a0ac20fac1cd06ca0c8c0848375062e07d4084834886eb0f941a4c37315810c5e1b98a1683eb08640e684b1004a259c16a82df03ea026442f893485f70734084877509120c8c1b2806d0d9a1c142a7840112ce0ac635d8794839b01cc17d82b1062e073217dc073160222ac0848b090f562bd428382fb128d0d0e0d081d0862f0dcc03988ab02122c2418b87111946326461343178e420bb45678b011946309c64c84452a8a07bc3398c8085f7328c18b42b186462be4036857d15da113c2c28ae8839b2a841918af900da25f40e68aed089e2ba42b68af10c8a1a0a0e6c32315f21c142bc896b15d2068e33d8a1c82f7111422487050a9105160f6843a821301cc455877b056233341a4879f16020424455879f073205141fd8ab9004a008c21b843907660ed41b0836314d2274c51c81f3132e03f40e68afe828b22ac3cf8ab90e6a1c64260844b003212e4011844715ba0fcc1cc843702f60f2c4e98161034628e41b089d90d6a050c21c8b8d15260ffc34e8a0701720514880828520dd068e40f8393068e0bec54981ff034610e41ff8cd3140d068e172832706c6265c0719587109201bc0d1898685f70d1c1c982e507fa331c0a18b8d06c608044cb80e32b0e21244bd898706ea068e0858a070bee2d620bdc8ab0f3e2b741cc881f15720e4c1f986f905ca1cd438c8449088e29a40d18a9307fa331c0a18b8d06520d0c1b0836302f60a7c51c899710921a6c10089110f0a261c2f1810b0aba2d620d1c8ab0f3e322c534417b86860d8417d81cd14710426158807311560d243cf8b010ef6015c666802503462b7408483c7285e10dc1ec82d505be0b6c3888a69117607d4bc8410986b2068c455879f15ba130401189d302c20e6421c881f07fe011c5038997021205ea1ccc2df12c1068e1ac83fb076210d20bdc73507320dd40a281a310c617b44108b5902f616e42af8b4087b3130c260833907f61f7a1a4c34907b20d245c882b117fd0f660398b0509860d8416d8860869301cc582844b088e19944b283350652214a17fc57505da0fba171c05d08da10b2158c2e3056216142bf8579133615b45b88373168a2d7455e85e50216039c1a488c7102622b2158c32305c60ac459342e38646015c171877b11561e8417f8b650aea0fbc2c18323156215fc2ba8023020215d459c898f01ce0d2458d806d0ad22d441ec8c9f08da))) (q (ReplayFast.packedGroup 6 0x107443892b10c7a1bbc3268b1a85db2c5c59687a911561304225844909720bb458685650c022c442f2913b1e4e1d8a176c3510f52528447f929928410bae58b8b2d05862c8c1a887a900ae130422484b9088e0b1c1698b0d294223cc92e82eb1cce2a941c38ac90786181c4f8894311b62c42175c385098212c401280190046146c2ec839d07162a94564870d07410b4e1c280250032008c37081bd0a360e7455242c7889600942248019004616443858b4f0dd21d04564838707162a94327851a85871ea445580250032008c3e38b2705620e141d183a5073e0e3452a851b154a2b2429480fb161a10bc61189f085631ea445587c7164e08ac48c92991226225c39a91cf161a508c1a7857d130108aea6e83970bc617944f886831621011e0cd804704560ac420087bb23ea015c64e870b0e021642158c04703362c5c59687cd11561e940978b228457011c03a82c705a629fc52a889f04822b22023cb27003e1f0c593801f0336011c51082b104562c7a158c2b1164e007c3e98b2d162e2c442f28b270e6a007c3ce8b2306aa331c0988a7f11e60fdcb4942b1964e2cb439a801f0f3a2c5c1588b1f0fa62c8c1aa8cc7026229fc47983f712221e0c1cb85e30d0627c2158cb27003e08ae3e98c8e808f2c9c5968735003e1e740cd8b1704320d8402b87d305d62c8c376822b008e23cc48885f7072e29fc72289f0808f537c31e8aa513020454023422b96461bb400f879d162217941158915256222a409894df0c7a0c740b98aa513025204aaf80f9161908ae39a801f0f3a01d42fb822b29c229fc4f8869b058508ae1fc85ed2ae107d65918a210cf22c6a0cdc50d00e905fe1518b4080eb066c0bf822b03ea253402b80750e1632741db819b06a622aa115c575056107d61db819b115607d4191822a83eb05fc283851d033607d2151cb23089e2dfa115c22b00ea1c241ba41d59302113c4c7419b82fe1f2c03a417f8336251401280190046254c0bf807507321ec4373417f82fe01d418f85d5129a112c22488ab0ece1d840ea893d068a0bb41c3894105de0f0c93986e9125a25a4392871f12a20a8c4b042ed80ea05fc3b087670ed60bb218fc17f00ea130425889290bb21c2c19788ab0ed61d840ea893d073a0bb602b832485cb191c88b42a7873629320eac07502fe1d843b3876b0896112417686e9065a24cc0ea853b04ef1c7c85741d5898212c4733831e82ff01d425881d5013249141eb819b0982009422480190972008c223894512a6109c0ee89610f3a1edc38b82a7127a194c17294df0e820f0c42e88f318a224b4303893924ba253413b817f12a224942b78942854f075403a84b1248a02640ee87b712d2066c4a283d7084e25843ce8025004600644a9870d1cce193c3bb8925129a1ccc25f82a683ab01d40ea86b10e020cbc3e388aa8d630094011801912a6066c4a289610f621af4455465795f21ea45c44653804a0064011895312c225a44a08657127a33bca6f464f81f61ad225fc3ed11e6244432b878283bb0f5c3bc41d583aa0774197c39912a9077645581dd00ea1f1c4b041dd83aa077403a832f1156015c25f81650e9e112c22284490ec63c3c78d8ebf04a200d452944bf87fa09f449a43fd87924064136912687930944132901a865f1c9c19741d580ea1c040ea896112aa22ac0cd87b1128907560ee81d500ea1c3449e41d580ea1da40ce870112c2038403a87690f3a1c24375819b29be1ac41a588f503963e14140857303aa29841cd8af883ab075449a43b783362512197c19b00ea194c44d41dd83ba015c01280230032254c1978399115601d4260844b089212e43b18c9d14f625a432b8f268733066c4a280750f520dd63298968865f066c4a280750ed21c0445587b112c1077603a84c100464d540ee4325804a008c00c895300ea1304225844909723274374896914f6195c89d41dd8efe24a20cdc07506ea2534385819b125207742589245064a0edc1e68941126a1b04197843907fa090449c432f879a0f241b0956b097d0c962258449086e0e641fa86e9064a0cba1fac32d067210c20eec0750f9a07721ccc4c100461d043b081610efd077603a80570de61c2c64e8969073212e416d82d500ae01d4379870b193a0774455819b0896009422480230f4a258438f83230afa158ca2386e90c9e50340e780fd124a195c49e892901c643321ccc1dd12a90d5e3808c9c83bb066c03a844508921bcc2e7870b0a9233541e48778833701d40ee895507ea1d4438d871100ea0f3c379891f0e16175435a819b07321f243a9896101c2249449e8941126a0d5c1c787be8ea701d41e7955c87331c2c35a83cf098222ac21b8cdd0f4a0d941cc475180ea0dd44a686e181ee1b8238dc075079e1f3455443f580ea0f3c1ba89690f761cec1fa894c8e2301d43e688ba8de70dd44a646e18e161ad2369c70b19391ad622284490baa15221bac6b500ea1b4c37083748dcf1c044b046e180ea1cec39082190896112402b86ab0dd225743808b288da725a403a844b088a222428e86c10da6255415889610d6a19e44ac42b180da0c8c2bf82b08da722ac03a87a5025e2582360c7cd00e9195e36086568d6b24c435a807505b61f3435f46b5926201d4225844713b21f3435a46c987fe0444681432f865e10c222fc5e30bca1a0c5aa40758896) (q (ReplayFast.packedGroup 6 0x514225844703361e7400f80750982112401186fd0876193492581cb0d9a14343eb85910b0e0d8c0388115249205045c7820701c2040c11a82f50cd2292453a82411539066e098801f021205fe38486b882e7173c313810882c7010c9714131808e112c2238ca102e617e464f89d90cee28e2090c12116ee16045064121824227f42f289f8824317a42f68b4c821b07544c240f989820ab200fc04700ae03e43e1801f0456328c1638b910ce22e6207cc057008e03e43e080730da60b1c0fa817e81f30c940cd80f9073e0e340868ab905622b72086c04703360c9407c839f071a0e8c0de805705da22ac3db844b088e04342928a4902c629d4157851113b20d4a086c04703ea1c8422285b50e8e55140f88a4c81f3066c0238057064a0bb445587b7037a03e430f810d03a60d4409889c7155a0484a41970509823e1436385730c8e03845b282ad8e1e2a62090c35129be1e2447a8f85024104c61928047037a066c07c810d03a60d4402b82ed026223f446282ad063e26c2156c04700ae0c9417681bd033603e408681d306a204c447a8f85098222ac3db861f0d8e15cc07082ad0b6e16cc4e0831d15310ab60e5813111ea225c30f88ab0f6e015c390844b088a11243af87330dd20a8c28e843b0e29074e02b82ed00ea274c55c834503a6507c20e8a0707d20b2c54941d3868a21c4426843302430a8c363410d833603e430f804700ae0c9417681bd05521c84225844902420ab455c834503a62b74939870f16fe043420e8871109a191c363410d880e1d1c19283eb021a281a0e9c07507ce1cdc1698b7f0616074c3f2868f0c8e16bc53486c7012221244bd96f313d5074e03a890b121a213494c86c7069a072c0e989972a5a28e2185c34501c203dc3f089971f0a21bc1a642d387ce015c225844508921c3c374954503961b1c7c287e710de24341a687e5132e16bc07b8548855b066c07c861f008e015c19282ed06a21ca4090819b01f2187c0238057064a0bb4390844b088a112447a88ff1f0a225c94c831b0e1e49cc37487332a8a1d7c0e585af0d8e152454e80f707ce0d344bc42a3a7ae48f493d4121833603e430f804700ae0c9417688ab0f6e112c2248121089e0b4c38a81f9054646f493985b302622e1415642d3864a066c07c804700ae0bb4169890b109a4ac4185832f0d8d0c2e5568ab906a204c2169c04700ae0c94176819b01f2048465182d311561edc30f87e5065e0c2c55c83538ce22ad2185c4b10982175c3638f8511ea011c03a8447091612448cb8fdd29be164456e8071077e0c2a169c5b305a62db2197c1cb0ca904860238b41194619c459e40f98336011c02b832505da06f437e80f902420aa403a825307c20f44a6342ad959a113c56b412191561c8422584490e2603ec93986e902421ccc3c587870b5e0ab41a886f0855b03ec09085af0e260aa40128add16fe0f9c37a875f121a4a641a6899712c64f7c1e895fd14d22c3c1568a9281f31bf40cd804700ae0c9417688ab0f6e130425885dd065e2db44e982b115ba0a8c5bf85b707ce2d0437a87e501f224344cb9299069b18ec20e432f808e1bf40fa40f981f204820cdc04700ae0c9417688ab0f6e066c5cc4325864a011a0dec047037a0c965808ca30ce22bf20b1c0750e8e48fcab782cb02c50c7638781f48637011c0fac67d03e90bb66538c9d0da61c244eb844f166a1ec45a041bd808e06f45b68ca305a719c45b442c78e1232720dec057037a329c3d88c9d0e161c240bf41bd91561edc0de834d06a218ec1a28a391732265c55c82b115ba1cdc1c6831b10de225c8e78b4127be07ac0f785e085631c8422584490e8e49cc2da871302fd06f645587b7037a0c6c8e08421070a0fa41f382b1152e278c53c83a50e8e0dfc4d642b1808e22ac3db81bd063610841f382b1026223f446291c100ea28ec163932113d2177c581858e858f178c30942b1870a33020dec1bd008d08ae0238ca103eb328c2fc41bd90e24ac40988ca3171a01d42238675091628e416e912a826322ac3db8131033719c46518b90808f066c58b804715d206f41158b230f620d4445581f50f6e2c9c1588871256204c2158c0250032008c20d831b23822b241c283a513e21d1c1bf851a83eb2ba458b822b16461ec445587d7165a0fb458b8b230f6222ac1a8805700ea112c2228449084221c495894a1161a1c2c15882c70e4a1d8c89382dd0c9a07d2163c86d122221c49588b23162217942f8872885630b4c163422b95d20bac59687a907da0ac445583850f8e2c9c11583a3073e246452a8aa52532107c510834d08410bae02b82ea837b015c023819b058606f4175c7bd06ae01ca0dec19b008e0b0c5748b1716461ec41a888ab0f6e2c9c176831d026223fc94c82eb13e2507c1c2839f037a2a92175c19b162e011c57482c316461ec445587b7164e0bb418e8351026223f446280250032008c175851b063f16dc30a42eb822201d407b94d514420abc175431d96462c9c5748351162e1ec458685b3294223f44628b170892111c30885e329990bb62c88ae9162e2c8c3d888ab0f6e2c9c225844905da0e7c1c68aa515921c4c93942ed962e2c8c57487b111561edc59380752832249c4f882eb859629fa161c05715d22c5c2258445165a1ea41f688ab05862c8c3eb835105d60bb44c085910e16) (ReplayFast.packedGroup 6 0x5fe014802f203905ee34c81d7073e0ae20b9c287043a09343ff415da5da1192098c0850b56482a096d0312a264b2c1da91bb0aca5d42091c18f281602042d0811b803203649bc815d256a06ec4e8811102364d1c18980fc82431e8c3d38c68821b1b744d24109879a09f207cc0191f365d3c3cb409d8062059c0474093836e17ea03ec93f03a101d627384cd092a1204b8b847e80e7126ca60406d844608848b2402587a214a2011c1030af603f200cc2170031007e13488f08033007c036844b088a111c35b86bd0cc2006403982190bf2051461d802304a63212011c445003e01b400c844b088e1adc3308073043217e421d81cb028a30ec92586fd02fe1e745c88b8d156a2cf41a583a90c5500662258447003e01b435b866100ea14343e982eb06460b0c00c867b0b7d006603a850d003e01b43e982eb05860c8c35e86b70032009403e866d190a008c518838504ca107c530407d803e01b43e384c309821f4c17580570e3e00640128707159e1d3403e83230896111c35b8661146a2dec3478a650772107a011c01f00da1f1c26184c10fa60bac02b871f0e0e2b3c3a680750a1a0b0c19186bd0d6e12c4222866d18ca0eec1dc809d00d2298200cc01f00da1f4c19180750a1a0bac161802300fa1c7c02b839f00321cac567407d803e01b419187c70896111c35b866118aa2e42012c0750a1a007c03687d305d60b0c191844b088e1adc3308ab10cda2ad200cc01f00da1f4c19180750a1a0bac1618023068a0062011c9b70cda2be200cc6f9003e01b43e982eb0896111c35b866100ea14341618323021a1cd43e384c309821d3435e879d004a0064011807d0cda32146328b6515f204c44dd8253077e298203ec01f00da1f4c175844b088e1adc33080750a1a0b0c191810d16d226dc5bd94970c861b1a039c07300fa19f46478b8c80fb0bec51c4073803e01b43ce844714422c8c6478679163e2c6c6638ca32a1e29fc596869b07ee05fc37e8b27154a50ac602891480e3064c5af40478e4a1b0a00fc093021201cc225844701f21f44090812d0af2011c35b86611802007c516867516d1007e03e80710126130c260810901f20bac02b871f025a1c14567874d0246007c1dd8528824704b403e807101f6007e090801f0896111c049810900e603e409685790d6e198402385d3004a048400f81f72ed501c602b80f90e3e04b43828acf0e6601c4049810900e61f441758ce51372276c2b180e1069e270c08585e50c6901f607c812d024201c40918093021201cc3e884c10962006422381650b6e17742bc804700fa12442458fdc82630e9436d412d8126042403980f90fa2130425885d7003e01d422584470a161adc023866102590486049810900e603e43e8801f098212c4225844713b204842eb8217008e04b60fc812d003e024c0238203088e122c64a85b3229504b600f8b3d089e2dea090c44b088e27640388093021201cc07c87d105d6007c2bc8563008e122c086812117222bf45b4863116a90486023848b00e2024c084807301f21f4400f8c550cda2d9457c863116a104365c4866d172901c6049810900e603e400f80750896111c28586b7008e1984038857d131e19b44c94071826204b422584470126042403986b70cc201d428580470d7a03e43e882eb003e130425c854f021a01c44b78571040e18041d5848b1fc23f7c34e81f5024104c603a850b0922011a096c44b088e024c08480730d6e198403a850b008e03e4096857d12e619d44c9412d8896111c049810900e61adc33080750a16011c00f85d3089e19ec512401f80ea142c049810900e6112c222801f0e561932084c10905be01d2084c10907b203e2084c0930212085c3e9801e8127024c07cc0750a16007a049c12f03361f1c455809303aa1c7c03a844b0892015c285850d23860c8ca9f804701f215f42b1817b01c204b45c4867b148104b638c813115a62bd45a6898b145a0b9c1f9805d069e042c096880b130e07fc1008a89198e2da2098c6570f52068a07cc0f9008d024e3e38779115605cc20981d50e9e01d426084b10c46085c8e18323008e08ac32b84510126073c05f81310bb215f42b184c10046058425c8601036a048489d81bd072226e2098c5d50261073e01281f7039e457c52740938ef2085c26080250a521ab40498bd8839f00940fb827d039e074c815422b842e011c19191c3145a19ec5b2417382e61f1c40741f588be2da20b9c075018a104c0ea802306560c9c1af836b0e5e1de411581730baa03f40fa8d0305ae158c0e987e88457104c3bc87d9042e1f8c1918130842f142c03a41d585de1d040ea41f58982112425c8023088e058468186070aba048489d81d102d242fa0eac71f0e022b3a0e9c389158a0a9c54e41bd837a26c41c58a9c837b0e741c389b483371c043da835c81f307e407c89c48127007c0cd83230125066e1eb85d5084d024e00f870100ae32740498131821222ac02380750a9e07e43d489c5079e531207cc7a90a9d007e2258445026203e4444801e81f301d422282d705ba10ec37e956a803f015c0cd8131003e01d4260844b088a009422480190046111c0de850d0d6e1f5c326843b2496198437e86cb2ad616442c38363022a2e3c1ff95f715960d0408183b3042e02b42248023088e1f5436480f90c1653320dec4450262)))) (q (q (ReplayFast.packedGroup 6 0x67c9b546c1a76a0eca04ac081030254e404a84b3023516a603e944e89ab0dc412e84a889a747842564497910a5142192c55701490bb626982ec83670c940d943cb84b2097488c439da5ea029a098c4d509e2125c1ce88e1146e04c2192c1890b4216a426b84ef0aae185c7f7925914f64ecc18b41b389ae020427785570b360c941e586ad04aa2794206878f03660cecb7446b9805a00ac86346b5805a00ac86546b182ce4a2a356c6172a4d1a7619d95e28d070b6c09044ad868626520b8c17103a111be36790aa8717266458741cd919e497a002c43f0b2e12b440c81cd11ba221432d889108de1a7c002854b0ef60e2a325c1751f2504c6963864b026119b63a4866c87b30df43a483d88cf70b640ce8bc8873b125c1ce43518eae0d4233cc49711de2384972805526390bee2d382fa89e713cc028855b0aae0eca33bd3ff22d519b63a582548cc31d7432395fb27ad195ea2a93d68cab087c32195ac8ca7087c32180372d05193e07880268c6b09ac31a44ff84ce13fa212cb8b2125022e133842501150be691e962e83af099417c821f0c86075a31fc64325e512fe32184be8c7b1d5c983463ba9da4b1231bc48b2b7918d632380b08c6349841ee462d99921c2cb3b462b8c821442212c4250ff5189621f85728bbf0a3c2728251045646e440085de8c3f122c9dd4613830e449a006c25d0019184691481d08757012c1d5460b90ae21da303c93728a502c60589492884b22fc21245f9ab163d5a2fbc26727f517c6046901d178a44d22f6c5990342146a2f0c4e301db19049f08285000f03b446780072bf1177e00092008af716442bd858e8bab515c43e93268a3310f428c92d2894b122c25245d3891659b22dfc4e30b2a4b622dacadb11111606a3881d08af7144c08f45738a3248ba2a7c54f1535159e3208bec82f709940bd454fa44a17ac9e341f989c24f140fc4243850a090a260c63909810e9626a8a15265e48cc95f975303da0e922a4c1c1050a4b5a210c4e3172d008601084208a87190c320916e8a6718b4975452984ce087c8eb41d7ac5e20bc0eb44578c4a5a9a212c28f09ca109422b866f0d41149610c95fc8a374f1c28cc8070371144601a82672b5e4cda234c77724a2192c23444cb8c86130e10f80332ec913060169764897f087cbb244b98aea15fca6c44b1850e09441158aa68933096cb484487a9a21e4c3a2825488db20ec236447f85224d04a8a86a287b30f64929808504a90e8613283a0889f137452b407d810e01f21a5c34b0f7d0cc6198844e878713cc1e1445f8a765962120c08109a2098435b84f9017e1acc12080b686b3139c1ac445184a6272a167c43d25dd043e167810e854b1834152444f86762392169c08505a5112e27293a888930cb419e823c888f396471a87a700b5111620b8db70f4a36ea219c1eb01d510bea5580fc884f37846d987a31bbd108628c811e87cf0f9c620411f823e157220fca232289106e27883b107f328dc1fc4413985e31743d38c6088132e4cb4593050f6231aa203cbc917821ebc5dd43ff8df62f221fdc4052b8d0fe69af93cd06810bf617e82c687ef2eec5e387a717950fce09080eb227d04869ca81212e2a30c21f8cbf310ca2fc21f7c40d01f10fae01a8b9e87d3312c6278c8d1a0d0f9e61f879f18850f865138e1f1d021e8c71f438f871e3874715438f871e0e7c1c98e20871f38441c68e1481d73064075838d073e305a127c24f1b5a0fbc70c838f1c45093e2088e131b5902465f180911925002e127800a87b31d2c1be43c380a25c4c2b38486876f0edc6ad43bb881a505a1dbcd790f4635ea1d9c83901650ebe94190208757127c95343a980965d221d2c49926064afc1d891f6840b081411b43a38dbe1b342a44353aee60952165c08501b2009a079c1c701060d1cb2781f7059603bc079835287431d641d7439d8a5e118a1c0c1c707010e6eb97922a85db15141768b2487331d6c31f8690872f53ec3f58b66871341641c4904a872310346cf438ba8d2067c3024389a5063e0a1c0c6890c6d0dfe34489f686eb1a24521435d80563e7c453880286af0fec7c543558c863efa1a9d63527d90cbe27a832e86a31d7489f434d90a2469a0eac17103a90d1627b96de865f16943458254864b0cfc19c81b315010c8e368853929990c7e23a954b0d3d0c768038a951fed0c6e063924480e3135c03843138b3613dc12a430b867e0ce40d9963085f7060417ac0d9256a0ac2177c16903a1006600c884e85db0064568417d803205f2175c01907e1043e00c810e8413006410442e780324bea16bc0190811084600c8210823f006408f42d380324fa2102c01904090b2e00c8d48858f006439f42c380325052158c01926ed0abe00c93e2855b00649b042a7803247f2130c01913f5078e00c81e284ab006426540278032009a0b7c16f03a1090e1318260848310342fe80f8846b4cb40e8422b8fea20dc404421784aa4b420a8c25503e9002e14283710b3206849a58801102e20dc0058150840759042ee41d9801e5b3c0ec42018a4616f2005c00b048505ee321821f02f507fe3a58380801b0034ae841f991ba5682033c019246e134c27c808308ca118c32480670a8614ca0fad555219107562cb8371107a091a0e9c2732931073e0b4814a837b00b43f641a384aa43220cdc1792269) (q (ReplayFast.packedGroup 6 0x23242618fca82f73ef432a8fc0828f04cc1aa8087013e1f3c901413386aa05a40bd95130cb204cc0e186bb2e5632c4894808f0ff6282c42287dd2172450cbab911b03ae087c90e82b90d02051c34c41c3aa26027c26786bb2e564f0435283790f8105ee0b483550d7640c42a595130d3619049e0817b0c2242d48598eef1de642fc85e908d09fe18ac10f852909c6165428f85210fe61d5c3aa85b32442070c44988b90bde0a2c9ea4611899e188c3528379216618d4a0981650fe6184485f417ba7821904a8986590fd6209c13588c928261fec5058845105a1f74896817b0c56087c91082b90d02051e1458146904f447ca2691208cab148c27f435582d219544138f991f7e00dc35d83551f8d209e0b486550d763eacad28fac8cab509480e94250caa50947f9465588761aec32a93c12032408c80b82630c824084291867f0fc51956a89809f099e1adc9e086230d4a1aac1bc81b5202e408c32083431a42349480c90270f421ea432a41698d7605a44138fb12b763eb2356c49b0a56004c26786ad0b360982413c1690d76209c89493c10841209e0b486bb2b76209c41090b4904f42d489687ebaa26133c352837902ce4a320b4c6bb105e05a47d88fad104e3e4a2f0c6410cfd0b0e97284bb2a9905a635d882f05863e647e38fd51d563deca2f86b706b23f3c1298fdb1f4e05a41d042c38d7620bc2f0843d09361fac97286a505863ed23f5cfb5093613c451b945f06b21fac7db82530a6b14d40e847eb9f2e3f3489387eb1f49178624d8f7f1eee133c2f08f810a56166c356801304c120be4179425203920be9e09425203250942f09022904f094cb6148218c824d321aac355043e0aea1d0c371103e219c1d041ffac1a07fc12a42c38102135c161481f850a596a3c4c75d0f11204e55d8ae68db31d5c36c4535850a14d2405c2231015203636896768c7f067c24c40638c7e2344031463f84c618fa405c2532a6d20263ab88b68fff097c52747ed84be1d5c52747eb86e2166412e84e301a605a44ea88591036003ca8347e9899e0b0a15dc26303820aec73093c28fcf447c8a5882722591f9641a8e6c8fc71adc81347e1a032153481146739cda39a43398d6c8fbf44b45fc914a8fb306f488b47d5a25a5db47da47d38eae409a3e8cfb709c62e5c7d647cf8d76033a358c6b121851f0e04285a104a9108621091448f83074485c9145083e2422329c7c1225106160c286528f832fe48a047ada4fe44a224ec49d26011b6e32986da87930aa41e446db886e2f7430d465f89d606b428187ac8ca7133c27586da8a6b138c2cc8bd327e106ee28e9392830b13ac2d096f7030a06ec3e143c984fa0f245fd43bd8446094c32f4379810a5da2158c2530ca506ee30c8a7a81b7133c0c880db2a7e1d4a0c2c4cf09d602142d0818501b22a549bd92b5056206ec1bc9387067e14d43e081052b6a189c1de47cd88762f5a3e4c25d0eb2587a3e1c619099e13ac04287c28f8f190c12c962088d30b1c23447c5805a00ac7fa47938eba1d5c3c942fb89ea0bea3e1c32f0f83168404285352e451efe3b191408f7b42ec85c96b12165057e85a912b02be445a3ddd1d307391ee68a0911d2176198489b46eb81923f2a2a7c8950a9d116e0c78fea873b13a4375400389ca0a4422d825f000600041ce467d975a143463d46718cfa01fc5f7857d0ce22fc23dbd2c728351eb62d392412ac11e4e9f3913e8e331c647d941a3aeae068a3c7c265107d1e2eae0875d2cf11e26321802d044220c23c3d77922fd1d4627487508a9f13942a7465584c6195208dc18102351e1624592c0874f0e9c406447f89ca11fa24cc16d09310d66b7d83588e53122c39446b989ba5792198c02f0d71008619483308037006c010411b810a046a079c6d701e50896272822486b3135c1ac4573887e15cc2c987408f070b1c3b7474593061e4c3a285d68117022c896477faa0a4a8a060c65b01811dce131867e8a67133427384952726143c232853315a9076601684e50c86088434b81d925b91dae0cf8a9506851da6132922c8ecf1dec0cf953a88a7190450f887908a61a423b1c28f245e1d869cb97388ebf264490880012e36233a229c4530e9e5a523a9c61911391d4630c83c705d622723a6cfb111da446a3a5c2652d011d261478fb1229244d49698cad04ca4fe22e8d4d90ba24b5239ac7350c051d061478043245e4acc401877b110e52a4300473f8c8e09a4911467d8912086433e867500fe15f463147379f5e517c7d544ef89de166c12a41a3a17241dc88d81a322691cd665786008e670a3c95c47298c825b1a392c9a122d91c6e4d0911a8e331c6c24787188e371a6c32d8719134221cc239471989ba3eac1128f868e2f562c768451b868607442cc851a8df3135c37c4715a24e1d6489946f98b421be2330c2690a461982388cac3227d1bf6323863a8df751ec81446f98312177237ac6912c561162176c19105d91bce5cb912c8de34f048514217905e26a20d1c1a3042d09361269172834739840d146efa112093610f824c8a9f47842a74007850a001cadf46ed80ba2e8a375c5a704a909360e0824d2e0d1a1611186848dcf304460a866b18251a1601586848dc325fc3208223007a581c46646db8b42061417a41719f6a05c47d746d385224d2a364c16d03a11b1e43b92c48d87) (ReplayFast.packedGroup 6 0x279457141a7894e04ec29d86232c8e26341b9801b020106165bc8fc882e344ac0b4d76d1f6505868a58b4322a104962478fb0824700d499b85a881ff064422f887b2a7d02f62479044812b190462f401d803a029404f80bd012a03fca048161124644a47d88223023644a489a8265072a074435b83a12291046e26889b30486446a04ac0bd003a03fc0928095228a44a40e8801d001644d204ac0a5013e048c04a80c90235049626880a5013e06344d98feb1676092c092841f1f624514894911b007e138c14292f6824b02940c68feb013e048c08dcfb1085a451207fc01d203902f600e80a512ae407200ec11b0d76007405e80ff2eda1f6207fc4d1014a02f44d986b72eda00bc89391330c8212443e440bd824a0294a0480ff017a10ec320823904f2094c698821f1f55049605289232812027c0b080ff017a05c409240bd814a502404084d1065e06347d681691f5602f47d941698a6213d424d855709024b9451b8057002a19743748541061a040a0b0c61d09a214c427a818101b2169c15382fb16764fd40b08a7b15f60ee42a08b5a81ff134449184f505a626cca048171024a05a40e88faf06e203fa0b4cfa927c23f4c129881f119d04967e58fa5224e09741b886410b2e1d7422840ff8eba049200ec6bb01fe00720b1c61d09ea05a207fd76d2031007608d86bb01fe02940b1843b0c8200747b993c10d6e4064810901f204e405c3ab82630ba5007600e861d09ea038404f859b0a76133c5ab82e30d6e07fc19782610ee21b6c37d82811b521c043868db51b42376c6f48de5070e0d2a0b1c11b0d7603fc05281851ee64f0480c902103a2407c2cb84df02c5061630e859b0a762d5c17186b704fa3dcc09d94cf23860dcca65944681ff027c05281850d76046c75d8f731d7e406481082ab01fe407c80d848b2c5a405c02b84f50b4e187453d81a701b214c409d9639055a1414a8e865f2bc1003626a800c88a320f446c86968557169c30e853109ea126c2ab96b725ca180409e865d166504ce32087c8823704cc05284710236255c22883ac8237029404f818112ae2cec08d859305560eb2238c1332eda1aec80c4451a42a134c43b428b887a4b32117d76d206904ce21e80a5026608bc4ab828b1f6e3eb47da84e30b2a11441a1835488a33ed47db859509c6255c7d684d1087a027c04a81811676092c23886b71f6a3ebc3ae8fad0ef210dc7dd860f082e1142238c9b30a923eaa228c50d1c810a2e05284a701923facaa794250d6e54740b281dd0496051404f80a5012a1344b1484eb0a1e255c145847108a21e4c8a686410916398a228c45103a111c604f81b522a6452c89c834309162dac68e428ba26644bc145912c845f04cc1179019204616fc81040ff81b204ecad58183202e03fc28e82a2845f3dcc05284a70276033403f849d045e407c0a39016877b16641aac253050a4b8496b880124250b0e48b83548267027c0528185087a04cc4ab88e3281603241258fb70a6a3eb2099c09f014a061435d86b71ee6027c0da86230a76129c09d94cf06e6528c080843727ee212c80c81d12046409c80d81a10eb2346a052c3bd010e0b0c27a813300b2027c30e86bb019e05a409980a5077a1aec8a090a922510e5e2478396877b1aec09982c3014a00fc02c809f08e213440299129077a4502238c0a520390b0e05282c3228908ce26884eb04650b0e35d82c2885b138c01f91430b2a4b8c89442c382660294271803f101644a2119c6230465029605281330d7612120b4c49b0aae0b0a052c13316f205a430e813300b2027c23880a50aae014c25984d10f1a4854320887f14165b5c8134053893614ac029801325ca197427a8a370aae187419780570d561a943028fef085a279437481410b121c142c740a589ea5db435d80a5225511c602c84710d5a1aec3ea447189225db490a88770d7644b4b37912a834f069c2ac40618fe20182092c2531026490a052c48d264e21dc44184710a96137c01f843d014901869e991e500c20494a3a4485aeda42d20b4c16902661aec1d6d76d225d05a60b48133075a1aecbb6912c875b1654155c4e3087a182c90a416982d22de4099416982665db40b44235891a137c017803f13fe1be428e874f08aa21fc43b8881141647843f880a728ea0aacaf54169826605a435d912f075a13ac01f912b093628dc1ac93d104690eb602c809f206a0dd6067920282d304cc35d912f2032133c27584df00ae10f4787862304664854b1e81d0826705a40998fb086ab233cb6b42338f8627fc345837e826705a40998fb304661aec0b484a51f2d08ce35d81690c6e3eb20b4c6bb026605a4329813302d21aec2758233228244a48a1901d087e137ca0486b7228a45242ca9427114508ce1d680c92039070e12f834882d305a409986bb038656ec89541c38d76594c24587ac82d304cc0b481c304663facaa790bd04960594a0486b7217e430c145c641120908ce09981c30d7605a411985232a9e092ca0486b7146645342f09150846700e489689752295070e35d828b00721aec0e141e18c82215c467869082d305a427581e104660a2e7fb84a51ff908ce27581e10072070e80c8975203d05ee3e1818b06e905a627580cd0759051e2458232826704cc7d88355028e04cc0b486bb0c8205ec7cb8485211905ee320817b04d6))) (q (ReplayFast.packedGroup 6 0x46a48c293c117f2467a1a9c4e3172e022c1a5d0b50a7e44a217ac4bd098a0bd2186cf93061714fc7d842fb8a7e3e4a169c08b21810ab600f808b0a7e43020b4c01f1f71004e295801302d10aae24d92e50aae139c51b8a77050a5994a738a7329910a9e322894a8117007c0454285a74e120212bc12d019d022e00193ff0116448c12b826b050a4e34144d5bb22610a1612b826b16f23ee212bc08b09360a12045c257003e022c140928104d61284142d21b2836455431c95508503007c8a7426b803a451a12bc08b0bea022c12b914b16f2486c8a042578efe022a0aec4a102b9022e045801f00063ee2121c80f0afa076a11bd11d224a448421f82c2843f08fc32d975718b5076e26785d68117076c10f808b0006007c8989339228d022e00f8031250608dc0459154846f514c3f991e1276e05d400f93252261087e0ed821f019a5d7c94186bd003e08dc0ba94530ff24834121915d15864562121d3b928a508de0019154843f007c0ed80032daa451a0edc01f0006453a0ebc0cd2d2d0616148843d09ca095c9b881c1089617ac23f417789ca0a448ff934082d34b94295972509dd058e246932682c310f40dc415f8e2244ea0aec7b70a5e46520a5d13502471284a0d40a598e20e7c6394033806609ac3218a0e81131ff4846406f877e55ec0cb406d8b2e10fc26e8cca801f094401484e10b2a4cfc99b800f23cd007e00e809f003e13d435d806f010e5d7c26684a10a7e1adc30e80a528de033c23283b500ae18e428e852f0a7a01b40ae81d10fbe165c0448251011a1fec50592f30d61022685a913328a61d5c450406f8d76007c00e809f00de5d7c26684a10a7e187402b8123019e014c04094d911c20cbc297853d0c7201b418592c703a2057c0448fb3223a088c1214127891e018a091c01d003e1aec96593c1281218e480f90190113137c003406f8d76007c00e809f2ebe133429f805700de033c0298081137e0cbc7918fb503b61f9a037d409075d01b627a85a714f60ab200fc01d0a7e1adc00f806d0d7601bc0ba90bf216a09440448da51f25022686190bf25960ed431c851d0cfd01be04f801d09d6007c04386bb014a454c27186f280db007c043801d0d6e14fc25084eb013e1aec052806d217e44bc8ad91530062094404487fb141601bc04487f9241a021c00e84cd09d6027c067850f0c1a048a037d2cb0c724bca036c14b0b2a007c271809f003a13ac04386bb0d6e14fc25084cd02c2033c287860d00da29ac01f802908ba022445b87fb0fe61fdc3ab884523c21fbc86191331e5a3cc411180a704a2017c15c8289024e5abc037886c82c3052c00e801f0d761adc29f92cb076a18e428e8161218642d4128867e82c3165427194670c1e2e5c899414b89c61aec00f809f003a13ac04386f3014b128426680a4824700743ab85c30a3a4652036cf931f7600c4404401f803a1adc29f84a1099a007c0b286bb02c226fca6c88e11fd6182428e852f0a7a18e4125806d03a2048c0b590bf0cfe430a091c24b22a642f48968fb5039e4aac89c88012a5e20dc9a7911e80db00740b294d90a3a3fac47084cd02c6059400e8609049618e409190bf225e3edc0bb802b2276367403682bb2241048e33f8184803f007435b853f09421aec0b089bf003e074409181690b2e052c897915b0eae094c264414b803a128429f89bf003e048c0e886b703ae3eec0a590c283af007429f801f03a212844df812302d20d0c0eb88af29b2147449d41d7a3c2205497f92ab1f2505a68a990bd02963ed200fc01d0942536429e852f137e020435b853f099a13ac0b1801f1e4e3c94897915b15f609542c985ab0eae1edc26482632241007e00e84a10a7e1adc4df94d90a5e14f40b18169003e06167dd8da52265007e00e84a10a7e26fca6c852f0a7a058c2ca88e10c722b0c45a8a0b030a061c00f825325e5007e3ab8081099a13ac02b8f0f15f609542d587b7222e007c2644185803a128429f89bf29b214bc29e816311c218e4304824b120905a625088e10c72536435b853f09d64c4c064954f010a15dc125807f03da241486191252266075c89f4163803a238431c8081099a13ac7918f21217a44b457d82550b561edc88f821f006e0aea0b0c01d0d6e1aec811921b204205847b9803f0fc10586810902725960ed431c851d05ee19fa0aec53f09421334052820e8247020426684eb1fd603240cc95310fb60d4c0ae40a5a506188c067850e810b061c7f5401d82c20074043809f010a029435d80cf02c502960529145003a029435d84e3172e44a2052c161003a021c052849b02c61aeca3740a5803a2de4042801d0d761f42042c161014a007404283a9278203342109128810b0074add80a5003a05840b48185075213c424f95110cb2499410c83b1146e0f9409d8f0d0d4a14142868085024601f43fd86410fba4c54340851d0e4e533a042c08501b2095499a813d2c7208da0c2c09f0756155493284f1093e28dca8883e502764f0429d935d0c46593435b94cf0d5e1aac0da80ff06e6470c1b4843704be5c340808b570836524c0b280d10b26103c3f9836f102a053e0a781d082d3058405280cd0751058600e81610d76194a0b0c6bb050a0074052816102d206120b0c09f0d6e058414081a6850b5b5400e42818c3a129c29d935d2cba0b8cb23880f0e02) (q (ReplayFast.packedGroup 6 0x58c0d6814b003e16bc08d8e9d1f5a3ec4320829d1f6e01540e8859705550a767d8843d09ca01842688595122e108414e887713660e7a08dc1ad02e207640b1814b00c2134416191290e9a0a3c5ea878f0446196489a92e5023636748a2858121710b0e01f817109ce058c0d684e5087a5db415692150eae21dc89989710c520c94897417182e2058c0d6814b06ba0b0c7d9976d22810d767d69129262244aa0b8c17102c6052c1ae8fad091e44aa1aec1ad00c213440ec84650c72139400342c38ec606b20b8c14b035a058c0b8853f05865de489542c3851e4ae47d98685217507660b181ad02961224250849b02e305c48948733228105c627285b1110a11e40b84163835a13940a5806112ae53a40b184890942126c3de8237059e074404d861f0f71058e03094e912ae032c0d6814b003e134404086bd296a0eac0b184e7090e076429991492eae10ec3be8b870585076603094e912ae10f4226976b06b9058e03084d1019653a44ab83ab03b210f42268163122e1b1c3de41d980c20f94a7481d9046f3ec438d914083b3018426880cb29d2255c1d58595013e11949198639049608dc0ec8718884313943a693530a323eaa20fd133224a23b47dd435d922e233c43b96d706b9058e21e8647122e3eac88e90b310ee058a1f2c957019616bc3ab875d229244fc04d84fa875716bc890915b217e1d5c37e914508ca13ec31c882502a244ea1cfd2c51f250d768a492c521850aae21e828f09ca146431293eb1f6e5a3c7d9429dac2a3eba140c749225106b600f81ad04d60184140912329d244c40a5976d1f710a060d6826b003e052c0de8fb8835b007c03084d10b5e14fc2508465218218e40d69131019653a435e84fb22464574412875702a244f20d6c01f02963ee4030803f035a0a0433c854d22b106b600f814b1f7214fc1ae90c08297129c0309425035a18e4470814b050b10f421f91408297018425381ad0c722384a048285029619048a2414b894e18e4470954f0496509406484d112e2233cbab95310d2a1d740a593a3226d0a1603084a7035a18e4470864104d506b603084a728125094064801f09a20a1435e86290a1e136414e81ad22b257fc898429d80c23fac0b2954f049610f421f800909564504349914d050244ac1da88cf11aa0a3c28e91e1112a483405586a30bd216f2142c0611fd60594aa7824b050a06b421f914d120a4542142cfeb02ca553c1259159120a45720d6c0612a9e092c34988cf112a25c48a682912e7101860018061035a0a1414e843d0c820aac35e901f204e4f04161902285570a1414e81ad00c2007c00182ab20a640ec9e085bf20b90aae142829d087a06b403084a70006139480c901f051e139c9e09511204619642ca93ea850b000c0d6801f00c204b480f41ad803e000c155902480ab169c30e84e90936155cbb082850c0206b402a4061875621dc1cf921500c10eae1cf950901bd0ab6156923d24290c7e42b888f1236237418f406180c20a76001901c8513007c0018f831efa3ddc7bd84e50e520a3c96740df80060eaa030c003003e409429f801f0006139414e85e309d2187406f948b07ca164c2cb841f1d723af47f9901f074200ac247828900c2222a20fc00305563df21f2c0031ee628bc80f429d89ca1284266801f0006027c1f28595053a139c12b90270efa183c20f8893112a542c2f7429d80060f9414e8f72883f22bc46796d708c224ea14ec003053a407a12bc4cd25f21af412b43e58006408a1dcc2ab20690ebe001904d1ef61df410f43ab803e40921d0cf7312be407a1cfc0031ee50e562478730863f1a7c33587b285a71ca4b9c42ad8c821a42155c291054f1d849db42899006221c40288bf0cb60c7a11fc5b11109087e01f828f2565015636e80550555061624d92e482ef0b1cb5e401d811a476ca3640038006007c00e4055893614ac02a84e9146e155c30e969f0c0210343ca9665026a29ba06fc55700e9022e86d921b21c50076045801d1f71022e5bc808b218214fc135401d803a033406f928306a6480c10f40df803a033400f808b02ee037c1d490c081bf05dc00f808b21820074066951d04325a6c0bb8289003e037c8cf82a722e9037e00e80cd2a3a0864b4d81770512007c89180df04d505de045801d019a061411f84a7055a4374b4d855122e600f40bb42ad819a0ea49c693ff219508fe0c28289003e0074045823f2daa435a11fc65b08d60334253969b2a3a08fc61e848b27fe45b20c2c289003a033400f818527820ab4b4d951d047e0b441ca96d5003a1af4066808b05a618f488e4395810e0a4c6038676855b0a240c293c1043f022c156808b2175061600e808b030a033425390bf228a5a6c2a883a9224200f4986914c830b007435e80cd0116087c1698185217642e49c6843d2eae0b0a0c2c01d019a129cb4d8551075200f48a0818522390b4e8a883a92185087e021801d0116087c35e90c322925a6c9869124843f087c04582adadaa42e210fc2ad08d60074066801f2d36087ca8e42ad887e18e41614289803a1af4066801f011614fc96584cd2ebe26bca8782d3218642f485f90bb0c1e1df432d8c5318ce256c27e848681bf122c06f401d84be0ab4b3182ad089a007414442ad81160d2c2ef82ac86a7547425386230a76591c25d91c303b50ab600f8353055a) (ReplayFast.packedGroup 6 0x166421e81b9100e1b4a054c0a30a7e028c00f8003015206b42a380ab1ef63e0c7b8843d0bd902ae05181ad0a8e138c00f800700061dac0558389202610f41de40ab835a028c3b5828f278e201445f90830cb2544c0c540a98146001c05480ab027e3f54a128763233504fe051818f1fd63ec2055c01f000e469422d8fd88153028c0548343013e178c0da801f000e02ac09f8fe70c82553c064951d028a2f5a09fc0a9087a028c1a184e3027e164c1aa40ab887a134405184e30156063ca058623028f14ec125940e81570a3c003842d05a6452a054c0a309a2001c2a3953901923ed2051c0a901560584b9d80a3137e3ec405480ab028e26fc051816108c605a411f917f091e1e1a0b4c147014602ac0b080a9047e1efa0a3c44b014702ac0b080a908c6007c0519131015202ac0b08463014608fc89580ab01520584aa1824b2745028e0a380ab0146189c05481610df21d3c153824b2a85051e05580a902c208fc0a38039015202ac051862702c227fc28e973b12ea007c98d8fe082c302ac054814709c6178c04f81a3137e05847f584a7036a0d0c0b28169034210f498c41a1815205847f58165028e068c05589bf094e027c2f181b5068605a40699425003e06848bf86c523bd0686135828f08a105a6a12801f02d243f48868763221105a60649425003e05a4888848b17a105a6aa7824b0192509400f809f054205a41478bce82d3007c5df90fe82c307440d181611f5a138c0a380a9015616640b081a1137e05a47d88421087a517c1ac8fae82d305a40b0c1470b32068405480ab137e068c4ca81cf100e087c0b09129046b44d4a2f874c843f26fc00f91312eda09aa0d1c6bd014702ac05485e3013e068c22680a329d2032c23181b5068619043e640a3828e068c01c843d015602a427180a30c46087c11a834303a20d6498c963f224e0594467887728be0b9437a42358146087c05581a3089a02a4b9d823f06b9087e05181a3087a02ac05484e3051e08d43be9289043e237450f888f24f61d2c2cc81d12e761cda11ac0a3034610f405580a9028e138c140913f046a0d0c1ac42358156188c0d180a92e7608fc7dd823522a10a06a2f81931fd6107a051c0a30346007c89895a52245028e05580a9003e44c431180a3033e0d0cad489ff0df2550c29c837a8147007c8ae80ab0152517c89e84170145068e1dc81a3015602a44df844b2236517c14091291fd65cec0b2845c8773068c05580a929d226fc88d41a3815602a41dc80a90156007c35f81d30396027c4df81a288c7032c9de4461937e44a222ec0a9028e0a3c140942508a307444529140889702ac05483b9937e09aa112c647087a503c28e8693247a4f5a055c0ab044a02a42f1801f000e090c8969157051e1df4944821f11ce10b47da88072296553c7f5947d2a8e0d0c0c3877922722dac20b8e4b2aea37f2055c243044a02a40a3800701560ee4342912c8773001c216912d0e66452a055c629044a138c1dc8007015210b411284e3003e027c896914b051e010c32d973909160a8446f88e72286221c4038b3708ea02aca8785e71c0510b6a128fb48773001c01f880b22590ebe00382431342452a14ec0071342465c39f919a844b089405494e9000e447c12180cb29d2001c4d0829d106614cc8a1429d800e452a112c0a929d2001c14e954f284a090c88f824b044a452a1d5c24b2746461a1acc1d105de4c62153c6950a9e233a142c04300720a12117c0390f09062e1478003054e407a083c0031efa08bc90d904481bf123c95c40a9803e000c81280a9020e000c06f8763203d037e00183b88153041c0d684e3013e480c06795130cb2037c054834305224e6a054c09f035a480c06790310aaa544c32c84e700ae126c51b8623099e138c00f83790c660c5c0c5829104fa0a8434686a10e86239c5dc88071b22366c2f480a885bf007c001904b075e40ca161c0031ef61e3c81e4107800e000c08390208557196c34f41078d7a007c0019025028e0aac0018f732436041c24d8358820f0b0c90d877d0c46133c2f1801f00060d64273920305be0b7480e810709220ab42438e3b0f5e39721acc003203a4c4480f432589424652161c003204d0aae0019283203a0334901801f0006409401c84e300060aac3be901f056f196c394869e8557000c82a8043050b4e3c320848b27b9051e0018ff3050a0b0c14290b5050a0adc06582ab064a051c90196b121750aae4df82ab06b10a1614282a9056e26fc24290b8850b007c86082b71f2626fca12973b050a146a1cfc2d52a9d051e065801f2406051a155c01f0556436a1acc9bf218d0c9685982c3a9d242d215bc00721790aae065920311f243520a3c14721bd0a760038fb48487001c00f9154827f063c5ec404985a201ec03f8049027e090c612423f86b20766273849b146d06b60038003204105c64fb81da8027126c00941638ec63f420a5c97f2351046e25a8601014f16943a1825480c3122c11f938e80ab123c5574007803e058c03084d102e2076402a846300ea157c35f856308ca18e433c844d035a001c01f811b069644bc14884e500c2029ca38880103a2287c349869104961d74309860882370a3c11192d3043e2004402877b143e21143488a4b056d001e03084d103b20154232863902c606b4272814b000e3eb202ac17103b2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc3fa8a1f106e484415e90971fda0ed425192cb074a303c0f6950f0ce100fe00182871082237415986b90432549484e402d80060a1c0648fed0456237435c909d2a26196484186f0803f000c377804505521a6c27680c32892558c14f833d042650eca89843b049a4e8c32d8ab718b5002e001907a800f1c7c20440038086002cbb6800b000e007c001803f005a3f9c99d842d1fb9002e01f802d0006010c005801f000e01247f38fd51fca19e43b18fdc8093000c1218043107e094c021403f808600b4001800b003e001ca04942523621d8c8d6402d835a000e021801f000600b490d803f0092022ca45806b12fe3e0a045c049005a010c154809f06e901ae0218049005a0aa4083802d0092010c035861709d2486c01f82a90ae61234144404980d64f0490d803f005a010c00f8003009212948294049a43600fc024804280d7486c01f802d0086002c00f800320ba012627280ec807f00b402182a90016007c001809f2096412401f80cf27821d8c822403f8086000c016800b209213a42cd8617003e412ca79920309121d04822402d808600b401f804900d626fca04823480d701ac024802d137e50247d8406b80861e3c01f4049808600fc0248265107e00fc021802d003e5024491809f1d3a3e4c0d980390f0a3eca024c02d2812010c01f84e50c2e135c035804904c623b4af9927b044a122446781890326478450c922f1fa101ae021976d28be00b400f9409008600fc04f8ea70366058a024c02d281201247d5403f805a166c30b89230086007c003809f007e26fc274940901163d747ec81b300560e5c8cf403f80865db401f4049aeda010a01fc02d003e50247dc402d8016007c8ac802d09ae010c00584e5137e188c01f913b0326517c7f58fc31fae098c112403f937e002c8a2804304ca010c14784e52422233c44a86a111b2211c3af8675056500b6021800b005a44ec3c78043001600fc00f89bf029500b6021800b003e517c024917b137e00b410e91a90c8e0aea024d45f0326135c021800b25a623b44008a1f137e188c8b785190b26080a021c0490086002c03580a3015626fc8c1843d0c46135c27280c7219e063c0a3940a818f0124005804300d6028c05589bf2306031c7e69425050a4622063c0490016010c03580a3137e0eb48c1404980d6028c06385370196480c06f80a3018e14dc03594e90876032c901862309ae007c18d954f094e1af42e48048818f010c051806b09ae007c04f813f00ae031c0e98099277a06d431184a70d7a0e7c25d80470e8a0afc16885d7026e495c207413f80d6028c4df80cb2406037e02180ab00163edc8a293112299010e051806b09ae020400f86170b3613a412a804303a6032c35e815b29e5010e05180df008602ac09f80a308c201aa06fc0df0146166c30b806b09ae020400f81d3019613a435e94f304aa056e08d856102ee597208dc11b04a9037e786806b0146007c04f81b3225501ae051800b000601ac81c80df206a126ca37920281bf000c03580a3001640e490d90330156010c09f406b8156028c005800301be056c8289203019a3e04502806b2091056e005800301be028c0ad8161a43641220add33b0155037e05184cf0156007c00181d70026522c06f815b027f122c09f415b81be028c90d80ab003e000c7bd8c79089e1d9c1ca413fa57a114c44240df8006007c05184cf0026486c0558f7d208a12442298885074102ae051800b003e000c055903b20ba133c06f801320a5037e001801f0016417490d904b099e075c7c19215292221da055c01f2262028c05580cb240502ae051800b003e02ac8d789bf03a653a48d4913b22f6122c0ad40ab8146248c00f89bf281209ac055802f00723e82055d4e9137e032ca79848904d6074c1e589908147002c00f80070006028c8c69059236253a4065940922f25d7c7f381bd2349028e0038003014640dc003800301563dfc148813f01be413a09fc003000e0a440558f7f0016415c27281850cb24e6494f40ab800e000c0059057019a4f04baf904f2676411a054c25d2459028e051800b000e02ac054940922a502a6005800722a6255c06594e909a2001c30e975f296a53dc244813f0d6a001c14e80a922e504fe0038fd31f82056c7ea40a9800e4c4439240a3800e028c89684d10016001ca7480cb223e454c7da94b509360eba051c00b000e50245ed918a801702a409f803f12fe002c051853f000e450a005c0a302c202a409f940b049620fc0518161015204fc2a384ad100220dca05824b0a7e007c0058169269e45c20b4c0a92eda04fa005c1610146151c29f80a9027e00fca2f897f027e007c886800b23250586054813f007e25fc054813f0552016405181690a7e06b416f8457058504fe051813f02c2000c29f901c82d3007c001853f2095058621e80a9007e4fc409f800700064084051854703a104fe05180e112ae0d2c051813f0ed602a49e88994827f028c4ab80ab800e44b2054c0ab0152028c27184d10a7e255c09f818f2816188c29d8feb04963f1c21e940e827f02ac05189570a7e02a400f80070dd646348c08fcb23b20ea41d540ab8152028c271801f000e000c29f80ab206e41647bf90470d7a033482d83a90efa0adc82740ab8152000c7b980a30a8e000c29f80e10bc6007c04f8353036a033418e90332076) (q (ReplayFast.packedGroup 6 0x51743ab82198d6e3eea0ddc03105f502760e781cd1ee613b40418ea11d3a027401a80310431027626781bb039e020c7508e9d013a1fa400c837f2cb902760e8809d039e07347b9825f1d423a747db96551f6608943fd8a0b24223ec424a8066844b073c0e692691ee502760e781cd1ee6097c27680831d423a7446787f32422027410ccfb105da3e4a0ddc1cf039a3dcc3a781bb0eca1ffc0e781cd1ee63a8474e803500623ec45928f92839b02fc29341bb8e9e286ca2e803500620c3209fc25f14cd01ae09f8fb3039e01ac7dd8ee3043104fe10e81cf00d63eec10c816f26b25d7c7d840898f2a06c409f406b839e01ac7db821d011207343068fad03762dbc7d8421d839e031405f8fad1ee6094410e8fb1044a3ed429f84a11f26192c58c8a2a844b087490d8fb0843b073c0628fad017e56ec7b94203ab723eca0ddc251087a3edc27080890b2a0a2c9d687fd040502267db81cd1f5a13840dd8fb101120a2a0ddcfb703761d6c3aa82191f7607347d68251043a25c43f992c905f508762268e9b1d3e10fc22184411f6622e424a888d092618a458a41bb839a3eb4128859509c251b49d688d5087a10fc9068fb11f6606ec2dd42199f6e07347d682510b2a13843ab8349275a3e4c21e830a839b16540e784ed018a1af47dd87570efa183c45e80511f662aac0e6406b80d61af47d6406b839e05bc128808d0fe61fec45f806b1dc63eca035c621039e1374772859703a201ac160416f82ca05bc548864a842712847d8420d8b2a10fc26d80292895062624d84a1030e0a740c442038b6e513a0fec4ed09d2058c27681fd037a080c35e803e840713ac27681b309ce052c21f803b04d625c43f988cf095e099ca3692a90d2616dc0e78639289e129c23281b883fb13a430784ed02c507d62138db90f5237ca0e9c371048906b67bc9043207e4c4481e418580621ffa057d3b5015e0ecc1cd8153041a009a0c0c40b01f105ceab78383080a02e20b5c4ed0d8247520a8d4110f3604fe20580b6826f0e6c02681b703f901b629f81b8809335843d08d5e8077000c2d784d100921a6c040806d0076073c09b814729d2367401f81a304ca5704111875d119e220c4af814b09ce07a423482a1050e36648838d46826f012403681cf026e026c0b9803e826f01240e780030f12068a01dc1b9026e090c4ab803f007604dc1218957007e01b40c081b9087a000c26880811366068c17a95c1073a233c4b88162826f06e402481cf00da134409b814729d2367401f8769034504de0dc80030a4601b41518661007e026c0d1406d826e000c03681d10b2e00fc0dc895729d2090c0a3816b0a46195c3ab86bd037904de001806d0b5e041e01f80cb12ae13ea036c1d1000601242cb8107039e088c517814b00da06e42488901059e1964270818502c501b608380030b2e05ac02481cf145e052c09b81a30d36113403a81e90aae18e40b184e100da0aa434d82750542094c1438a4527b104de02481cf00060acc3c581bb0371041e1218049039e14fc042d4ff037101b602481cf0372051c59b821d098100eead881468007002c4df81b9000626fc01d806d032653fc0c380a9224d01b64df81b900762cec125922c807701240e740038006074c06582732466041ca7481370076007a001c0cb0092000c036808504d204fc00f92032746086209fc003010a09a4916806c810b000c0658049051e089490189a10359000e00194e9019601241018213026e480c988813e80db000c06580490312041c90189a102b5000e0659233049653a44ab89bf0d7a2cdc09b8003044a092431c81f480930164189806d00920be44ab954f04e2128c4708639089a1af40d1814704860f940a8404980da0c4c25188e10c72536428e8feb02ca553c12584d10192016404080850092449c3ae869711aa48342e085c30b2e1654306822b0f7605a2042c3130946238431c954f0496509434988cf112a1ae40a5406d9fd65094aa7805904ea02140c98bdb003e052c01f81d100da051a189d54f049650940dc93a302950be64df801e85cb06347f542dfa42a25c443b41f98b2a07e2169c70b0f050b0e3848782857b1b44afa42bb899e17641e781da8307060c08242b38c820be490a42ab82c62b0c0de42a792be056a14ec2672216056a148c083062509162e685972ecd06fe133808d0ff620ec12281bf141656fc90e86390a49000e0018424851f000c1ab4289800621aa142c0032aed0a06001949a84d7000c7f4424d800641a2124c00320cd090e0019060847f000c831423580064282115c00320d908960019092843f000c832421980063e3a109c0032109080e0018f88839f000c7c341bd800642020dcc00320ed06ce001907e835b000c84841a3800641d20d0c0032135062e00190988313000c7c641878006422a0bbc003213d05a6001908e82c7000c83e415b800642520a5c00320f1051e0019070827f000c843413780064222083c003212d03b60018edc81bf000c76d40c799864dcc24c40ab802a03f2051c015157d027e27b818707b255ea045c81b103220ec3fc8333049101ae3bd82aa803b099c00e4049803e4e2c01f404384be5bba01fc00320e5007e00f912d00063ed405d907a805b0b6439c401f9f6a094c00f869b008a030c23e8428803f000c00f82a90d360a84143802d17ee) (ReplayFast.packedGroup 6 0x5a42538595020e09ac268942501923fac0fe8165040222bc93b843d0b2a2a2c11a41078a4605d412c81b28197058c001800b0196041c0b4812d0295041e02b82330d6e041c9c9851d0491041e35b826b092a53640f4851d0c721aec083803f037a1dcc0a34107892a536428e86b7026206f449d88b50eae282c5738003020d08ce0a580cb8006002c065832504a61adc28e8233049306f42ca860f28ce090a119c59509b610fc1358b370c724f620fec60d03fa143a065c0cb04ea09aa065c4db087e000c00582430b2a181a058c4eb0f9e143a001d21b01621aec0dc80b10b5e032c13580030365032e06581d7adaa052a065d2030196033413580df96f20032058c1b9007e037c12482430c82188c05881652515037e13582490076075c07680df0486058c0d9828b034608cc0e882ef050a4f842cc97668517064c7f58257a9fe0032124c03f049209ac13282630346517c0a3424984a200fa0ebc1d7243606e20ebc243049200e426781d7007e4f044ba814a8493092413584cf001a004c029814b2152094e35d803e849300ec0d986bb007e094ca04922d0019085e32182170f8d004e0b481b30026000c135401382d2002c90d81b3001a2de426796690fe6004c44182a682d305a4006827504d62de40dc853f04be090c35e8349037905a6006827504d6095c1458b7902d209240c3405f805223ac4368223147e3dd402f828d069e107212bc00d036609d4135828f04ae06e4a29853f0485095e14781b90a7e090c3f987f9241a1654772826b02ea178c0a5825705550a3e21e82de851709d413581b304a2003498f826a84eb00ec0d940af89da020c05991d523de0a640574271a4224dd446c42698c4e523212cc59509c210f401a828b12e259ec3fe8877011e1a3c22c40618d9a5aea000c4dd0f0a00040304249819e5d7a123cc7718de19f463f8437079e1e7c63e414989424a5203ad42d099a01d424a8149056909160629202845f0b1c903422b810613b412a41718c4605c2112c3d90352100c05b421d806a023c66187fb0fe60a0c41d88150c7e02da10cc37110d1084e3148b6e840708841119116800b137400241d5899e13a42cd85790ada1cd42eb41cf805200320dfc75d031d06ee8cb9199134245a20c7cd531a960e1c6af418586c24984127416f8e021dba0a6c5b30bca0c820a4d4f72e7e157c233404980921ebc3d48d8c827f13b404184cf0fd218642cd94f30d121a9c30086a92456158400a935a813f1344b14409d867601341cd406baaf64ebc160403d8efa13842d785950c1e1d5c5ba8e85063e4a5c73f401183625632006c00d1f72004410e8fb7039e13b4041803d1f6a01ac7b984d1013a516c3148fbb090e1df43ab8c6d0ef247641eb8096813b141c0068fb9007a3ed40358f7309a208740e78b6f29ee3ec47d993a304962aca01ec21d007a1224311800d1f7208740e7809d0d7a3eb49018b6f1f663ec41178b7d1f26238c7b9409d801a3ee4008821d039e3edc2708fbb0efa480c5b78fb3056e3ec201ed295039d007624492948023073c00880c5017e3eb47b98251003a3ec4b769492803b00347dc81cf002202fc7b9806b1f6a133c00e83c70ea615143a781851f2500760e780c51f5a00347dc80bf1ee612c4143825102ca0074994808d1f561fec0df883b1f5e0e341794011801a3ee40088f7300d63ed4a798489099e18642cd803d02ca02747d8803504be59acb30409d801a3ee40088f7300d63ed425094f2807b00347dc80111ee601ac7da94f30c32166c0e784cf09da0f1c3a98b0b03620ba4590401189a249140b281cf006e07440068fb90022067c01e8faf06e202740c78f9301a6052440d883b05e64adc7d694e91f5502760e88faf06e205940068fb91f6a06640a68957103611b47d6403d89a200347dc81cf039a58a40c98fab1f263ed412c92ff0b2e206c40e883b048e080c9784011839e00dc0e884d1001a3ee427680b701664734050803d1f66476421f84dd04960afc14f840b2a763ed404e81cd2c523eac0088f92813b00347dc81d51f5d00de26884ed013d00360e784ed001a00dc05f84d1013a027e0d580972af602dc201809e813b1adc7db8037001a073c05f84d12a723e4c35d8fad1f760274a358fb3027e18dc7d8413f839e00dc05f84d128b61aec7d6825325aa23842e881650c7224147da409d806e00340e780bf09a254e47c986bb1f5a094c2449603042500de7b9809d001a073c2768037099e1f0c35d8fad04a63ec401a899112ea12247d986a52e25027690d80378d763eb41298fb5006e3edc04e92c929260c3204ec6bb1f5a094c3fd87f314162aac9f086931f663ec431c8495283500de00681cf09da169c0d5816f027e1d5c54f8fba801b027401b8f73001a132c7d54037806e027635d8fac806f00347d581cf017e022c7c98037097d022e268962912ae5dba006c1d1013a3ebc0068fb101163dcc36482190eb204fa045c4cd1f5e0dc412e81cf017e49140b28245137e3ed2006c1d1013a3ebc1b881cf001a3dcc05f94e909a249147d6816510d20862006c43d03a20dc412e81cf09da1b2401a8cc30116023c14187fb0fe620ec006849909523ed40cf9589016e3edc062861b1f5a21a47dd409d839e07347b9809d1f6a286c0dd8fb1006a08920ddcfb5039e07347b981bb044b))) (q (ReplayFast.packedGroup 6 0x15c1a086cb0ede1c7c3cb8120812b1c7c36b86cb0e4619346b18683027d00f600185af0d7a034402b84ed018a03240588021017600345b786bb0f3200f494383410d961b5c38f958b0ede193409f8757012a0b2416d82d52e7a2c4c5a982211d862de479c40958eae1c7cb3383e10c82183c7ad403d800603142d786bd007a025423d942d08de511204ac0030b5e1af401e8779018a2dbc94b95690e9e1aec05d8085011f000c05d82ad001900f600180d10d7a1aec0628b6f0176003401e824b057e50b409f8757012a09bc34a88d311b248ec3fe9215011e041e822904901bf298c825408f8052066c0474095800602ec21d8095010900f6001832d01a202c435e86bb0f3203145b7805709da0324010803d263a10ec23d8227027e052c08380df060652145a580b281bf000c05d800d199e2de406f414b800613b40628021059259145a5973c807b000c3cc80c516de13b401080bb001a00f416482db08560d94a1683510cce04fc58981311bda19bc6f34131855a333a01ec003065a1e640628b6f00ae00f4a1682e1027e089c42f8106807b000c0628b6f050600f409f8107026202563ab8094827f000c05d800d22b6165409f8b79028f4154988905e827f468451791aa807b000c0628b6f0176003423d849b0cb200f45bc9149020e04c66679569052500f601e915b20be41342ca84e1087a4faa01ec757025a412401e904a825b12443208e62820f1d5c0fa40ed86ce0da42c540df84ba06b2068c003018a13b40d5957b0c3a0b0405b8747052e1af4b99406b8006187403540cf80060efc11240cd85b206741f440cba4fe4512064c003009a069405940b1800603142768295035202da04bc3d506d90236001808d017e01b40cc827323b10236a04800d000602fc038805904725d7c21d975704062fb2038c00309a202fc0389244810b08dc8a3407180e2000a002d143228204940024083a4fe451a040d27f228101c601b81cd033101b604b800280c7088c80c4053800602fc01b403584be0bda009c0030026014c9c5800d005e01b401a80630a3a59741e3874f02ca01c4a2e901880e3000c9c58256806b14ec01a406d80064e2c006859b0d7e01c4675922c80c7000c77194ff203244ac85a816704be12341f54035acba0b8c1e3874f2036059401a945c80a702a4025c0032716003201fcee300050076ba380028027000c009801d008600fc00686bb009602fca7f90188097000c00584cf0c3200fc00684f90b3629ec3f4868900321adca79805704c21aa409f860124561d442b785610aa605c400a8afb0e1a04044198194808700d412f8270807f4e2c001403180b20aa413d843b0472088cbab8d30803b000c00e80c3018a0034a7f912e803b000c00e80310d762df489740398006096c10e40318d76408c8978003017e1adc8ad88e3099e000c05f90bf007212fc89081cd248a44ec0b2929d10d1004e8a9800300264084018912d007702ec06f403180063b8c8a58f211e46000c85496bf0019004e001861d03a213e405f84d10d76143c35b912d0912455c00184d1017e57cc88f81cd248a44e40b282188017020c001c0130062000c1358043007e190400587570a21004e00981bc800700c40218013037a000c00587570c8200ec006921510fe282c34c824b167606340d18265007d00ee320800b0eae16bc001853f0276129c01d80c900fe5024a128feb2a9e1de40b2824b028a398c482848b02ed010e018800312ae09ac5bc800d019a0ea40eb403b85ca000a009c6bd002500c603680028027004c135803b0d6e06ca009c0030a7e06e412f8843007d002e0058031009606cc35d80130006151c29d862300ae1adc029813b094e591c0218373086e0414080816501a24fdc04691c312d60da43f98b572cba1b3c40a8593036a069ca89841b288a1aac207836f029d014e009808709d6188c26780cf0a1e122448181888097097c00940318016004c00186230062117c3a78043039e1ffa021c0030c46117c3b6853b05c609a409d96a1034d00c634d800b0026021c001853b0c4614fc02b825f00621d3c5ab965d0bb6131c2ce816500860d4c09d84a72c8e03345a7898d0d7e023439587fb238e282c34986390502071c08f804b04fa0aba021c00d245a06e2018c013010e000c2a3853f0d2a23643fe94930be1004e135800311c60324006853f12ae010a001c0030016021426680cb0062004c35d86b7001a015c07681bd007e187402984a10162052ca6c80810082123c297832f00c61edc0a34085819600c400986bb001a010e042803e8063090c096803101961884274931304d64b2c31c8107251500c6065812d0d7a1adc018940904d6041c0214031830e062ca0493c104d6056c018865b09ba208a096c12d048605a409881a10eae058a0d0c10701964b1444087fd2812513c13541698372190431d41638c820682096c243259618e4065810728124a2c135410782ca05d47f5826a8197032c0dc8169025a041c0b1859503d2087c26d86b7049a1d5c21e81e083d3052c01c86b7091608020b4c169093604b408384eb03fa09aca1286b7001a07a40178491046608040b14233892200bc370823e8403148c36c81bc83fb04b40658243104206e20f4c0cb037105a635d810682631d5c0d04107820e04b6001800a820f058c06582430372) (q (ReplayFast.packedGroup 6 0x26c06680030176003401b849b0942031403580df005e1224099803c81bf412406f904c819b000c06286bb00d6128424d8489006e00b405d800d24fe033408580e9a336468c53191a4819b000c244927f04da02ec0068029094216842ee816514a61d648a4409b800602ec0d6927f226900f60a3904c800f000c0168037018a4a5405884ed019203443bc803d0136042c07987590d761e6402b8021000e2d3c33d8341027a03341b9877501d25cf405b80ab02aa03aa074c759057e09740fa40cd800613b406280c901a2163c2c885130aba014495d82ca800f52fc0038341026a0dac066409b8006026c05884ed018a03240168037252a03443bc803d0d76042c21d879901d203cc3ac867b01b258e432686d70006015c27680c500420d041138307157e041c2ba836c820f0b540a540f3800602ec006919116f2410204dc003016213b406280c9005a00dc94a80d10ef200f435d810b01361e64074d4bf0b06048204dc00301d2059406280b109da032402b802d006e4a543bc803d01361aec010810701e6089c7ac8f6326b23b52079c00301e6198c6b1857506e652b2083c003005a00dc0629295016213b406480d10ef200f4085809b01b21aec3cc802108ee041c096857506e60402083c0030176003411d835b06d20d8416282d1285a272470b81ba81d3000c0168037018a4a5405884ed019203443bc803d0216015c04d86bb0f3200840748c870682041c098812d24c202acac1412d800603146b1812d042a0b24a1641318aea536a096c503000603142768d63042a50b415f82251392337cbaa410b800602ec00691a716f2416a083c227060e10ba074c0030ef202ec0068bc302b611dc113822d0e3e3dac21a812081371de40ce82d90cf60d343208bc2807b133435d84650006031403a8215252a14fc0ce82d900ae02ec006803d0cf6056c16882db2abe026c1138f6b0eb23d4204dc19d037607cc1d3403d8a7e05041b583670e7100de00184ed018a0324058809b006e2dbc2508b3729b215dc01e40378016000c074849b005a026c27680c5277a53a4268847708761de411280b1006e03e44ab80bb001a1aec0368507012a06ec0ab822b00c20c64083810b05aa4762085ce17071e48b415291a6820f1dd407540e9800600b404d84ed018a4ef4a7484d108ee10ec3bc822512ae008405d800d0d76143c036809502ae08acb74806107860c640dd80e91ac61dd470b922d23361c948d240e985a20b6c127402d8d7a000c01684ed018a026c2d7877906a2134411294e912ae034435d806d02ca02540ab822b00c20c64074824b05aa1a5446a920d01d6057a074c003018a53a41e58c0a812b000c06284ed016e0afc8ec403d8006031427694e912ae015c010843b26862dbc25092330972536416a82d125d60db4b3a402d800616bc35e802d08f60314a8f84ed0042198c36786dd0ede50b4913849b257601d401e80730ad215ac2af80c900ae02c4ac58341239a014405d800d01d2124408380950452023a083c10b06a2320a074c0030b5e1af4016847b018a547c27680210cc61b3c36e876f00ea00f4039856b0abe032402b80b12b160d0424d80bb001a03a406c8abf020e042e1828182820f0d4413f81311b8d03a600185af0d7a00b423d80c52a3e13b401086630d9e1b743b7942d244e126c95d8075007a01cc2b5855f239a562c02880bb001a025404782290c8204b42dc8e4e812b16bc1a8867a811f000c00584ed018a0324010805701620d0405d800d0856009c0a981590c62056a016c03d0b5e1af406880b1012a1aec3cc802d0afe15d42c1856906ca0da41af814f030603a40b29195000602ec006813f0eae023c0858107041a070c86c410b827e43540e1904481d3000c06280bb001a056c0748491232a08a2074c003017600345d58c3918362f9c61b8c4318561c7408580e90dfe0fb4542415b977a1bb45da414f80060254016835f007a160c2ba85af0d7a03141a887790cf60364080402d80060254196803d0b5e1af427680c5019202c401085070a06056c29f814f005a0b1416882db24c202dc232919524aa3be4a42837d06a2067416c81852eaa32ea016c00302b614fc01e850709da031401085af0d76199c04a8163085606740164163800616bc35e84ed018a0084058803d01a21aec33385071ac602540ad814f24aa27bc3cc80bb001a04848ad859502c6085c517917c82c7085c8bb414f800614fc196803d0b5e015c27680c5019202c4113814f232a0b642bb96e482b7000c01e850709da031401080b10b5e1af406886bb0cce1e6404a832d00ae032405d800d027e1d5c0ad82271ac64a5c3398491091e467c8ce877d18d9056e00180d10d7a02c401e86bb027e13b406280c900ae025419685070a06056c01086670f3210ec6b182db0825037e06f904482b7000c27680c50042199c05d800d0c7219043218d63044e119409f854322e2298c8b5414f80060cb401e860d0d7a015c27680c5019202c4113941b232a18e428e8577029e5b941a8414f8b86296c34840958006031435e84ed0192008402b80b106823ccc3ab800309da0314064802100ae02c41a0803d0a0e16bc06886bd250e1e5c365876f0d76025429f871f0e4602ec006814f05b619cc247871703863bfa0a7c00309da031405885af0d7a03440648021250e) (ReplayFast.packedGroup 6 0x37c80f9021091e35a432d90250d6e03a481387571ad9037e00184cd28b6048c387971f0456171428a925501be16b4045808c81bf001496a95b3246503360018123232a1c3c28e84cd28b613b405980cd2e3e08ac2f985c501be4b5497581572ee5037e00280030042003406581230c72405c80c90232042084c3b99026819b000c27684cd232a033409191d52e7e02cc387945b0042003406580df01d2034675f80d081d3002c3e585cf0f05037e005923325aa079c32740d180065c4c02b8021001a032c80f8063091e35b46b4865b204a019c35b87d3204103360018005001613b4059956302461c3c02b8021001a032c2668449011e08e40f681ef0b4608f40f1864924660d8428b80f10dd208bc1f1866d030a406a010c4a30041032e0658251150e1fec50595dd0245032e002921b225a11341a58175024618e49454063800a018a007c005216a42fc85e800f218101ae00582d2807701a403584110075031610a8002818303044af40bb9aea360c2f28d76816335646ab814d1ac10276001821b2b8a1f5c20680b68137000c00281f726c607141cd40978006001404e4095a27a074c8aa4093a296074c89b408f8006013c10391d4810b00145014083800a44cc82a85f721c10206005800307de060405b406b9a5e34dc3d58d3480d30f84030c0610f561e943d88e4a80c301843d487af1d25018672387a11c9100f60028202807700ec64d8dc700ba31d201dc0051b7e01741234033800a09ea014c005203100860018045099a030c1da945b0aee01e2008c00d00221234092401189224502003c069000b000c005803d010e03140088149000e14fc0cb820f00aa128426686bb042613b405d800d000a453c8aa915d091e11943ab82c319c100160058003007a001c0e880c500aa0014008814900421664043853f032e083c26686bb042613b42438057017600340198a2f223a3c7c8a5915102ba1d5c3be82fd1a150086001800703a202ec00691532db24532008c003000a001c0628055007a004494a86bb0912020404180cb000602ec0068007011e0742008c003000a001c06280550d761af400180bb001a00f4014808701361fb409f4005800603142768057007a1aec30e975f000a29f453d94b50b26122493f8003017600347af8a2f0bf100160018ee300760014b6a803c800b000c35d80c51dc613dc00881af00420d0435e861d007a001c05d81d1228e0214002806b00c100ee01d914080d7000c27b82dd0022089a01dc003007600f2030c061252901963f287a71c71015600184f300e500f600180550176003435e86bb00d6025404b803d00ca037c21e80932c21019600180c50292019201ec003012e019435d86bd00aa031405d800d029200f204bc003048a019204ac00300ca0314901800300aa01ac35d905d00ca02ec006905126220582049c003000e02ec0068093201a298c8094093acaa58fc82940758006002c267822b09da076c2c582c7280a1572035c00b0006019426786bb0d7a015c02a80c509da008400380bb001a1864a798291035e00442cd81d514f6122408d817d068201ac16282db045a51641ad973d002a1584080965d078e1f140ca874f0eda5c7ca5897292ce61024826406b8006031427680210022015c0d780650b36186453d83410d7a53cc35d806183aa002c0018619099e13b42cd811b018a53cc2b785612cba0f1c03082bb012d019600180651dc6000c06280650d76015405d800d00d6416482793112ebe411a035c00300aa01ac3ab84ed018a019400881af0d76015c00380bb001a01d475b900d20262684247895f0cb640144428473044e287c14181072a361a5203ad0250b2e1d5c0068a2f055a5d7c822406b80061aec35e80070176003480a905f20b65b6482a406580061aec35e8055000e02ec006806b00ca407c03a901520be023e2cc8a2e80eb000c02a80bb001a298c812406580061aec02b80c509da008400380512dd650b4ab183b3005a5434a6091b50a020192035c0030d761af4062800701760034808915b20ba415c2cb8757145e0ab482880752091015602a8003001653a404a84ed018a01b435d86bd12ae1344003808f04e60b5488c81ff0332018403580ea811f000c06291d880d70c44577965d00590186005800309da0b1c2e5877100c208aa032c003288618ccbb9822a80ab000c05d8217001900de0498002805b0cac9b640078d7a000c062806b252a00b427680210176003435d800700ea199c8aa80552295001e00180c500d64a5406886bb006e00b404d80030016031403592950162019435d800700ae13b401080512b1611ec03991cd285a4aec1fc86630ad610ac36786dd0ede023c0138165057e05641ef406580060314035929501a2001c01b802d00ae02c4276802116de1aec0858799013611ec8e6942d07f2198c98e82bf05921b3c36e95690ede11dca42837300c901ae001802d006e122424d84a10162033435d80c500d61404003805709da032401080bb001a026c3e185472cbe1cf4995874f0d1a1b5c1a09569066203a493f8293149d03a606f972929da485204dc0030176026c00640cd8006128424d80bb001a187431186bb0137042c0748b7920b24c448274007800e141c0058003000e13b435d850101361de416396bd0f85026e35d80070942126c24480370a02)))) (q (q (ReplayFast.packedGroup 6 0x232c0588817082a02941c68b1d01aa04aa067c059004202d435b81f502ee02bc034802502b2012407582230365012602483b6815f45248a8929b036101d6311818900ae014409985d70a7214b42bc80710d6e07d457d817700d23cca038c05101be05ac04e804f026d004e31185af00ae008402885e30426166c9318a7b002614e4296814722822bec211914680cb54c4030818d03a2062424486230042061c02c80510b5e079c125806d02ca1d3c2e580650bc6004c0a39141226a5dc421191470d6e07d40b091490c02067c0f1854b16562d1c24b406580a2058c036953118a2172c311818d030e079c03280251cce24cc195802d02c201d2032c02100a201b42e5813300ca058ca988c510c460634038868d016a0584354802d017e03449b14071830e1b8c0e3811f03ee023c07680d080cb18bc4444061aa62079c036802100e201840f885b500a20664064818700420af42ae975b00b2065400880cf00ca1c7c381864d0c5e08640ab80b7023604b4193840b124218a4057818282ab44d40178154836b48b40a34155a26a06cc89e8785226d04b6028811b016e06d4010871f057a157402c801100ae0d04096872f0d66089c094850701d6194489d41299882082409482231add04a610487a30446355208dc1c306ca046a032c059045207cc112810a80c3061c02c802100220144a98806d0332032403881e702aa07540eb82cd011e05641108081044e01a40308507025238dc03241d580b201c4028953100da06640648155030e008400881e703aa08a4012809b26c602cc05f81570d5204ca114c02100a20884040822700d20184283812900ca08243cf82231ad5089e8a4915722b644fc2ea90c283ab54c40f380510386042c0ea86b7013505560c3953100a2058c92887790eee18a435b872b0da21c342ae809b0b16023c0aa42218c521adc11087d6844b18a42c540af81d602bc89d422180a205443a185ab043102be31480570fae1cbc2b680030ca2013c0d04005800a0ff2009c0050025000e0018005015d002e00583ee826f001409b800282d700140b5800282a30544001421f801619b2044c089000504260028108843b00141cd8002843711ec00142198456000a10ac00515e505ce0b9800284270a440014211801608ba0e6c1cd0005029e00580a6818f031c001406f80de000a106c00513b907fe00581fe8413001438a4205868a000a101c005071508060058005040907f6005848683f3002c2bd41f58482000a0f9c005165d047e005811e83df0fec00141ed8722000a0f4c3b30005079e559800281f3002c07c407380e6000a03ec00500f9078e0028cac83c300142414035800a00d20edc005161d006600c800283af00144cc417d801605f20eac005134d073e2fd8002838b002c17541c38436000a0e0c00523e9043e005810e837f002c10441bd80160b9a0ddc00b05ad06e600582108143028400141b5a94a000a0d9c005224d06c60029132835f367c00141138226000a0d6d563000506ae0d780028353540c00141a7868e000a0d2d4c10005068e0029643000506868f78002833749f40014195800a441a0c6cb630005062e00591f083134a54001418796e6000a0c1d45b00050606a16800282ef0014aa34169a9fa000a0b1c00b058d02d605a800282c3241c001415f90ea000a0aec00b04c10566002896e82ab00149244153a456000a0a7c1a9000505368e28002817302e4001414b800a3c3a027c04f000501360268002829313e40014147800a44a209fc005225904f600291808267002c12a4131800a42d2096c005053d049e00290fc824b0a6c00141238532000a08dc0050861042e0028436820f001421c40f3800a09f2078c00504f103a6002912a81a3001411e40c38186000a022c0450005033600282388197001488b40278016009a05bc0b7000502ce0598002817f475400140ad8362000a033c0ad0005018e05f800280a313b4001404180a2000a015cba9185601745f240218942000c0028021001a032c06680bf01a21adc8138ebb1d7e048c31c84cd0056019c0ae91952042006428e9023006a19fa015c0050006033405f8021001a032c06886b7204e406480b802b15ee486c80f90210082049a015c0050006002c010800d0196033405f9019202e098c11c80d10d6e409c031853f1fe600ac0918639099a13b413d850d03824fbc1588d2f105220ac141901f11a649f4b89869907de4b0c64d40d18006033405f8021001a032c068921b2041037e00286be81a300140018021001a032c06680bf0a7e3fcc01590252032018c9d2901f2e263b8c32c81f9204503362508005000613b4266805728b6008400680cb0246465438780cd00a20344224823903da03a4919901f01e2019c06f902081e3001407940df800a406401a8423181640943ab87e281a3000c00280cd00a2048c0278a8f232a1c3c266945b09da008400680df01d2034491985d12a6207c407883391e1e3c8c1fa8f1307b2088c0df40f18006002c26684ed02464654387805701e209549d58003000a1334a2d80f38c521afa078c00309da133406680510246013c54780df28b6465438780e901a24b54a9885d10c92015c99a853f03310346010800d0196034206fc003019a0144091804f151e465438784cd28b613b4010800d019600f4b8f822b0b8a) (q (ReplayFast.packedGroup 6 0x15c29d85c70a5a01ec57d8218814f1c041914067899e060c0a486b700ce1b2c36686cf014e03ac26280b0814f1b3c36686cb0b4202c2033c0b9099e060c03380c302921adc0058057004202bc1968329005a029c3e1837f158d02be01a820d1242272405740b9899e060c03380c30022052435b800b004203ccb2f802d0d3a0334106892100d202e43268bb281731b8c344885b151e047405d40178d6603e400580b9066e0c9c00b855d03f2162429c8920805f168426280a50186133c008805101ea1adc017836b0ae224840d286cf0e0603ac06b86b301e202e206bc571034a0dac49087030d9e203c38f811b0246050c06680d68237015c02881cf10b60cd433240eb80ce1a74005866510b500be07a86b70b42167405280c3099e004402b8051005e0cdc19c8335064e049406680590a765334020819b02d207bc03081ed196a471c079830f03f6572c081821100d203aa017c6b70b42167406184cf00a203e49be81c101f6533428e853b0b8e01a4248802e81f7086c0cd8169288903d628580a4806f015c028833b024600da078c04f009a0164066936306120852052c097014903962cd8ce8814b133c07a408381021a9c109402f805e115444087fd0fe2029404140e38386041a06bc0bb0122012205dd15b012202ea014c1c30051027e04c836106d2102204cc08f019901ee19f832d00b22d3a036c02b17ea1e8c3d38bf317e2058c0b7401180c61344028801111c601ec02280b3035a01b404c93bd01ca064c07d407b81ae0044078819300d9004603184d100a2015c04f806d01e2004402280d900f6033c08b80b3035a1adca5a833f036e055c071409f80c600840e6809f00a6047c03c808b044610ec2b3811a823f018c2688051008a02cc0d6806d01320394ace411b842e446a05dc641017503ee96d80fa81e303c40f340d789a2004206ac0d701aa01da01ac0350496079a08bc051008a030c088c0d9019e0344059407b80a2011406180d9019e0874103807a81f7030c07ac0cf030503be10f817281db0d6c0f5850881d703cc89f824f06e603d407d859081cb0cac08b8111037a01dc0ef820081c7086435480de81c3094407080eb00b230345fa8bb101ca038c02e8c49183e310c3898579062a0f4c09040eb819e01ea062c19d05b22eda002c32d016a011406b80b300ee0014079835b018a12dc1d3408d811a0602074c0c9016a0d0206cc051008a030c0a940d180f61064006405980b20502066c05901a101e602c80cc801b01e4006407b80f6003203bc077001901fe03f800c81af04e400640d584620032067c4a70019032e09d800c8187030c0064045808a003202fc05f00c903161938184818305240bd401180c60042058c05702e101be037819c814f052459f407581b201d2038c07103f902262748088814b02448fd40a38f6a1e0204ed0a90025025ea7f801280f3011403c407b808a01ea03bc04500ed02562748602812713a453d40918446004a03ec40100530d84083401380ca1244045806300524d14009808b00ca018c01480730922024c048807d027e23dc09880951736032a04ad5730aca56aa049c165002601cc2aa849b0436022c031802903b2015c267862301260de40e8816702da04c403081b2812718cc18b4091805206cc0bc813e8117004c0c0808b011b1abc10d408b8026126c0d14075802a035c0f44071814e0222009c07109a201d40098011011501c60388028807305b401c407180e203a203ac06300ea03a4032848d011a00d456c408d8c820192009c013026101d603180288027004c0744071a5020192009c06500264a04014403da93a55d405b401389a2018c070805900ca113400980cb019a00f4322843b17d9014e029808c80cb00840a340618322290c22b816901bd00961ef83dd061200ca008c05900a201b40f3953100260074a9c81ff00c2009435b817703ea01940d981b100e210cc008407180d20dcc0754065804a07d40f3806d0d6e05dc05a80592a62004c00e806100a254e40ff8187004201c403280af04460122032c05900c901c601281f503ce01b435b8177016a0164a988013003a0184028953903fe0044032c1eb02b20fca008c013003a009428381f503ce01b435b817700b254c40308187004201640088129015d009606f805903ce54c4009801d00c20144a9c81ff01c2092c0368165039618a4012819503e201c4032879d04462fac804809117d22f842d986f72dea0e4ca3c830080e318a40c180e102ca15e4032879d04462f843348bf0804b18a40c18187018a01640f395310026007403080512a7207fc125806d02ca015c010807500e2019407d857901360274166820301d6009203ac051012e02fc10e81ad03b60cf4194809b01de06e2038c62903061224028809700b2079ca988013003a0184a9c8187049601b40b28057002a013c55f80d1013603d413b8341013a1c9c03281d10126025411180c080cb06cc010922d027a074c093406180a2058c928877923e61ddc35b870d0136023c06880a30439009691686e7050e464a009c061031212240289531031a07fc010818700b2188c2d781e7049601b40b281d100ca004c03a85930b3e16742e480cf01be025c0da816b00e205443ce81550aba005c0278727004a056408d8585071e07dc30a8639118620441118687031e) (ReplayFast.packedGroup 6 0x2cc0f281ba80b3001c023871f0032004402b80510f3a083c02c803d008203a202cc71f00ae045c0038051004e014c008820f01920594023879d00361c7c00a805700b2023c07681a106820f7420180b680b3001c3ce8051003600540298011041e0594023871f003202e402c837307b90166003808b00a2032402b837701d2003c0ba915322aa1df407040478f3a014400d8015008e00dc2bf8503000e0da41b5807f0f3a014400d809100d9011e1af872d06d20c9c3ce80510032009c0088021007a1e5c36e80330c9a4d8c35980be805f1e741ee89e10061006e1b280e28033001c00a8027002201443ce861d0032057c10780651782038c1b283fe802b001c013805300220f341eb80150c3a057c1078bbb17821ea43d88bcb01462f1a00ac053004e0f041eb83cd0022016c003879d00a200ec259804700c2008431685030a021024016816f0dba0054089836b00b100560ad8589005e005400d80bf288a086a030c05700a20114088405b800e01440b1879d004e014c1e6803b02de011c1eb805708120fdc08b800700a2004410780c90a0e058c3b786cf00d605bc40689ef01be02d404686651ac6157402d858c80a71e74025800700a21e74030806709a2014c040406781e6009a032c61d080d0186003879d0216004416c819d0061016e089836700b1012e00387788093001c1e983d70356015c390873b01121dbc05a87910e161c241a08033020a0d9c3724047800e1b2c36a876e8083103409280b6807754041dd80b6806f00dc61a8c330f4230b201bc03718da1ebc62c40378f461ea462b403197962eec3d18bc8805f001c0b282fe801b032c006402d80ae1c7c1b48099022d009e0168c0d005e2fec3d187a90f4e302c6018c092386160c2838026805f00b460680510f3a038c014836306ca009c60487a50a0e300a016c0510f3a00b400ec01d010100b6028879d0a0200b45fd807d01c60d8c013402d800e140c60187b10f5e30240518c0a804f2e9c5ef8bfd00ba01fa00ec05100e21e440be86b30bfa02da00cc00700dd002e1968339020d001e00580070f3a037a005c011003a00d431184cf00420524003879d009600bc0058083013e00640168027006500b600380190f3a012cb2f845f139e02445da81770091009e0038623006a012c00581490f3a133c0418019003a027c0c4802f00ae00841eb810908121c7c2bc8585018257244e780ba8033300c60687a50f521e846048bfb025e302a005c0f9003a0084285803100160064017802101f2012c0138031003a142c02d96130c46133c02b8b4f0182273c00580350292001c3ce8037008201cc07a80fb02d2156c2aa83b1031603bc65a802d2a7e471c066803b0e0e0f6a018c0350062012a01bc0270a160084017801d006a188c003804b001601e401b80bc804f142c010802f003a188c0258033004e002c02d8b4f0122011c31184cf00ae030400c800700e603ec0b4855b0aaa32d4a9f804880b7007400580190c46133c02b804b00b6076403980fb0ab60184060802d00b1006631184cf00ae084c2cd8093003203942a986892a7e02c202dc021005e012c023c0b9006f012c00bc09d2281002e31184cf0292001c3ce804b0d4e1aac0ae8213043616747cd801700160cdc19381af00b2005429d81912ad9009e2858623099e00840a480070f3a05140ef8027006e1c8435386ab02ba084cb04859d002e03fc087403783be188c003803706ce26ac1b480690b221db4057402f809603e400e80350c46008400380650a1602442488067005e01e402380a51ade05140ef803713560da402d40378c46133c02b804b019a0cf410581bf01820e0401b4047800e188c01a802f00f200840258d65028a077c01380c7019a029c027820b037e05341c08037040a011a01bc33d066a01ec06d803680f70cd4311804b00f600dc08c80e4818f26ac1b48446804f188c2678057008207640398061004e030408c40a58096024400387a905724f3c42040799b7e01e46e4402f8c46133c0a480070f3a1a9c355815d0426086c2ce802f002d01e63d287a90f4237146d8812f1b8d019e01a804b006601e469440658c46029200ec04b002600d407980070f3a042c00e850b0042031c6d8804b01a6019403380f12079019e003879d0216188c6d984cf02921d646dc8163038a1dc44ce870100ce11142c3815d03da0372069c4910095031e003804b012e078a00ec0f3000e1e7408580350c46133c0a4804b0116020c6018c0d0f520f22003c021000e025c0254007800e012c0099149031a02e404e92a922821fec01f821b117e1adc8a286592e9a451a003d1490096004c003801d08ae01440e8817f017244d4954809d0ff61fcc8a0883b102a010406340078096004c00881d12172273c05c800701a6024404e92a9243a45043f98283007e20540cd86c322890196032804b044601e421d8d3105722104998972881f3004c02540f584361a9406f40f184ce3dd2075c0110171036e02b859b0c32024c06d40d7805202445d240bb81222ed205cc021012e4072053c2070199019e0278045286e2d4c1ad80cc808f1adc26780570292019c0b180a70ee2011c38f8921018200b2023c149099e019c0b186b7014e1dc40c180c300ae02bc02385910b0e533406081150dc600b402c81912b3502be26781830186))) (q (ReplayFast.packedGroup 5 0x33c0684005800a002e0a58013001d001600280070042002c00680a92285003600582652b8223643fe8a8701d500160618015010e03cc0068007001600540028179010e030c132910e800b001c208800b002a021c061804500a206b402b802104ca007c791914322aa03cc01c81d101d2031400380c9008a02d4165800501aa2b6c0e4401580223afc007c057022d002e00580510186011405980d91e263c44007848901a1003e008901b04a2008448191348017004401091351702406a001c0070006018c0618021017205fc04b94270ffd000e01a80070016000c006802700a21e740078029148e006c3ce801d01220fc2007c007002a002c001802700a21e740088019001e1de41eb802300ea187420485790b0a041200cc00b0f3a00642bf8037003b1404028801c802b002c013879d06e60054015801980a21e740908501003900561e2810a801700440038003004e01443ce800b0036005400c8075004a160c2be803703ba4abc081402b800e4aba012c00300a2002c3ce801b002a006403a8027004a00dc2ba83730006014403a8100804b001c0ee92af01f900660038003004e1e7430e8037097607749578ce90ac615c408240158f3a002c001800d004e003c00a861d0976019c0168019004a15c40568094804b00b438f80570042014409a80b50f2a00cc0868309013500660038021012e509c6208baf00ba2fca00ac0070e3e015c010805100ea00f405a8041026a1e5c07980332bbe0bc42ba85631426043435981a702a5002e001802700ae01443ce800b0e420054040803d016a010409a879701e61b7caef80550a061acc2c7811d016d005600587210006009c02b80510f3a1874033801502ee070c04283c5026a02ac2c785ff01650056001879d0016019c0d4861d004e003c02891c9004a00542ff858f01ee161a00ac0a103c202da007c05100760124025400b800e000c01380510f3a002c00784090c3a0774957850300ea01ac081400f879a042a005c003001a015c028879d07ce04840e18085001600a409a800f07e10036067800c8007001c00c802100a21e740018015010200f402087970dbe0e8c280808d0a06533200ac003002a01443ce812101c600a41b183f1012201da007c05d01ad000e0038019002a009c029801100a21e7438f801b008e016401780370062160c2bf8575077e0f440cb8003029e06b42078045024a00b401580b9001e01343d18c472dfe2eba001c00700a200440cb80c900ae0d040278002809b307c5d880e7189100be0038059008e1e74028801b0e3e006400a802700a6004402b803d016a010401980e90682065c026802f017e) (q (ReplayFast.packedGroup 2 0x2c0028043000e000c128802122862a1c3fb87ef0ff6282c3f98f151e3245241c2800d007e451435b914712e251b4221800908820e643aa805e801b008400b400181b2014406180450166015c01080011e360032000c0cf0006001c00580510186011405980d900ae034479982891e46000435b8f2a801b) (ReplayFast.packedGroup 0 0x40098011017203c400080eb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41066 : (runProg 6 (evenMask 217) (s41066,get4 s41066 0) p41066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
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
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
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
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h54 h66 h80 h85 h104 h108 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z6916,(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4232,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1586 91),(R Z4805 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2429,Z5550,Z2429,Z2429⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,(R (R Z7081 u16 16) u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1147 u118 118),Z4386,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1813,Z5057,Z1813,Z1813⟩,⟨(R (R u52 Z2669 52) u56 56),Z5850,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R Z509 u66 66),Z3866,Z7341,(R Z509 u66 66)⟩,⟨Z1332,Z4544,Z1332,Z1332⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5182,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2973 121),(R (R Z6234 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z702,Z4084,Z7646,Z702⟩,⟨(R Z1498 u85 85),Z4686,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2267 108),Z5406,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3233,Z6726,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z6940 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u52 Z1005 52),Z4276,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1631 u16 16),(R Z4838 u8 8),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u104 Z2469 104),Z5656,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z320,Z3713,Z7143,Z320⟩,⟨(R Z1197 u85 85),Z4428,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5085,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2829 u53 53) u56 56),(R (R Z5972 u16 16) u80 80),(R (R Z2829 u53 53) u56 56),(R (R Z2829 u53 53) u56 56)⟩⟩,⟨⟨Z560,Z3963,(R (R Z7406 u16 16) u80 80),Z560⟩,⟨(R u27 Z1372 27),Z4578,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2134,Z5292,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6326 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4122,Z7740,Z739⟩,⟨Z1514,Z4732,Z1514,Z1514⟩,⟨(R u101 Z2311 101),Z5437,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3267,Z6762,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,Z6986,(R u1 Z92 1)⟩,⟨(R u21 Z1044 21),Z4312,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4866 u8 8),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u54 (R u52 Z2553 52) 54),Z5736,(R u54 (R u52 Z2553 52) 54),(R u54 (R u52 Z2553 52) 54)⟩⟩,⟨⟨Z385,Z3758,(R (R Z7200 u16 16) u80 80),Z385⟩,⟨Z1232,Z4468,Z1232,Z1232⟩,⟨(R u101 Z1898 101),Z5105,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),Z6046,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4004 u8 8),(R (R Z7444 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1393 91),Z4612,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2159 108),Z5334,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3138 121),Z6398,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4156,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1535,(R Z4761 u8 8),Z1535,Z1535⟩,⟨(R Z2354 u38 38),Z5467,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u120 Z3298 120),Z6800,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3593,(R (R Z7038 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1107,Z4348,Z1107,Z1107⟩,⟨Z1759,(R Z4893 u8 8),Z1759,Z1759⟩,⟨(R Z2641 u116 116),Z5776,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z459,Z3822,Z7264,Z459⟩,⟨Z1248,Z4508,Z1248,Z1248⟩,⟨(R u37 Z1972 37),Z5155,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),Z6122,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z669,(R Z4040 u8 8),Z7502,Z669⟩,⟨(R u91 Z1425 91),Z4648,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2251 108),Z5372,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3187,Z6566,Z3187,Z3187⟩⟩,⟨⟨Z911,Z4198,Z911,Z911⟩,⟨Z1551,(R Z4786 u8 8),Z1551,Z1551⟩,⟨Z2381,Z5493,Z2381,Z2381⟩,⟨Z3331,Z6854,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z6921,(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z4246,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),(R Z4810 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2433,Z5578,Z2433,Z2433⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3649,Z7089,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1154,Z4396,Z1154,Z1154⟩,⟨Z1818,Z5067,Z1818,Z1818⟩,⟨(R u101 Z2738 101),Z5855,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3875,Z7353,(R u27 Z518 27)⟩,⟨Z1350,Z4552,Z1350,Z1350⟩,⟨(R u104 Z2055 104),Z5191,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2977 121),Z6286,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,Z4094,Z7655,Z706⟩,⟨Z1502,Z4692,Z1502,Z1502⟩,⟨(R u108 Z2271 108),Z5411,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3240,Z6734,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z6947,(R u1 Z36 1)⟩,⟨Z1018,Z4284,Z1018,Z1018⟩,⟨Z1641,(R Z4847 u8 8),Z1641,Z1641⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5671,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3719,Z7174,(R (R Z324 u5 5) u8 8)⟩,⟨Z1201,Z4438,Z1201,Z1201⟩,⟨(R u37 Z1879 37),Z5089,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2836 120),Z5990,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z3980 u8 8),(R (R Z7424 u16 16) u80 80),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1380 91),Z4586,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2140 u44 44),Z5317,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3075 u44 44),(R (R Z6342 u16 16) u80 80),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z764,Z4130,Z7761,Z764⟩,⟨Z1518,(R Z4740 u8 8),Z1518,Z1518⟩,⟨(R u101 Z2320 101),Z5448,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3274,Z6773,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,Z6996,(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4320,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4875 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2577,Z5751,Z2577,Z2577⟩⟩,⟨⟨(R u104 Z392 104),Z3764,Z7206,(R u104 Z392 104)⟩,⟨(R u120 Z1236 120),Z4476,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1903 101),Z5116,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2929 57),Z6060,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4012 u8 8),(R (R Z7452 u16 16) u80 80),(R Z639 u5 5)⟩,⟨(R u27 Z1397 27),Z4620,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2168,Z5341,Z2168,Z2168⟩,⟨(R u121 Z3149 121),Z6472,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4166,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1539,(R Z4766 u8 8),Z1539,Z1539⟩,⟨Z2362,Z5472,Z2362,Z2362⟩,⟨Z3303,Z6820,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z172,Z3602,Z7052,Z172⟩,⟨(R u54 Z1113 54),Z4360,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1763 u66 66),(R Z4901 u8 8),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2646,Z5781,Z2646,Z2646⟩⟩,⟨⟨Z478,Z3830,(R (R Z7295 u16 16) u80 80),Z478⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4516,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5165,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2945 121),Z6134,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z677,(R Z4048 u8 8),Z7516,Z677⟩,⟨(R u91 Z1429 91),Z4656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2255 108),Z5377,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3197,Z6666,Z3197,Z3197⟩⟩,⟨⟨Z918,Z4208,Z918,Z918⟩,⟨(R u27 Z1558 27),(R Z4790 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2392,Z5498,Z2392,Z2392⟩,⟨Z3341,(R (R Z6886 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,Z6927,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z979 91),Z4256,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,(R Z4820 u8 8),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u44 44),Z5591,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z287,Z3663,Z7119,Z287⟩,⟨(R u21 Z1164 21),Z4410,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u52 Z1834 52),Z5074,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),Z5862,(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3881,Z7368,(R u91 Z544 91)⟩,⟨Z1354,Z4560,Z1354,Z1354⟩,⟨(R u57 Z2067 57),Z5214,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),(R (R Z6306 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z716,Z4102,Z7691,Z716⟩,⟨Z1506,Z4704,Z1506,Z1506⟩,⟨(R u108 Z2275 108),Z5424,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3257,Z6748,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,Z6971,(R u1 Z40 1)⟩,⟨Z1029,Z4292,Z1029,Z1029⟩,⟨(R Z1653 u80 80),(R Z4856 u8 8),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2523 121),Z5696,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z347,Z3743,Z7186,Z347⟩,⟨Z1212,Z4448,Z1212,Z1212⟩,⟨(R u101 Z1890 101),Z5093,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2840 120),Z6022,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z3988 u8 8),(R (R Z7432 u16 16) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z4592,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2147 108),Z5321,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3100 u116 116),(R (R Z6347 u16 16) u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z770,Z4140,Z7835,Z770⟩,⟨Z1527,(R Z4750 u8 8),Z1527,Z1527⟩,⟨Z2335,Z5454,Z2335,Z2335⟩,⟨Z3283,(R (R Z6783 u16 16) u80 80),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,Z7004,(R u65 Z127 65)⟩,⟨(R u21 Z1098 21),Z4328,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1728,(R Z4883 u8 8),Z1728,Z1728⟩,⟨(R (R Z2590 u116 116) u118 118),Z5758,(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨Z406,Z3811,Z7238,Z406⟩,⟨(R u120 Z1240 120),Z4486,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5133,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2933 121),Z6068,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4020 u8 8),(R (R Z7460 u16 16) u80 80),(R Z644 u5 5)⟩,⟨(R u27 Z1401 27),Z4628,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2195 u44 44),Z5360,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u54 Z3160 54),Z6512,(R u54 Z3160 54),(R u54 Z3160 54)⟩⟩,⟨⟨Z897,Z4178,Z897,Z897⟩,⟨Z1543,(R Z4774 u8 8),Z1543,Z1543⟩,⟨Z2368,Z5479,Z2368,Z2368⟩,⟨(R u120 Z3307 120),Z6830,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z184,Z3616,(R (R Z7068 u16 16) u80 80),Z184⟩,⟨Z1133,Z4368,Z1133,Z1133⟩,⟨Z1787,Z4939,Z1787,Z1787⟩,⟨(R u52 Z2655 52),Z5788,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z492,Z3854,(R (R Z7301 u16 16) u80 80),Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4524,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1996 101),Z5172,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2949 57),(R (R Z6174 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z681,Z4058,Z7529,Z681⟩,⟨(R u21 Z1455 21),Z4668,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2259 108),Z5383,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3206 u118 118),Z6715,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z927,Z4216,Z927,Z927⟩,⟨(R u27 Z1565 27),(R Z4796 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,Z5507,Z2406,Z2406⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R (R Z6934 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z989,Z4266,Z989,Z989⟩,⟨(R Z1627 u16 16),(R Z4827 u8 8),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u104 Z2463 104),Z5606,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R Z296 u66 66),Z3670,Z7135,(R Z296 u66 66)⟩,⟨Z1193,Z4418,Z1193,Z1193⟩,⟨Z1848,Z5080,Z1848,Z1848⟩,⟨(R (R u54 (R Z2779 u38 38) 54) u56 56),Z5963,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3886,(R (R Z7400 u16 16) u80 80),(R u91 Z554 91)⟩,⟨Z1358,Z4566,Z1358,Z1358⟩,⟨(R u121 Z2106 121),Z5221,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6311 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z720 u80 80),Z4114,Z7721,(R Z720 u80 80)⟩,⟨Z1510,Z4724,Z1510,Z1510⟩,⟨(R u37 Z2291 37),Z5429,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3262,Z6754,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z6977,(R u1 Z44 1)⟩,⟨(R Z1038 u116 116),Z4304,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1657 u80 80),(R Z4860 u8 8),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2541,Z5715,Z2541,Z2541⟩⟩,⟨⟨Z352,Z3750,(R (R Z7192 u16 16) u80 80),Z352⟩,⟨(R (R Z1227 u8 8) u56 56),Z4460,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1894 101),Z5099,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2894 120),(R (R Z6041 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z605,(R Z3996 u8 8),(R (R Z7438 u16 16) u80 80),Z605⟩,⟨(R u91 Z1389 91),Z4600,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2155 108),Z5326,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3118 57),Z6364,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4148,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1531,(R Z4754 u8 8),Z1531,Z1531⟩,⟨Z2348,Z5462,Z2348,Z2348⟩,⟨Z3293,(R (R Z6791 u16 16) u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z7025,Z141⟩,⟨(R u54 (R u21 Z1102 21) 54),Z4336,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1737 u38 38),(R Z4888 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z5771,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7252,(R u65 Z437 65)⟩,⟨Z1244,Z4494,Z1244,Z1244⟩,⟨Z1958,Z5150,Z1958,Z1958⟩,⟨(R u121 Z2937 121),Z6098,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,(R Z4028 u8 8),(R (R Z7481 u16 16) u80 80),Z656⟩,⟨(R u91 Z1421 91),Z4640,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2203 108),Z5365,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u54 Z3173 54),Z6548,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z906,Z4186,Z906,Z906⟩,⟨Z1547,(R Z4781 u8 8),Z1547,Z1547⟩,⟨Z2377,Z5487,Z2377,Z2377⟩,⟨Z3322,Z6846,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3633,(R (R Z7073 u16 16) u80 80),(R Z189 u66 66)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4376,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1800,Z5020,Z1800,Z1800⟩,⟨(R u52 Z2662 52),Z5814,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z501,Z3861,Z7309,Z501⟩,⟨Z1324,Z4532,Z1324,Z1324⟩,⟨(R u101 Z2000 101),Z5177,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2953 57),Z6187,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z691,Z4072,Z7555,Z691⟩,⟨Z1483,Z4674,Z1483,Z1483⟩,⟨(R u108 Z2263 108),Z5401,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3210 u118 118),Z6720,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z934 u66 66),Z4224,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u27 Z1572 27),(R Z4801 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2418,Z5521,Z2418,Z2418⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R (R Z6917 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4234,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),(R Z4806 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,Z5567,Z2430,Z2430⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,Z7084,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z4388,Z1148,Z1148⟩,⟨Z1814,Z5063,Z1814,Z1814⟩,⟨(R (R u52 Z2670 52) u56 56),Z5851,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R Z510 u66 66),Z3868,Z7343,(R Z510 u66 66)⟩,⟨Z1344,Z4546,Z1344,Z1344⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5184,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2974 121),(R (R Z6236 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z703,Z4086,Z7647,Z703⟩,⟨(R Z1499 u85 85),Z4688,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2268 108),Z5407,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3234,Z6729,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R (R Z6941 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u52 Z1008 52),Z4278,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1632 u16 16),(R Z4842 u8 8),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z5661,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3715,Z7158,(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4430,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 Z1857 104),Z5086,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2830 u53 53) u56 56),Z5974,(R (R Z2830 u53 53) u56 56),(R (R Z2830 u53 53) u56 56)⟩⟩,⟨⟨Z565,(R Z3974 u8 8),(R (R Z7409 u16 16) u80 80),Z565⟩,⟨(R u27 Z1377 27),Z4580,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2135,Z5301,Z2135,Z2135⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6328 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4124,Z7754,(R Z747 u16 16)⟩,⟨Z1515,(R Z4733 u8 8),Z1515,Z1515⟩,⟨(R u101 Z2313 101),Z5441,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3268,(R (R Z6764 u16 16) u80 80),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,Z6990,(R u1 Z101 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4314,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4867 u8 8),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u54 (R u52 Z2554 52) 54),Z5737,(R u54 (R u52 Z2554 52) 54),(R u54 (R u52 Z2554 52) 54)⟩⟩,⟨⟨(R u104 Z386 104),Z3760,(R (R Z7201 u16 16) u80 80),(R u104 Z386 104)⟩,⟨Z1233,Z4470,Z1233,Z1233⟩,⟨(R u101 Z1899 101),Z5109,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),Z6048,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z618,(R Z4006 u8 8),(R (R Z7447 u16 16) u80 80),Z618⟩,⟨Z1394,Z4614,Z1394,Z1394⟩,⟨Z2160,Z5335,Z2160,Z2160⟩,⟨(R u121 Z3142 121),Z6450,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4160,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1536,(R Z4762 u8 8),Z1536,Z1536⟩,⟨(R Z2355 u38 38),Z5468,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u120 Z3299 120),Z6801,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3595,Z7041,(R Z164 u8 8)⟩,⟨(R u54 Z1108 54),Z4350,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1760 u66 66),(R Z4895 u8 8),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2642 u116 116),Z5777,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z471,Z3823,Z7281,Z471⟩,⟨Z1254,Z4510,Z1254,Z1254⟩,⟨(R u37 Z1973 37),Z5156,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),Z6126,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,(R Z4042 u8 8),Z7506,Z670⟩,⟨(R u91 Z1426 91),Z4650,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2252 108),Z5373,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3188,Z6580,Z3188,Z3188⟩⟩,⟨⟨Z913,Z4200,Z913,Z913⟩,⟨Z1552,(R Z4787 u8 8),Z1552,Z1552⟩,⟨Z2382,Z5494,Z2382,Z2382⟩,⟨Z3333,Z6855,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,Z6922,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4250,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),(R Z4811 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,Z5580,Z2434,Z2434⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3651,Z7108,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1156,Z4398,Z1156,Z1156⟩,⟨(R u52 Z1821 52),Z5070,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2740 101),Z5856,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3876,Z7356,(R u27 Z522 27)⟩,⟨Z1351,Z4554,Z1351,Z1351⟩,⟨(R u120 (R u104 Z2056 104) 120),Z5192,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u121 Z2978 121),Z6288,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z707,Z4096,Z7673,Z707⟩,⟨Z1503,Z4698,Z1503,Z1503⟩,⟨(R u108 Z2272 108),Z5415,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3241,Z6737,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z6948,(R u1 Z37 1)⟩,⟨Z1021,Z4286,Z1021,Z1021⟩,⟨Z1643,(R Z4849 u8 8),Z1643,Z1643⟩,⟨(R u57 Z2490 57),Z5691,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z326 u5 5),Z3722,Z7177,(R Z326 u5 5)⟩,⟨Z1202,Z4442,Z1202,Z1202⟩,⟨(R u37 Z1882 37),Z5090,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2837 120),Z5992,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z3982 u8 8),(R (R Z7425 u16 16) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1381 91),Z4587,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2143 u44 44),Z5318,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u108 Z3090 108),(R (R Z6344 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z765,Z4134,Z7768,Z765⟩,⟨Z1519,(R Z4741 u8 8),Z1519,Z1519⟩,⟨(R u101 Z2322 101),Z5451,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3276,(R (R Z6779 u16 16) u80 80),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z6999,(R u65 Z118 65)⟩,⟨Z1095,Z4322,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4876 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2587,Z5752,Z2587,Z2587⟩⟩,⟨⟨(R u104 Z395 104),Z3794,Z7209,(R u104 Z395 104)⟩,⟨(R u120 Z1237 120),Z4478,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u101 Z1904 101),Z5127,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2930 121),Z6062,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4014 u8 8),(R (R Z7455 u16 16) u80 80),(R Z640 u5 5)⟩,⟨(R u27 Z1398 27),Z4622,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2170,Z5350,Z2170,Z2170⟩,⟨(R u121 Z3150 121),Z6486,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z883,Z4168,Z883,Z883⟩,⟨Z1540,(R Z4767 u8 8),Z1540,Z1540⟩,⟨Z2365,Z5473,Z2365,Z2365⟩,⟨(R u120 Z3304 120),Z6823,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z173,Z3613,(R (R Z7053 u16 16) u80 80),Z173⟩,⟨(R u54 Z1114 54),Z4362,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1765,(R Z4902 u8 8),Z1765,Z1765⟩,⟨(R u52 Z2649 52),Z5782,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z485,Z3833,(R (R Z7296 u16 16) u80 80),Z485⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4518,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5166,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2946,Z6162,Z2946,Z2946⟩⟩,⟨⟨Z678,Z4050,Z7522,Z678⟩,⟨(R u91 Z1430 91),Z4662,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2256 108),Z5379,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3200,Z6672,Z3200,Z3200⟩⟩,⟨⟨Z920,Z4210,Z920,Z920⟩,⟨(R u27 Z1559 27),(R Z4792 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2398,Z5500,Z2398,Z2398⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,Z6930,(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z4258,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1608,(R Z4821 u8 8),Z1608,Z1608⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5596,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z289,Z3665,Z7122,Z289⟩,⟨Z1180,Z4412,Z1180,Z1180⟩,⟨(R (R Z1840 u40 40) u44 44),Z5076,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),Z5872,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3882,Z7383,(R u91 Z546 91)⟩,⟨Z1355,Z4562,Z1355,Z1355⟩,⟨(R u121 Z2093 121),Z5215,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R Z6308 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z717,Z4104,Z7695,Z717⟩,⟨Z1507,Z4706,Z1507,Z1507⟩,⟨Z2276,Z5425,Z2276,Z2276⟩,⟨Z3258,(R (R Z6749 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z6972,(R u1 Z41 1)⟩,⟨Z1032,Z4294,Z1032,Z1032⟩,⟨Z1654,(R Z4857 u8 8),Z1654,Z1654⟩,⟨(R u121 Z2525 121),Z5700,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z348,Z3746,(R (R Z7188 u16 16) u80 80),Z348⟩,⟨(R (R Z1224 u8 8) u56 56),Z4450,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1891 101),Z5095,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2841 120),Z6026,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z593,(R Z3990 u8 8),(R (R Z7433 u16 16) u80 80),Z593⟩,⟨(R u91 Z1385 91),Z4594,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2148,Z5322,Z2148,Z2148⟩,⟨Z3105,(R (R Z6348 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z771 u80 80),Z4142,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1528,(R Z4751 u8 8),Z1528,Z1528⟩,⟨Z2341,Z5457,Z2341,Z2341⟩,⟨(R Z3285 u56 56),(R (R Z6784 u16 16) u80 80),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7007,(R u65 Z129 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z4330,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1733 u38 38),(R Z4884 u8 8),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2591 u116 116),Z5759,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3813,Z7242,(R u1 Z411 1)⟩,⟨Z1241,Z4488,Z1241,Z1241⟩,⟨(R u101 Z1936 101),Z5135,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2934 121),Z6078,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,(R Z4022 u8 8),(R (R Z7474 u16 16) u80 80),Z645⟩,⟨(R u27 Z1402 27),Z4630,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2197 108),Z5361,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3161,Z6516,Z3161,Z3161⟩⟩,⟨⟨Z898,Z4180,Z898,Z898⟩,⟨Z1544,(R Z4776 u8 8),Z1544,Z1544⟩,⟨Z2371,Z5480,Z2371,Z2371⟩,⟨(R u120 Z3308 120),Z6833,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z185,Z3619,(R (R Z7070 u16 16) u80 80),Z185⟩,⟨Z1135,Z4370,Z1135,Z1135⟩,⟨Z1788,Z4950,Z1788,Z1788⟩,⟨(R u52 Z2656 52),Z5796,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z495,Z3858,(R (R Z7302 u16 16) u80 80),Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4526,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1997 101),Z5173,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2950 57),(R (R Z6175 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z688,Z4060,Z7533,Z688⟩,⟨(R u21 Z1461 21),Z4670,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2260 108),Z5388,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3207,(R (R Z6716 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z930 u66 66),Z4218,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u27 Z1566 27),(R Z4797 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2412,Z5508,Z2412,Z2412⟩,⟨Z3372,(R (R Z6902 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,(R (R Z6935 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u52 Z999 52),Z4270,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1628,(R Z4828 u8 8),Z1628,Z1628⟩,⟨Z2464,Z5616,Z2464,Z2464⟩⟩,⟨⟨Z297,Z3707,Z7136,Z297⟩,⟨Z1194,Z4422,Z1194,Z1194⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5081,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2806,(R (R Z5969 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3887,(R (R Z7401 u16 16) u80 80),(R u91 Z555 91)⟩,⟨(R u27 Z1363 27),Z4568,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2112,Z5266,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6312 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4116,Z7735,(R Z721 u80 80)⟩,⟨Z1511,Z4726,Z1511,Z1511⟩,⟨(R u101 Z2304 101),Z5430,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3263,Z6755,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z6980,(R u1 Z45 1)⟩,⟨(R Z1039 u116 116),Z4306,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1658 u80 80),(R Z4862 u8 8),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2544 52),Z5716,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z380,Z3752,(R (R Z7193 u16 16) u80 80),Z380⟩,⟨Z1228,Z4462,Z1228,Z1228⟩,⟨(R u101 Z1895 101),Z5100,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z6042 u16 16) u80 80),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3998 u8 8),(R (R Z7439 u16 16) u80 80),(R u108 Z606 108)⟩,⟨(R u91 Z1390 91),Z4602,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),Z5327,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3132 121),Z6366,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4150,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1532,(R Z4757 u8 8),Z1532,Z1532⟩,⟨(R Z2350 u38 38),Z5463,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3294,(R (R Z6792 u16 16) u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z149,Z3579,Z7026,Z149⟩,⟨(R u21 Z1103 21),Z4342,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1750,(R Z4889 u8 8),Z1750,Z1750⟩,⟨(R u52 Z2600 52),Z5772,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3818,Z7255,(R u65 Z441 65)⟩,⟨(R u120 Z1245 120),Z4502,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1969 37),Z5151,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),(R (R Z6110 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z665,(R Z4030 u8 8),(R (R Z7482 u16 16) u80 80),Z665⟩,⟨(R u91 Z1422 91),Z4642,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2205 108),Z5366,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u54 Z3175 54),Z6552,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z908,Z4188,Z908,Z908⟩,⟨Z1548,(R Z4782 u8 8),Z1548,Z1548⟩,⟨Z2378,Z5488,Z2378,Z2378⟩,⟨Z3325,Z6847,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3635,(R (R Z7076 u16 16) u80 80),(R Z190 u66 66)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4378,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1801,Z5039,Z1801,Z1801⟩,⟨(R u52 Z2663 52),Z5840,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z504,Z3862,Z7310,Z504⟩,⟨Z1329,Z4534,Z1329,Z1329⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5178,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u57 Z2954 57),Z6194,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4078,Z7559,(R Z694 u16 16)⟩,⟨(R Z1494 u85 85),Z4676,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2264 108),Z5402,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3211,Z6721,Z3211,Z3211⟩⟩,⟨⟨(R Z935 u66 66),Z4226,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1580 91),(R Z4802 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2420,Z5530,Z2420,Z2420⟩,⟨Z3378,Z6907,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,Z6918,(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z4242,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),(R Z4807 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,Z5572,Z2431,Z2431⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3644,Z7085,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1151 21),Z4390,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1815,Z5065,Z1815,Z1815⟩,⟨(R (R u52 Z2672 52) u56 56),Z5852,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R Z511 u66 66),Z3873,Z7347,(R Z511 u66 66)⟩,⟨Z1345,Z4548,Z1345,Z1345⟩,⟨(R u120 (R u104 Z2053 104) 120),Z5185,(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,⟨(R u121 Z2975 121),Z6254,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z704,Z4088,Z7650,Z704⟩,⟨Z1500,Z4690,Z1500,Z1500⟩,⟨(R u108 Z2269 108),Z5409,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3237,Z6731,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3465,(R (R Z6944 u16 16) u80 80),(R u65 Z33 65)⟩,⟨Z1010,Z4280,Z1010,Z1010⟩,⟨Z1634,(R Z4843 u8 8),Z1634,Z1634⟩,⟨(R u108 Z2473 108),Z5666,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3716,Z7162,(R (R Z322 u5 5) u8 8)⟩,⟨Z1199,Z4432,Z1199,Z1199⟩,⟨(R u108 Z1859 108),Z5087,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2833 120),Z5982,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z567,(R Z3976 u8 8),(R (R Z7410 u16 16) u80 80),Z567⟩,⟨(R u91 Z1378 91),Z4582,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2138 u44 44),Z5302,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6330 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z761,Z4126,Z7757,Z761⟩,⟨Z1516,(R Z4735 u8 8),Z1516,Z1516⟩,⟨(R u101 Z2316 101),Z5443,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3270,Z6767,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,Z6992,(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z4315,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4869 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2557 52),Z5741,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u104 Z389 104),Z3762,Z7204,(R u104 Z389 104)⟩,⟨(R u120 Z1234 120),Z4472,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z1901 101),Z5112,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2918 57),Z6054,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z621,(R Z4008 u8 8),(R (R Z7448 u16 16) u80 80),Z621⟩,⟨(R u27 Z1395 27),Z4616,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2161,Z5337,Z2161,Z2161⟩,⟨(R u121 Z3143 121),Z6454,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4162,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,(R Z4763 u8 8),Z1537,Z1537⟩,⟨Z2356,Z5470,Z2356,Z2356⟩,⟨Z3300,Z6805,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3596,Z7044,(R Z166 u8 8)⟩,⟨(R u54 Z1110 54),Z4352,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z1761 u66 66),(R Z4896 u8 8),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2644 u116 116),Z5778,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z472,Z3824,Z7282,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4512,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1974 37),Z5159,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z6128,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,(R Z4044 u8 8),Z7507,Z671⟩,⟨(R u91 Z1427 91),Z4652,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2253 108),Z5375,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3194,Z6594,Z3194,Z3194⟩⟩,⟨⟨Z914,Z4202,Z914,Z914⟩,⟨Z1553,(R Z4788 u8 8),Z1553,Z1553⟩,⟨Z2388,Z5496,Z2388,Z2388⟩,⟨Z3337,Z6869,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,Z6923,(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4252,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),(R Z4812 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,Z5584,Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3653,Z7112,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1157,Z4400,Z1157,Z1157⟩,⟨Z1822,Z5072,Z1822,Z1822⟩,⟨(R (R Z2748 u85 85) u118 118),Z5860,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R u27 Z531 27),Z3879,Z7360,(R u27 Z531 27)⟩,⟨Z1352,Z4556,Z1352,Z1352⟩,⟨(R u120 (R u104 Z2057 104) 120),Z5193,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z2979 121),(R (R Z6302 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z714,Z4098,Z7676,Z714⟩,⟨Z1504,Z4700,Z1504,Z1504⟩,⟨(R u108 Z2273 108),Z5417,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3245,Z6738,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z6949,(R u1 Z38 1)⟩,⟨Z1026,Z4288,Z1026,Z1026⟩,⟨Z1647,(R Z4852 u8 8),Z1647,Z1647⟩,⟨(R u121 Z2516 121),Z5693,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z334,Z3724,Z7178,Z334⟩,⟨Z1203,Z4444,Z1203,Z1203⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5091,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u120 Z2838 120),Z5994,(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3984 u8 8),(R (R Z7428 u16 16) u80 80),(R Z589 u44 44)⟩,⟨(R u91 Z1382 91),Z4588,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2144 108),Z5319,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u108 Z3094 108),(R (R Z6345 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z766,Z4136,Z7782,Z766⟩,⟨Z1520,(R Z4748 u8 8),Z1520,Z1520⟩,⟨Z2325,Z5452,Z2325,Z2325⟩,⟨Z3277,(R (R Z6781 u16 16) u80 80),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z7000,(R u65 Z125 65)⟩,⟨(R u21 Z1096 21),Z4324,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1712,(R Z4881 u8 8),Z1712,Z1712⟩,⟨(R (R Z2588 u116 116) u118 118),Z5754,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨(R u104 Z398 104),Z3799,Z7210,(R u104 Z398 104)⟩,⟨Z1238,Z4480,Z1238,Z1238⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5128,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 Z2931 121),Z6064,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4016 u8 8),(R (R Z7456 u16 16) u80 80),(R Z642 u5 5)⟩,⟨(R u27 Z1399 27),Z4624,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2193 u44 44),Z5353,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3155,Z6496,Z3155,Z3155⟩⟩,⟨⟨Z894,Z4170,Z894,Z894⟩,⟨Z1541,(R Z4769 u8 8),Z1541,Z1541⟩,⟨Z2366,Z5474,Z2366,Z2366⟩,⟨(R u120 Z3305 120),Z6824,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z175,Z3614,Z7056,Z175⟩,⟨(R u54 Z1115 54),Z4364,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1773,(R Z4903 u8 8),Z1773,Z1773⟩,⟨(R u52 Z2650 52),Z5786,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z488,Z3835,(R (R Z7297 u16 16) u80 80),Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4520,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5169,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2947 57),Z6166,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4052,Z7525,Z679⟩,⟨Z1446,Z4664,Z1446,Z1446⟩,⟨(R u108 Z2257 108),Z5380,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3203,Z6682,Z3203,Z3203⟩⟩,⟨⟨Z922,Z4212,Z922,Z922⟩,⟨(R u27 Z1560 27),(R Z4793 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,Z5501,Z2401,Z2401⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,Z6931,(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z4262,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1617,(R Z4823 u8 8),Z1617,Z1617⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5601,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R Z294 u66 66),Z3666,Z7128,(R Z294 u66 66)⟩,⟨Z1182,Z4414,Z1182,Z1182⟩,⟨(R u104 Z1845 104),Z5078,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),Z5954,(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3883,Z7387,(R u91 Z548 91)⟩,⟨Z1356,Z4563,Z1356,Z1356⟩,⟨(R u121 Z2096 121),Z5216,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,(R (R Z6309 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R Z718 u80 80),Z4110,Z7696,(R Z718 u80 80)⟩,⟨Z1508,Z4708,Z1508,Z1508⟩,⟨(R u37 Z2278 37),Z5426,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3259,Z6750,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,Z6973,(R u1 Z42 1)⟩,⟨Z1036,Z4296,Z1036,Z1036⟩,⟨(R Z1655 u80 80),(R Z4858 u8 8),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2529 121),Z5710,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z349,Z3747,(R (R Z7190 u16 16) u80 80),Z349⟩,⟨(R (R Z1225 u8 8) u56 56),Z4452,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1892 101),Z5096,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2858,Z6030,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z595 108),(R Z3992 u8 8),(R (R Z7434 u16 16) u80 80),(R u108 Z595 108)⟩,⟨(R u91 Z1387 91),Z4596,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2150,Z5324,Z2150,Z2150⟩,⟨(R u57 Z3106 57),Z6354,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4144,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1529,(R Z4752 u8 8),Z1529,Z1529⟩,⟨Z2342,Z5458,Z2342,Z2342⟩,⟨Z3291,(R (R Z6787 u16 16) u80 80),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z7008,(R u65 Z130 65)⟩,⟨(R u21 Z1100 21),Z4332,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1734 u38 38),(R Z4886 u8 8),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2592 u118 118),Z5760,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u1 Z417 1),Z3814,Z7248,(R u1 Z417 1)⟩,⟨(R u120 Z1242 120),Z4490,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z1938 101),Z5146,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2935 121),Z6080,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,(R Z4024 u8 8),(R (R Z7477 u16 16) u80 80),Z647⟩,⟨(R u27 Z1403 27),Z4632,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2198 108),Z5363,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u54 Z3166 54),Z6534,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z901,Z4182,Z901,Z901⟩,⟨Z1545,(R Z4777 u8 8),Z1545,Z1545⟩,⟨Z2374,Z5481,Z2374,Z2374⟩,⟨(R u120 Z3310 120),Z6842,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z187,Z3620,(R (R Z7071 u16 16) u80 80),Z187⟩,⟨Z1138,Z4372,Z1138,Z1138⟩,⟨Z1791,Z4964,Z1791,Z1791⟩,⟨(R u52 Z2657 52),Z5797,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z497,Z3859,(R (R Z7305 u16 16) u80 80),Z497⟩,⟨Z1307,Z4528,Z1307,Z1307⟩,⟨(R u101 Z1998 101),Z5175,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2951 57),(R (R Z6176 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z689,Z4062,Z7537,Z689⟩,⟨Z1470,Z4671,Z1470,Z1470⟩,⟨(R u108 Z2261 108),Z5391,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3208 u118 118),Z6717,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z932 u66 66),Z4220,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u27 Z1570 27),(R Z4798 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2414,Z5510,Z2414,Z2414⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3449,(R (R Z6936 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1001,Z4272,Z1001,Z1001⟩,⟨(R Z1629 u16 16),(R Z4836 u8 8),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5636,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨(R Z298 u66 66),Z3708,Z7139,(R Z298 u66 66)⟩,⟨(R Z1195 u85 85),Z4424,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 Z1851 104),Z5082,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2824,(R (R Z5970 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3888,(R (R Z7402 u16 16) u80 80),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),Z4570,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2117,Z5275,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6314 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z723 u80 80),Z4118,Z7736,(R Z723 u80 80)⟩,⟨Z1512,Z4728,Z1512,Z1512⟩,⟨(R u101 Z2307 101),Z5431,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3264,Z6758,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z6982,Z88⟩,⟨(R Z1040 u116 116),Z4308,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4863 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u54 Z2548 54),Z5732,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨Z382,Z3754,(R (R Z7196 u16 16) u80 80),Z382⟩,⟨Z1230,Z4464,Z1230,Z1230⟩,⟨(R u101 Z1896 101),Z5101,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z6043 u16 16) u80 80),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4000 u8 8),(R (R Z7442 u16 16) u80 80),(R u108 Z607 108)⟩,⟨(R u91 Z1391 91),Z4604,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2157 108),Z5328,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3136 121),Z6380,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,⟨Z1533,(R Z4758 u8 8),Z1533,Z1533⟩,⟨(R Z2351 u38 38),Z5465,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u120 Z3295 120),Z6794,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z161,Z3589,Z7029,Z161⟩,⟨(R u54 (R u21 Z1104 21) 54),Z4344,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1752,(R Z4891 u8 8),Z1752,Z1752⟩,⟨Z2632,Z5773,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3820,Z7259,(R u65 Z450 65)⟩,⟨(R u120 Z1246 120),Z4504,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u37 Z1970 37),Z5152,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),(R (R Z6112 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,(R Z4032 u8 8),(R (R Z7488 u16 16) u80 80),Z666⟩,⟨(R u91 Z1423 91),Z4644,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,Z5370,Z2222,Z2222⟩,⟨(R u54 Z3178 54),Z6562,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z909,Z4190,Z909,Z909⟩,⟨Z1549,(R Z4783 u8 8),Z1549,Z1549⟩,⟨Z2379,Z5491,Z2379,Z2379⟩,⟨Z3326,Z6850,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3637,(R (R Z7077 u16 16) u80 80),(R Z191 u66 66)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4382,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1811,Z5040,Z1811,Z1811⟩,⟨(R u52 Z2667 52),Z5841,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z506 u66 66),Z3863,Z7333,(R Z506 u66 66)⟩,⟨Z1330,Z4536,Z1330,Z1330⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5180,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 Z2955 57),Z6196,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4080,Z7566,(R Z695 u16 16)⟩,⟨(R Z1495 u85 85),Z4682,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2265 108),Z5403,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3219,Z6722,Z3219,Z3219⟩⟩,⟨⟨Z936,Z4228,Z936,Z936⟩,⟨(R u91 Z1584 91),(R Z4803 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2424,Z5540,Z2424,Z2424⟩,⟨Z3380,Z6908,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3390,Z6920,(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z4244,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),(R Z4808 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2432,Z5574,Z2432,Z2432⟩⟩,⟨⟨Z247,Z3645,Z7086,Z247⟩,⟨(R u21 Z1152 21),Z4394,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1817,Z5066,Z1817,Z1817⟩,⟨(R (R u52 Z2673 52) u56 56),Z5854,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨Z512,Z3874,Z7348,Z512⟩,⟨Z1347,Z4550,Z1347,Z1347⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5190,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2976 121),Z6276,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,Z4090,Z7654,Z705⟩,⟨Z1501,Z4691,Z1501,Z1501⟩,⟨(R u108 Z2270 108),Z5410,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3239,(R (R Z6733 u16 16) u80 80),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3488,(R (R Z6945 u16 16) u80 80),(R (R u65 Z34 65) u66 66)⟩,⟨Z1016,Z4282,Z1016,Z1016⟩,⟨Z1636,(R Z4846 u8 8),Z1636,Z1636⟩,⟨(R u104 Z2475 104),Z5669,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3718,(R (R Z7173 u16 16) u80 80),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),Z4434,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5088,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u120 Z2834 120),Z5986,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z579,(R Z3978 u8 8),(R (R Z7423 u16 16) u80 80),Z579⟩,⟨(R u91 Z1379 91),Z4584,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2139 u44 44),Z5315,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z3052,(R (R Z6332 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z763,Z4128,Z7758,Z763⟩,⟨Z1517,(R Z4736 u8 8),Z1517,Z1517⟩,⟨(R u101 Z2317 101),Z5445,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3271,Z6769,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z6995,(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4318,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4874 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u54 Z2560 54),Z5750,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z391,Z3763,Z7205,Z391⟩,⟨Z1235,Z4474,Z1235,Z1235⟩,⟨(R u101 Z1902 101),Z5115,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2924 57),Z6058,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z622,(R Z4010 u8 8),(R (R Z7451 u16 16) u80 80),Z622⟩,⟨(R u27 Z1396 27),Z4618,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2162,Z5338,Z2162,Z2162⟩,⟨(R u121 Z3144 121),Z6458,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4164,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,(R Z4765 u8 8),Z1538,Z1538⟩,⟨Z2361,Z5471,Z2361,Z2361⟩,⟨(R u120 Z3301 120),Z6819,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3598,Z7047,(R Z167 u8 8)⟩,⟨(R u54 Z1111 54),Z4358,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1762 u66 66),(R Z4897 u8 8),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2645 u116 116),Z5780,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z475,Z3825,(R (R Z7293 u16 16) u80 80),Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4514,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5162,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2944 121),Z6130,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z676,(R Z4046 u8 8),Z7512,Z676⟩,⟨(R u91 Z1428 91),Z4654,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2254 108),Z5376,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3196,Z6598,Z3196,Z3196⟩⟩,⟨⟨Z916,Z4204,Z916,Z916⟩,⟨(R u27 Z1554 27),(R Z4789 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2389,Z5497,Z2389,Z2389⟩,⟨Z3339,Z6872,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3434,Z6926,(R u1 Z17 1)⟩,⟨(R u91 Z977 91),Z4254,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1603,(R Z4816 u8 8),Z1603,Z1603⟩,⟨Z2438,Z5587,Z2438,Z2438⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3661,Z7113,(R (R Z272 u5 5) u38 38)⟩,⟨Z1158,Z4402,Z1158,Z1158⟩,⟨(R u52 Z1828 52),Z5073,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u54 Z2771 54),Z5861,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3880,Z7364,(R u91 Z541 91)⟩,⟨Z1353,Z4558,Z1353,Z1353⟩,⟨(R u104 Z2059 104),Z5213,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2980 121),(R (R Z6304 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z715,Z4100,Z7688,Z715⟩,⟨Z1505,Z4702,Z1505,Z1505⟩,⟨(R u108 Z2274 108),Z5420,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3251,Z6739,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z6953,(R u1 Z39 1)⟩,⟨Z1027,Z4290,Z1027,Z1027⟩,⟨Z1650,(R Z4853 u8 8),Z1650,Z1650⟩,⟨(R u121 Z2519 121),Z5695,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z343,Z3742,Z7182,Z343⟩,⟨Z1206,Z4446,Z1206,Z1206⟩,⟨(R u101 Z1889 101),Z5092,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2839 120),Z6006,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z3986 u8 8),(R (R Z7429 u16 16) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),Z4590,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2145 108),Z5320,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u108 Z3097 108),(R (R Z6346 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z768,Z4138,Z7789,Z768⟩,⟨Z1524,(R Z4749 u8 8),Z1524,Z1524⟩,⟨Z2329,Z5453,Z2329,Z2329⟩,⟨Z3280,(R (R Z6782 u16 16) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,Z7003,(R u65 Z126 65)⟩,⟨(R u21 Z1097 21),Z4326,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1726,(R Z4882 u8 8),Z1726,Z1726⟩,⟨(R (R Z2589 u116 116) u118 118),Z5755,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨(R Z400 u80 80),Z3810,Z7233,(R Z400 u80 80)⟩,⟨Z1239,Z4482,Z1239,Z1239⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5132,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 Z2932 121),Z6066,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4018 u8 8),(R (R Z7459 u16 16) u80 80),(R Z643 u5 5)⟩,⟨(R u27 Z1400 27),Z4626,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2194 u44 44),Z5357,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3158,Z6498,Z3158,Z3158⟩⟩,⟨⟨Z896,Z4172,Z896,Z896⟩,⟨Z1542,(R Z4770 u8 8),Z1542,Z1542⟩,⟨Z2367,Z5478,Z2367,Z2367⟩,⟨Z3306,Z6829,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z176,Z3615,Z7066,Z176⟩,⟨Z1132,Z4366,Z1132,Z1132⟩,⟨Z1786,Z4914,Z1786,Z1786⟩,⟨(R u52 Z2651 52),Z5787,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z491,Z3841,(R (R Z7298 u16 16) u80 80),Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4522,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1995 101),Z5171,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2948 57),(R (R Z6173 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,Z4054,Z7526,Z680⟩,⟨Z1447,Z4666,Z1447,Z1447⟩,⟨(R u108 Z2258 108),Z5381,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3205 u118 118),Z6688,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z924,Z4214,Z924,Z924⟩,⟨(R u27 Z1564 27),(R Z4794 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2403,Z5506,Z2403,Z2403⟩,⟨Z3353,Z6900,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R (R Z6932 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z985,Z4264,Z985,Z985⟩,⟨Z1621,(R Z4826 u8 8),Z1621,Z1621⟩,⟨(R u108 Z2462 108),Z5602,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z295 u66 66),Z3668,Z7131,(R Z295 u66 66)⟩,⟨Z1184,Z4416,Z1184,Z1184⟩,⟨(R u108 Z1846 108),Z5079,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z5958,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u91 Z550 91),Z3885,(R (R Z7399 u16 16) u80 80),(R u91 Z550 91)⟩,⟨Z1357,Z4564,Z1357,Z1357⟩,⟨(R u121 Z2100 121),Z5219,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6310 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4112,Z7699,(R Z719 u80 80)⟩,⟨Z1509,Z4722,Z1509,Z1509⟩,⟨(R u37 Z2285 37),Z5428,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3260,Z6752,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z6976,(R u1 Z43 1)⟩,⟨(R Z1037 u116 116),Z4302,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1656 u80 80),(R Z4859 u8 8),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2537,Z5714,Z2537,Z2537⟩⟩,⟨⟨Z350,Z3749,(R (R Z7191 u16 16) u80 80),Z350⟩,⟨(R (R Z1226 u8 8) u56 56),Z4458,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1893 101),Z5097,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6040,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3994 u8 8),(R (R Z7435 u16 16) u80 80),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),Z4598,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2154 108),Z5325,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z3112 57),Z6362,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4146,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1530,(R Z4753 u8 8),Z1530,Z1530⟩,⟨Z2345,Z5461,Z2345,Z2345⟩,⟨(R u120 Z3292 120),(R (R Z6788 u16 16) u80 80),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z7022,Z139⟩,⟨(R u21 Z1101 21),Z4334,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1735 u38 38),(R Z4887 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2593 u116 116) u118 118),Z5767,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7251,(R u65 Z434 65)⟩,⟨(R u120 Z1243 120),Z4492,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u101 Z1940 101),Z5148,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2936 121),Z6094,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z648,(R Z4026 u8 8),(R (R Z7478 u16 16) u80 80),Z648⟩,⟨(R u27 Z1404 27),Z4638,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2201 108),Z5364,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u54 Z3172 54),Z6536,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨Z905,Z4184,Z905,Z905⟩,⟨Z1546,(R Z4778 u8 8),Z1546,Z1546⟩,⟨Z2376,Z5485,Z2376,Z2376⟩,⟨Z3313,Z6843,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3632,(R (R Z7072 u16 16) u80 80),(R Z188 u66 66)⟩,⟨(R Z1142 u85 85),Z4374,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1799,Z5005,Z1799,Z1799⟩,⟨(R u52 Z2661 52),Z5805,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z498,Z3860,(R (R Z7306 u16 16) u80 80),Z498⟩,⟨Z1319,Z4530,Z1319,Z1319⟩,⟨(R u101 Z1999 101),Z5176,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2952 57),Z6179,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z690,Z4070,Z7538,Z690⟩,⟨Z1476,Z4672,Z1476,Z1476⟩,⟨(R u108 Z2262 108),Z5397,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3209 u118 118),Z6719,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z933 u66 66),Z4222,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u27 Z1571 27),(R Z4799 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2415,Z5519,Z2415,Z2415⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R (R Z6937 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u52 Z1002 52),Z4274,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1630 u16 16),(R Z4837 u8 8),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u108 Z2467 108),Z5641,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z300,Z3710,Z7140,Z300⟩,⟨(R Z1196 u85 85),Z4426,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z1853 108),Z5083,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2827 u53 53) u56 56),(R (R Z5971 u16 16) u80 80),(R (R Z2827 u53 53) u56 56),(R (R Z2827 u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3915,(R (R Z7405 u16 16) u80 80),(R u91 Z558 91)⟩,⟨(R u27 Z1369 27),Z4572,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2122,Z5276,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6316 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4120,Z7739,Z724⟩,⟨Z1513,Z4730,Z1513,Z1513⟩,⟨(R u101 Z2310 101),Z5432,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3265,Z6759,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z6983,(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),Z4310,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4865 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u54 (R u52 Z2552 52) 54),Z5735,(R u54 (R u52 Z2552 52) 54),(R u54 (R u52 Z2552 52) 54)⟩⟩,⟨⟨(R u104 Z383 104),Z3756,(R (R Z7197 u16 16) u80 80),(R u104 Z383 104)⟩,⟨(R u120 Z1231 120),Z4466,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z1897 101),Z5104,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 (R (R Z2907 u116 116) u118 118) 120),(R (R Z6044 u16 16) u80 80),(R u120 (R (R Z2907 u116 116) u118 118) 120),(R u120 (R (R Z2907 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4002 u8 8),(R (R Z7443 u16 16) u80 80),(R u108 Z611 108)⟩,⟨(R u91 Z1392 91),Z4610,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2158 108),Z5330,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3137 121),Z6394,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z830,Z4154,Z830,Z830⟩,⟨Z1534,(R Z4759 u8 8),Z1534,Z1534⟩,⟨(R Z2353 u38 38),Z5466,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3297,Z6796,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3591,Z7036,(R Z162 u8 8)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z4346,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1755,(R Z4892 u8 8),Z1755,Z1755⟩,⟨Z2639,Z5774,Z2639,Z2639⟩⟩,⟨⟨Z455,Z3821,Z7263,Z455⟩,⟨(R u120 Z1247 120),Z4506,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u37 Z1971 37),Z5154,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),Z6114,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z668,(R Z4038 u8 8),Z7501,Z668⟩,⟨(R u91 Z1424 91),Z4646,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2250 108),Z5371,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3181,Z6564,Z3181,Z3181⟩⟩,⟨⟨Z910,Z4194,Z910,Z910⟩,⟨Z1550,(R Z4784 u8 8),Z1550,Z1550⟩,⟨Z2380,Z5492,Z2380,Z2380⟩,⟨Z3327,Z6851,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3639,(R (R Z7080 u16 16) u80 80),(R Z193 u66 66)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4384,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1812,Z5041,Z1812,Z1812⟩,⟨(R (R u52 Z2668 52) u56 56),Z5842,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R Z507 u66 66),Z3864,Z7334,(R Z507 u66 66)⟩,⟨Z1331,Z4542,Z1331,Z1331⟩,⟨(R u120 (R u104 Z2047 104) 120),Z5181,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u57 Z2956 57),Z6200,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z697 u16 16),Z4082,Z7643,(R Z697 u16 16)⟩,⟨Z1496,Z4684,Z1496,Z1496⟩,⟨(R u108 Z2266 108),Z5405,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3232,Z6725,Z3232,Z3232⟩⟩,⟨⟨(R u27 Z941 27),Z4230,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),(R Z4804 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,Z5548,Z2427,Z2427⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41066 ok41066)
