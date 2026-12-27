import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s14703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11006427172) (lf 57349) (lf 57349)) (lf 104465417232550) (lf 17114816699) (lf 1112510064575086618)) (node (node (lf 1206988891270258698) (lf 140752253354076) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 16980025517) (lf 3326235) (lf 8117360100739585015816)) (node (lf 837756402579759250) (lf 16644751512) (lf 3285391) (lf 738675003700232206)) (node (lf 88255274414894044227608580) (lf 62129722662957) (lf 8855401012569777553438) (lf 1062930883168223252))) (node (node (node (lf 89070240841860) (lf 8707746005082144538672) (lf 89070240841860) (lf 89070240841860)) (lf 417827) (lf 140754603131070) (lf 120952453644339)) (node (lf 1204243) (lf 4362543153) (lf 3359031) (lf 9127575560)) (node (lf 86322065875085) (lf 138553297895580) (lf 3309953) (lf 13153894414)) (node (lf 26940786647049) (lf 69826438291503) (lf 1080966172667281466) (lf 6493992588950267789338))) (node (node (node (lf 10000375941) (lf 990899676335620164) (lf 10000375941) (lf 10000375941)) (lf 1515687) (lf 3252619) (lf 7231754255613330292744)) (node (lf 7822122132367603810436) (lf 12027736550504384708614) (lf 3227975) (lf 84671790792716)) (node (lf 104464276209814) (lf 8657838173) (lf 138548129792072) (lf 901134)) (node (lf 12483657890) (lf 2007267) (lf 12013600776) (lf 8117450182627737239578))) (node (node (node (lf 9740205143286557491204) (lf 120952588042310) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1414197357364863026) (lf 3293455) (lf 9445399573259522048008)) (node (lf 1253401) (lf 12544308434414017740820) (lf 3277151) (lf 120955675049996)) (node (lf 1297089473536032792) (lf 130307497435301) (lf 711654509474201628) (lf 8707601874500905631764)) (node (lf 15906218125) (lf 16980549861) (lf 882786895388893204) (lf 129752707727386)))) (node (node (node (node (lf 286727) (lf 11006623780) (lf 286727) (lf 286727)) (lf 35737416605737) (lf 139105067180253) (lf 135800692654116)) (node (node (lf 94567664820356) (lf 17180917854) (lf 94567664820356) (lf 94567664820356)) (lf 4228243487) (lf 3227941) (lf 882780300064096264)) (node (lf 102265185853586) (lf 8255152219) (lf 3359091) (lf 84668703784974)) (node (lf 8412526037914533249156) (lf 13429788193594314407980) (lf 1144001175227203614) (lf 8707854076080038838292))) (node (node (node (lf 2483101701) (lf 11811733552) (lf 2483101701) (lf 2483101701)) (lf 1466531) (lf 70926889590897) (lf 573491)) (node (lf 82814444134824463330082835) (lf 581699) (lf 3440955) (lf 9445795890026731372552)) (node (lf 121506572230797) (lf 69825498701911) (lf 98962489499700) (lf 120952453644302)) (node (lf 101716705222821) (lf 13503584177088541540398) (lf 1144019866924875840) (lf 738675007592628250))) (node (node (node (lf 13221666949) (lf 107759522070596) (lf 13221666949) (lf 13221666949)) (lf 1466519) (lf 3227913) (lf 693629111150690312)) (node (lf 7822230220957885309060) (lf 876635) (lf 3195211) (lf 9445471633052583362572)) (node (lf 2080612377) (lf 126459139874978) (lf 139647641436256) (lf 6493947549655459119124)) (node (lf 59926672416805) (lf 2023603) (lf 1152998479011143692) (lf 882790196742488090))) (node (node (node (lf 6198790635083801870468) (lf 770118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 2056379) (lf 3195157) (lf 693629114103578632)) (node (lf 10268893333) (lf 16443482325) (lf 3391845) (lf 129751768203276)) (node (lf 1351843) (lf 1099004218327990436) (lf 783712103512260636) (lf 792714902975676436)) (node (lf 15906250925) (lf 974951) (lf 81368558493716) (lf 7231916400593078714404)))) (node (node (node (node (lf 548883) (lf 11006754852) (lf 548883) (lf 548883)) (lf 11216124835161333678124) (lf 17249050861) (lf 135801497960496)) (node (lf 1215997189164187654) (lf 17114341567) (lf 3408169) (lf 9445615746041636225032)) (node (lf 6241361947) (lf 6376087579) (lf 3449251) (lf 882795691481792526)) (node (lf 6912548903) (lf 138554573168868) (lf 8412499018511429255212) (lf 1062930883168419860))) (node (node (node (lf 4630618117) (lf 120958090969136) (lf 4630618117) (lf 4630618117)) (lf 11363716797751741530132) (lf 70926621089857) (lf 15838576691)) (node (lf 1220629) (lf 11953940559313576148996) (lf 3178821) (lf 9395355660)) (node (lf 14832345237) (lf 69825364451359) (lf 85771571232796) (lf 7382548494)) (node (lf 6789194545579406164104) (lf 70926084202545) (lf 139646433230920) (lf 9445471640749164757018))) (node (node (node (lf 4764803079) (lf 990899677543759940) (lf 4764803079) (lf 4764803079)) (lf 9076653869361316282518) (lf 3244301) (lf 6051198663690790535176)) (node (lf 10268893331) (lf 5839167571) (lf 3424599) (lf 792710506539778060)) (node (lf 6509813785) (lf 59930162274341) (lf 711652310450946072) (lf 84672327663636)) (node (lf 1450157) (lf 9224480056518695862450) (lf 417806) (lf 1062934181703106586))) (node (node (node (lf 756688309946753158) (lf 901190) (lf 756688309946753158) (lf 756688309946753158)) (lf 16980123835) (lf 3375385) (lf 8707556831907562078216)) (node (lf 12416393365) (lf 121510330671253) (lf 3178861) (lf 738671705165299726)) (node (lf 29139809902627) (lf 13208400242012121219110) (lf 7895981169550786134046) (lf 8707655917696434176020)) (node (lf 130303739076749) (lf 2023655) (lf 9933086740) (lf 96768029491236)))) (node (node (node (node (lf 1335429) (lf 882802288686039088) (lf 1335429) (lf 1335429)) (lf 132503030849681) (lf 16980484317) (lf 107760126050372)) (node (lf 9731940489) (lf 12819226783) (lf 3309873) (lf 1062924286098456584)) (node (lf 1946329101) (lf 12839492374438441811996) (lf 3391869) (lf 1062939679260966926)) (node (lf 11745419399) (lf 1135039063399366828) (lf 8486529189186280128556) (lf 140747421515796))) (node (node (node (lf 9463472261) (lf 96764405989424) (lf 9463472261) (lf 9463472261)) (lf 9002839869819446395028) (lf 1157563659344281792) (lf 901171)) (node (lf 83418980732527781374738436) (lf 15302434948) (lf 3293509) (lf 666609718046916620)) (node (lf 6375596059) (lf 12913288357932668993566) (lf 1026913083681701928) (lf 1153042459476590606)) (node (lf 12550774947) (lf 17248952497) (lf 1144046255204073568) (lf 792718203121172506))) (node (node (node (lf 10134560903) (lf 13154238532) (lf 10134560903) (lf 10134560903)) (lf 3825541145) (lf 3162383) (lf 666607517949919240)) (node (lf 14429642899) (lf 1744981) (lf 3277149) (lf 107761535320076)) (node (lf 6510092313) (lf 130307497681061) (lf 783709904489005080) (lf 6493992585651732906004)) (node (lf 11611185293) (lf 7852564565) (lf 693635709898276884) (lf 990876587799576602))) (node (node (node (lf 221195) (lf 14764720220) (lf 221195) (lf 221195)) (lf 16980074653) (lf 3195163) (lf 738665111987978248)) (node (lf 85231410240267290920763402) (lf 135254360342678) (lf 3309933) (lf 9932275726)) (node (lf 88253503491431971867082756) (lf 7449976939) (lf 9371720695450234617886) (lf 107762072190996)) (node (lf 61026184060943) (lf 8389615707) (lf 738675004706947098) (lf 8707745998485074772004))))) (node (node (node (node (node (lf 155653) (lf 1062939679261245476) (lf 155653) (lf 155653)) (lf 1450033) (lf 2072701) (lf 135800021565466)) (node (node (lf 9887652997285959254020) (lf 1062970465721352284) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1135012671697354924) (lf 3178785) (lf 792708307516522504)) (node (lf 86871888846994) (lf 16644735128) (lf 3309935) (lf 792718200033984526)) (node (lf 6641602578041397330052) (lf 68726792429613) (lf 1026907583170740254) (lf 81371243003924))) (node (node (node (lf 1089541) (lf 882802291370393648) (lf 1089541) (lf 1089541)) (lf 417811) (lf 140204511772862) (lf 120954265763910)) (node (lf 1812111379) (lf 8657575985) (lf 3408183) (lf 74774173433864)) (node (lf 10537361557) (lf 138553297895580) (lf 9664462915) (lf 1062957271447273486)) (node (lf 10920724719606218145828) (lf 13503584177088541573222) (lf 1080969471202164800) (lf 7231862351899992031258))) (node (node (node (lf 11074117765) (lf 107758448328772) (lf 11074117765) (lf 11074117765)) (lf 1515671) (lf 3383707) (lf 630578719320277000)) (node (lf 7822230220957885309074) (lf 40136939708425) (lf 3408201) (lf 693631315811188748)) (node (lf 10671571094) (lf 6913040483) (lf 117657408634966) (lf 17180917774)) (node (lf 12483674274) (lf 2007251) (lf 16577003528) (lf 882790195668746266))) (node (node (node (lf 9740205152082650513412) (lf 14764703814) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11585104751532957909018) (lf 3326223) (lf 6051225685288554807304)) (node (lf 1677910025) (lf 14832804051) (lf 3318163) (lf 990868891218182156)) (node (lf 1335331) (lf 1099008066820260036) (lf 8412426952121298173980) (lf 738671710131486740)) (node (lf 11879686309) (lf 16443547861) (lf 882803943187972116) (lf 10335666202)))) (node (node (node (node (lf 548871) (lf 1062939679261442084) (lf 548871) (lf 548871)) (lf 62125695672361) (lf 16980599021) (lf 11006271524)) (node (node (lf 94568470151309) (lf 129749754937438) (lf 94568470151309) (lf 94568470151309)) (lf 8523341855) (lf 3309861) (lf 107761266884616)) (node (lf 1286173) (lf 6241869851) (lf 3473779) (lf 10334978062)) (node (lf 8412526040113556504708) (lf 13429788191944845590572) (lf 8412490009113151242280) (lf 990873289264693268))) (node (node (node (lf 4630585349) (lf 1062946276331012144) (lf 4630585349) (lf 4630585349)) (lf 1466515) (lf 70926889590849) (lf 1466438)) (node (lf 10403094675) (lf 811075) (lf 3522875) (lf 1152996279988371464)) (node (lf 14832345243) (lf 53332690001951) (lf 131948912115779) (lf 6308806670)) (node (lf 97318121808009) (lf 1974385) (lf 9372026958916594040896) (lf 90170288537626))) (node (node (node (lf 13221798021) (lf 990899676470018116) (lf 13221798021) (lf 13221798021)) (lf 1564839) (lf 3326217) (lf 882780298318823432)) (node (lf 1677910035) (lf 1486246157188874250) (lf 3260747) (lf 7231916387398939181068)) (node (lf 4362330141) (lf 1876069) (lf 5829873772398985314328) (lf 7231817312605183361044)) (node (lf 59926672416781) (lf 2056371) (lf 1152998479011700748) (lf 990876586591436826))) (node (node (node (lf 684626317392527492) (lf 129749620604998) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819325083) (lf 3227925) (lf 8117261021547782684680)) (node (lf 10268893321) (lf 14832803989) (lf 3457381) (lf 9396142092)) (node (lf 1368227) (lf 1099008066820014244) (lf 864776896805077020) (lf 8117360107336654782484)) (node (lf 130304007577741) (lf 974935) (lf 81371846983700) (lf 792723699068698660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1062939679395774500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11216124835161333661736) (lf 17249050845) (lf 11811577904)) (node (lf 1215997190170861578) (lf 12819325103) (lf 3457321) (lf 990866690986786824)) (node (lf 15944730714125) (lf 1810525) (lf 3187075) (lf 990882084149297166)) (node (lf 88859811084653856798556166) (lf 131957302001836) (lf 8412580083304722071596) (lf 81371243200532))) (node (node (node (lf 2483200005) (lf 8707854091473201627184) (lf 2483200005) (lf 2483200005)) (lf 12416622757) (lf 116061638510497148122693696) (lf 15839158380)) (node (lf 46732801122323) (lf 11953940565910645915652) (lf 3195205) (lf 1152998479010840588)) (node (lf 14832345229) (lf 69825364418591) (lf 86871083057182) (lf 14764703758)) (node (lf 792726454291169416) (lf 70926084186161) (lf 1080981565830070358) (lf 7231916395095520575514))) (node (node (node (lf 1543626759) (lf 13154107460) (lf 1543626759) (lf 1543626759)) (lf 3825639465) (lf 3260685) (lf 6493920521460625080328)) (node (lf 10671562903) (lf 5704933395) (lf 3178845) (lf 96766418878476)) (node (lf 6510092319) (lf 13134604257418382426148) (lf 8486213926217247342616) (lf 8707556838504631844884)) (node (lf 11879686285) (lf 8389566565) (lf 1466382) (lf 990876586725834778))) (node (node (node (lf 756688309946753156) (lf 17180917830) (lf 756688309946753156) (lf 756688309946753156)) (lf 12550840477) (lf 3408153) (lf 693629116787933192)) (node (lf 12416393353) (lf 1761367) (lf 3195245) (lf 882786895388639246)) (node (lf 55528088969251) (lf 13208400238163494748198) (lf 774706003769131038) (lf 792714905660030996)) (node (lf 15906218125) (lf 2023639) (lf 16577101844) (lf 882795691616272420)))) (node (node (node (node (lf 1204359) (lf 8117450194722365145136) (lf 1204359) (lf 1204359)) (lf 106114751766697) (lf 70927023726687) (lf 990899676335603763)) (node (lf 11879456909) (lf 17114325167) (lf 3326257) (lf 74774173237256)) (node (lf 6241361941) (lf 16913244372) (lf 3416479) (lf 96763331870734)) (node (lf 15503581351) (lf 69826572574823) (lf 9150611975841031946284) (lf 1062930883302752276))) (node (node (node (lf 10000343173) (lf 129754184122416) (lf 10000343173) (lf 10000343173)) (lf 93696104730989123072213014) (lf 3162371) (lf 1466478)) (node (lf 83418980840616371454885892) (lf 56630687899719) (lf 3342661) (lf 9445399575458545303564)) (node (lf 4228112399) (lf 70925010329693) (lf 94567664255020) (lf 770062)) (node (lf 102266259734690) (lf 140753663525040) (lf 1135043453861691488) (lf 96767358402586))) (node (node (node (lf 11208302727) (lf 140750642741316) (lf 11208302727) (lf 11208302727)) (lf 16711622837) (lf 3211535) (lf 81372987424776)) (node (lf 10671546503) (lf 46734814781461) (lf 3342685) (lf 9395814412)) (node (lf 1297089471254331416) (lf 125909316706469) (lf 864774697781821464) (lf 7231862348601457147924)) (node (lf 15906218149) (lf 7852564533) (lf 693635714461679636) (lf 10335535130))) (node (node (node (lf 1155085) (lf 120953661800540) (lf 1155085) (lf 1155085)) (lf 12953428125) (lf 3244315) (lf 90169080578056)) (node (lf 85232590831888008332066826) (lf 16711868629) (lf 3342701) (lf 1062930883167813646)) (node (lf 88255274414894044227608610) (lf 7449960547) (lf 783713203023888414) (lf 8707745989688981749780)) (node (lf 61026049777679) (lf 8523833435) (lf 738675009270349850) (lf 9445615761434799013924))))) (node (node (node (node (node (lf 286725) (lf 990882084283973668) (lf 286725) (lf 286725)) (lf 26941189365801) (lf 70926889492573) (lf 10335182874)) (node (node (lf 95118293082253) (lf 15838576734) (lf 95118293082253) (lf 95118293082253)) (lf 1135012671697289372) (lf 3211553) (lf 8707655911099364409352)) (node (lf 102265185861787) (lf 6376104027) (lf 3342703) (lf 882790193923571726)) (node (lf 8412526040113757855906) (lf 13429788193594314408036) (lf 1035914782559698974) (lf 990873288190951444))) (node (node (node (lf 872488965) (lf 990888681219342384) (lf 872488965) (lf 872488965)) (lf 1482931) (lf 2105473) (lf 6308806707)) (node (lf 1812127763) (lf 1153027620231119024) (lf 3424567) (lf 129751499767816)) (node (lf 121506572230805) (lf 53332690034775) (lf 86867861594142) (lf 107759522054158)) (node (lf 10920724715757726105608) (lf 13503521126143666995246) (lf 1116998268757999680) (lf 738675005982015514))) (node (node (node (lf 13221601413) (lf 13153910852) (lf 13221601413) (lf 13221601413)) (lf 1564851) (lf 3178761) (lf 76974940848136)) (node (lf 7822230218758660702340) (lf 180324806475784) (lf 3457353) (lf 9445426597056309575692)) (node (lf 12751986842) (lf 106993846205060452603936802) (lf 125353990062176) (lf 1153051255569743886)) (node (lf 1417261) (lf 2007219) (lf 12013633548) (lf 107762474844186))) (node (node (node (lf 9740205152083657170950) (lf 1062970465587003462) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1564859) (lf 3391763) (lf 6493947543058389352456)) (node (lf 1677893641) (lf 14295916741) (lf 3342687) (lf 9396011020)) (node (lf 2617548835) (lf 1099008066820260004) (lf 9371657643955939688476) (lf 9445471637450629873684)) (node (lf 97318390243469) (lf 16443547829) (lf 882786898811584532) (lf 1062934181837635610)))) (node (node (node (node (lf 155659) (lf 90167336222756) (lf 155659) (lf 155659)) (lf 11215908654132681343016) (lf 16980599005) (lf 11006828580)) (node (node (lf 94568470126724) (lf 140746079191134) (lf 94568470126724) (lf 94568470126724)) (lf 12953575599) (lf 3309863) (lf 8707745983091911983112)) (node (lf 1946378261) (lf 6376087635) (lf 3539315) (lf 1062934181702746126)) (node (lf 8412526040113757855876) (lf 139104396091621) (lf 783718700582027304) (lf 9445723839029763080212))) (node (node (node (lf 1409392645) (lf 96764405792816) (lf 1409392645) (lf 1409392645)) (lf 1482805) (lf 70926889525345) (lf 14764703795)) (node (lf 10403111059) (lf 1613893) (lf 3350935) (lf 882782497342078988)) (node (lf 10537312397) (lf 69825498701855) (lf 83572547977240) (lf 573454)) (node (lf 101716168319113) (lf 70926084202605) (lf 1080981565829988424) (lf 8707601877799440515098))) (node (node (node (lf 1105927) (lf 120959433146436) (lf 1105927) (lf 1105927)) (lf 1564823) (lf 3178765) (lf 9126920200)) (node (lf 2080579607) (lf 1974417) (lf 3342667) (lf 792710504929165324)) (node (lf 6509813789) (lf 59930162520133) (lf 7084252369413516525592) (lf 693635711173345300)) (node (lf 59926403915789) (lf 1859795) (lf 1153057303689166860) (lf 84668704145434))) (node (node (node (lf 756683911430455428) (lf 7382745158) (lf 756683911430455428) (lf 756683911430455428)) (lf 16845856923) (lf 3277077) (lf 693629115714191368)) (node (lf 101715094446217) (lf 16443416773) (lf 3359079) (lf 140746884644876)) (node (lf 1859747) (lf 1892455) (lf 1144000075715575836) (lf 792714904586289172)) (node (lf 11611185293) (lf 2040055) (lf 9932529684) (lf 8117360116132747804708)))) (node (node (node (node (lf 1106053) (lf 9445795905419894161444) (lf 1106053) (lf 1106053)) (lf 97318524493969) (lf 16980549869) (lf 12013928496)) (node (lf 9961448981879698046982) (lf 12819325087) (lf 3178801) (lf 74773099495432)) (node (lf 51129237069845) (lf 12839366271999406669852) (lf 3219847) (lf 90166262005774)) (node (lf 11745435815) (lf 138554573168812) (lf 9371909854331165917228) (lf 129752305074196))) (node (node (node (lf 4630683653) (lf 990888682427482160) (lf 4630683653) (lf 4630683653)) (lf 12148056213) (lf 116061638510494949099438144) (lf 15838666860)) (node (lf 46732801155093) (lf 15302557893) (lf 3227973) (lf 6493920523659648335884)) (node (lf 1302559) (lf 12913153249393756520478) (lf 1026907586123563038) (lf 1062970465587003406)) (node (lf 828759099802173576) (lf 17248952557) (lf 1117024657037197408) (lf 792718201510559770))) (node (node (node (lf 2617368583) (lf 107759522267204) (lf 2617368583) (lf 2617368583)) (lf 4362543145) (lf 3293453) (lf 7231790284410349322248)) (node (lf 14429659287) (lf 14430150867) (lf 3195229) (lf 792710507613519884)) (node (lf 4362313753) (lf 13134604253569890156580) (lf 8855148807692109463576) (lf 693635713857699860)) (node (lf 15906250925) (lf 8389566549) (lf 974862) (lf 120956614574106))) (node (node (node (lf 106507) (lf 129749754937414) (lf 106507) (lf 106507)) (lf 16980074677) (lf 3424537) (lf 9445426594857286320136)) (node (lf 828746454143238280) (lf 52232641470535) (lf 3244397) (lf 81368558239758)) (node (lf 55528357437477) (lf 16510673122) (lf 8412490003615593103390) (lf 882786895523250196)) (node (lf 1433647) (lf 2039929) (lf 1062947928283119636) (lf 882795693226885156)))) (node (node (node (node (lf 1335431) (lf 882802290296651824) (lf 1335431) (lf 1335431)) (lf 434227) (lf 140754603163894) (lf 990899678147739716)) (node (lf 11879456905) (lf 17114325151) (lf 3375413) (lf 990866691121184776)) (node (lf 6241361933) (lf 14832795804) (lf 3383707) (lf 11811553294)) (node (lf 1384489) (lf 62129856897071) (lf 9371972904725949218860) (lf 9445795896623801139220))) (node (node (node (lf 11074084997) (lf 11812061232) (lf 11074084997) (lf 11074084997)) (lf 1515699) (lf 3195139) (lf 17181335680)) (node (lf 83418980840616371656237060) (lf 12027664485213765386246) (lf 3162439) (lf 6493947545257412608012)) (node (lf 6375596047) (lf 6510338141) (lf 105562780532800) (lf 140746079059982)) (node (lf 11678351522) (lf 111830139851395718072385586) (lf 74771488727048) (lf 792718204194914330))) (node (node (node (lf 1122313) (lf 1062957271581818948) (lf 1122313) (lf 1122313)) (lf 16711622825) (lf 3244303) (lf 8707529810309797806088)) (node (lf 14429708439) (lf 51132995510293) (lf 3162463) (lf 76973196492812)) (node (lf 1297089473536049180) (lf 134706081079493) (lf 1143997876692320280) (lf 8117306064141126238228)) (node (lf 1417357) (lf 16980582645) (lf 738671706172063764) (lf 1062934181703303194))) (node (node (node (lf 1206980094170578948) (lf 129757136912476) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 16980123805) (lf 3277083) (lf 7231916385199915925512)) (node (lf 85232590957989897477251082) (lf 16644751572) (lf 3162479) (lf 81371242594318)) (node (lf 88255274378863047984037892) (lf 8255299691) (lf 864777996316704798) (lf 882786898207604756)) (node (lf 11879702695) (lf 8523833403) (lf 990876586591281178) (lf 990882084149575716))))) (node (node (node (node (node (lf 155655) (lf 120957285662756) (lf 155655) (lf 155655)) (lf 62125695688749) (lf 14020102025499227619420) (lf 98417297309732)) (node (node (lf 85771571798148) (lf 901214) (lf 85771571798148) (lf 85771571798148)) (lf 8523341883) (lf 3277089) (lf 792708308590264328)) (node (lf 102265051635858) (lf 6241869907) (lf 3482023) (lf 84667093172238)) (node (lf 8412490009117514285188) (lf 13429734148749317144620) (lf 1080950779504492574) (lf 120956211920916))) (node (node (node (lf 1409359877) (lf 96763332050992) (lf 1409359877) (lf 1409359877)) (lf 1532083) (lf 70927023808577) (lf 16576659526)) (node (lf 5570256915) (lf 565315) (lf 3473719) (lf 9127706632)) (node (lf 10537361549) (lf 53332690034719) (lf 95663954616366) (lf 1153029265336860686)) (node (lf 97318121824393) (lf 13503584177088541573166) (lf 1135012667535917120) (lf 8117306067439661121562))) (node (node (node (lf 11074183301) (lf 1062957271447289924) (lf 11074183301) (lf 11074183301)) (lf 1466535) (lf 3211529) (lf 630578722004631560)) (node (lf 7822230220957683957892) (lf 745539) (lf 3162443) (lf 90169349013516)) (node (lf 12751986838) (lf 15504023779) (lf 126453501706336) (lf 6051225691885624573972)) (node (lf 26941055082509) (lf 2023651) (lf 16577036300) (lf 8707745992987516633114))) (node (node (node (lf 9740205152083657170948) (lf 120953661784134) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1532059) (lf 3178773) (lf 7231817306008113594376)) (node (lf 10330428896601853558792) (lf 14832804037) (lf 3342691) (lf 76973196689420)) (node (lf 6644080675) (lf 1062975421309026468) (lf 8412471988117571960860) (lf 7231916391796985692180)) (node (lf 11879686285) (lf 1040503) (lf 1112496870032703508) (lf 1153006175593021466)))) (node (node (node (node (lf 286739) (lf 129753378816036) (lf 286739) (lf 286739)) (lf 11216124826914795126824) (lf 141304224653533) (lf 1112510066051481648)) (node (node (lf 1215988393071165446) (lf 15838593132) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 12953575583) (lf 3375401) (lf 882780301137838088)) (node (lf 1946378253) (lf 8255168603) (lf 3252619) (lf 1153006175592333326)) (node (lf 3154452519) (lf 139104127590573) (lf 864783493874843688) (lf 9932881940))) (node (node (node (lf 2483134469) (lf 990888681353740336) (lf 2483134469) (lf 2483134469)) (lf 11363716797751741530148) (lf 70926889525313) (lf 2023518)) (node (lf 7748434236364146507923) (lf 11953868501719538221060) (lf 3547567) (lf 990868890009583628)) (node (lf 121506572181645) (lf 69825364451415) (lf 1026904287588679704) (lf 129749620408334)) (node (lf 101716705222793) (lf 62129856946225) (lf 131948912312392) (lf 738675008666370074))) (node (node (node (lf 1006706695) (lf 8707854102468317904964) (lf 1006706695) (lf 1006706695)) (lf 1368215) (lf 3195149) (lf 5682263782215928414216)) (node (lf 5838675991) (lf 1966224) (lf 3391829) (lf 8117360102938608271372)) (node (lf 4362330137) (lf 64328745918533) (lf 702645111196188696) (lf 693635712783958036)) (node (lf 11879686309) (lf 1859763) (lf 4698038286) (lf 10335338522))) (node (node (node (lf 756688309476966532) (lf 15838576710) (lf 756688309476966532) (lf 756688309476966532)) (lf 12953542813) (lf 3326229) (lf 84671522357256)) (node (lf 10268876937) (lf 14295802005) (lf 3457383) (lf 693635708220506126)) (node (lf 1351717) (lf 61029808136231) (lf 756691605259616286) (lf 96766955749396)) (node (lf 15906218149) (lf 2089207) (lf 12013699092) (lf 792723700679311396)))) (node (node (node (node (lf 1204357) (lf 1153011673151160356) (lf 1204357) (lf 1204357)) (lf 132504104607919) (lf 16980549853) (lf 107756837699635)) (node (lf 97316510998665) (lf 17114325179) (lf 3211569) (lf 9127378952)) (node (lf 51129237069837) (lf 12839492374438441861148) (lf 3375485) (lf 11006148622)) (node (lf 11745419427) (lf 138554371768492) (lf 1080958476085887020) (lf 9933013012))) (node (node (node (lf 4630814725) (lf 11811930160) (lf 4630814725) (lf 4630814725)) (lf 16443154597) (lf 141304224751857) (lf 16577822828)) (node (lf 83417800140907063963435012) (lf 14228693124) (lf 3260741) (lf 81373255860236)) (node (lf 2080595983) (lf 12913288357932669026334) (lf 864783497096069160) (lf 120953661784078)) (node (lf 828759099802157192) (lf 16175177905) (lf 1135039055815114848) (lf 8117360110635189665818))) (node (node (node (lf 4764852231) (lf 129755526299716) (lf 4764852231) (lf 4764852231)) (lf 4362543129) (lf 3326221) (lf 8117233999950018412552)) (node (lf 10671546515) (lf 14430134419) (lf 3244381) (lf 882782497476739084)) (node (lf 6509797401) (lf 130307497681093) (lf 9371657641756916432920) (lf 9445426601454356086804)) (node (lf 1417381) (lf 8389566517) (lf 2023438) (lf 8707854079378573721626))) (node (node (node (lf 122891) (lf 140746079191110) (lf 122891) (lf 122891)) (lf 12550774941) (lf 3162395) (lf 738665110377365512)) (node (lf 32437673615379) (lf 12618104419007622332438) (lf 3260781) (lf 81370168852494)) (node (lf 55528894308389) (lf 135255434215590) (lf 8855211861385427648542) (lf 8117450179329202356244)) (node (lf 61027123601455) (lf 1153058410315284664) (lf 1112518860265586708) (lf 107763145932836)))) (node (node (node (node (lf 1335443) (lf 107763951239216) (lf 1335443) (lf 1335443)) (lf 483379) (lf 1153061709118619838) (lf 13154803780)) (node (lf 96766755176584) (lf 4362592305) (lf 3473717) (lf 120955406614536)) (node (lf 51129237020685) (lf 16913244316) (lf 3277185) (lf 107756837699598)) (node (lf 22542605918217) (lf 69826438324271) (lf 864786792409727022) (lf 1153002877058138132))) (node (node (node (lf 13221568645) (lf 140749300564016) (lf 13221568645) (lf 13221568645)) (lf 1564857) (lf 3227907) (lf 5682227753418909384712)) (node (lf 6641530511650192507012) (lf 12027736542807803314182) (lf 3211591) (lf 693631314737446924)) (node (lf 52228882915343) (lf 8657838175) (lf 9664462920) (lf 15838576654)) (node (lf 12483674284) (lf 2056437) (lf 74774777217032) (lf 882790194058133530))) (node (node (node (lf 9740061028098481635332) (lf 1153029265337204804) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1531963) (lf 3260687) (lf 666607519023661064)) (node (lf 14429642887) (lf 64327135043605) (lf 3211615) (lf 1152998479011299340)) (node (lf 1297089473536049176) (lf 134706081079461) (lf 7084261378811794538524) (lf 90169885884436)) (node (lf 1941677) (lf 16712114357) (lf 738671710735466516) (lf 84669778083866))) (node (node (node (lf 1206988890263601156) (lf 14764851292) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12148121757) (lf 3293467) (lf 792708305905909768)) (node (lf 85232590957988797898440714) (lf 14363033752) (lf 3211631) (lf 1153002877057400846)) (node (lf 88255274414894044026257412) (lf 1941613) (lf 1080950779504295966) (lf 9932685332)) (node (lf 12819243183) (lf 17114833147) (lf 990876588403556378) (lf 90166262284324))))))
set_option maxRecDepth 524288 in
private def p14703 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ac4aec03b05d603bc060495b80ae04dc0878959811e226c03e439d86f20e741c341cf82d2073a4abc04f00c124fe49f807c92ab03940304953837a07040ca8293040125460de80190119253e0f88043011925360f0808c9297078404549499146143a1b5c36b08a5251e0e3807e869305b41a44945927a10724a1c1fd0379250609f8092927f228c158493d88b6113c03f41138146044c256493b82da0da249cc34b056124de23284de926b0674031493383aa0e4a498c51508b2017a0c3c01f030d03261b084d88187032400b80c2925f076c0c3492d83aa06f2204c35f06b20c7c18e8409092524ae47b807c9253071c45488f711bd138e08f82dd09c5249e09f808e924b0784044492391361072490c2dd055d247e22d844f010113be0f581e489bb226c04143f1852e10041f8435386a61374246423b89de08ea165c47d0595247617282ed07a1246e1828314923312ec48bc45700f92456226807c9227038416c80b8918b2314488451b806a146a488c0a3022a03ea06dc0d701b6008247fc899011d233623e845f011d232605180fa918b11dc287489d803601aa177c2ef056d14860fa8090876710141d983888a3f242c158406991f601a228dc3871176143a28cc1d303c9145602788ac8a2707fc1284511860a1332287c2dd0565143644b830b01f6004421f40ff8616028c07f450b804a01f2283c04f011d1406027809089fb07e420e44eb827e12b4274c007011d139e1bc81f9074d069e0d381af04a1132e2658406891f009424744e380ea2312220c07911910fce018844081ab0fcc06a44af854e23fa256c07911990dc61f4837086e70fa41b942af854e0aba159c2a705650ac615382b085ef0fac17b42c185520b0207cc07901f103fe03c80fe81fb01e407e42bf85520afa07dc07901f5024e03b8092845f0874117409580ee0252047c077011d0af615482bc80fb01d403e408180ea0202041c075010512ae25784aa887b144421e4481895a1202237c4ad08dd118e256846288cb145423240138a2a004a26ec50709d5131628384c48153146c05444cb8a361462264c51b09d1064e2718192898f138c29044c18a02147a211c50f0845129e28784c0887f144c21f44218a261082252c51309f9128e28984dc877b14341de448d8a160ef21a2c4e706890b2e26582ca88cb1324165443f898e0b2a11dc4a7047510f6252823a8877128c11d4193891a064a054c4650151004e21e8012884710fc00944218876004a20ec07711390fbe1f7841c87e30fbc21143c987de1082057c22b015d0dd61f8837485f30fcc17c437787920dda12ec43704b9243e0ed846c921b0b6418e44e18a0213820dcc01f0372041a485c4b3088d073e0e781868a07138c2814909839e0612483c41b074d24160b880b6920700fc480c2e7056d23fe01881cd06a2110247dc05911f523f60e9808a91f7016c12844ed86f20e9a247c8dd00c2096424741a389da068a225c8bb070d021e01c808680e712b4225407180e20054039418d85ce012c15b4185831a00640c244798a2a11e247cc01f018923de223844f8a2a113a26cc04b057112de26c8501096d23d61a08316893705a40e04469895a126a033c51508d10196033800100c911ae287846a88ef11dc28984b089a3144426848f388ee144c24144cf807e0ae2239c473099d23c60b681c291cb010c47248ef83b211b2476c169030523ae00b810691c3010c0b488e091d30b640624457895a115a473c2e7063923960ec808c890f140424344d58a2a1352471c2eb063923860ec818291bf009403f4377848e0f3c1bb48dd804a018a46dc2670209232608788d30146232223ec50108f923660eb8169030d235e03f88d591260e220bcc1a102f112662718498918b00c446242f180920bc415b48d380ea00b408c807c86e306441b844f989c613e220fc3ef083d116622c85130889133626682ca8893143c22448d188b613ce28a84f2919f04743db4263843e098a466c311027e03ea152c24d0549232e451807e8967145425948c981f6231e44b844c918b01f415788a388ae12b425d4141849e05023aac0ef00d50fde35c810f0ea90fb61f683f689270b8c1e843dd851e0a9212ec3ed04ba0f72247c1a30476228c2474231843a08c21ffc3ef07fe10720a2c5070925050e0a1824d0289121622785150909230e3ea810f0dc111d6288847489df141c277450987da0f7c12d83f688e7146c2394443888614241de44a18886128411d44718476228c23843dd87ba0fda11cc22504711476077806e89db13b428e848e88db05a40de43c1817212dc1b5c50108d90d9e1b383c106d523060558102917f07c445ec043011122ee27a84b58a1e12d245cc045057107960228088836f079404441b3836609040db48b7805e071c03f8497841e113c28a8496888301fc2288441096a0ac245ac4531167140426c48b1854e0d4415848af854e0d4401b82b08917138c24548ad83f20242448c02f112201fe03a807e9157026c45348a9806e0684161805100c5024603b8090914f074c04444bd8a2612f2452c3af070d228e28e84a0914306ac036489f81ca056a44ec0570121226e22688998a26116244bc51308ed225623c851508b5224e27c84e308a922460be84510913143c2444261843e098206ac2f901aa0c0a1b8c34306e1) (q (ReplayFast.packedGroup 6 0x26b6151833f02b926860b4826703ae06ea165c07906220b2c20048eb83ba099c09388eb0119231e08d88c692bf02ac09189ac918f0b7448d48a9860a0cf4454462580f218920c3c017030d23160f489f28c53047448d4625862210fa0c5c23503160614070819d00c9184e0728955000e02da063c0ab0246011c11a80c68c0b011c11a89c48a1f07044ea893a81f303e42e8450d846a06120c4c1110311139e01a88c489c701e42864467875e139a0bcc02902f1112e0138466868b0a9c27142ab85560d12211c0350a1d0a160ef8a088447075c4e542218132273a07fc11501fd087e22582b082ff011415b40f98c5218940ef8419072e0d2c07c8031054e015c11081f5121e184c305803102fd03e60ef862508320e5410f80f90c09087e095826713ae085c14240f98446087c08780f8844301dc1118221084611740484125824a257a316c0d3028d03e609b899d118e03e2312c6250c590a361468200928f10641cb4639875e0e920bfc947038e1154245817e866b0c1419a46258c720a9c03b89a1054e01dc08e843b00ae1892509c2a700ee268618289a5067a04f42268899094610fc1cfc093073e0cda080c26713420402488c33b122110ee1118221006210ec4ce4a1184460874016811f0175276e02389da929300c44a4899e82ff088410e802f02fd271e4e689c71339283e022808c941b039405b4a0b824a23020bcc221043a05e2452c1c91149150e08d854284cb074413281ff0375282613281be940f0cf418288b4914300f44504a0583c200e2043c099010d145e027896088870c1418b44078886145c2034401821a10024b1c10d12c5280e02f800902f913be04d84ee940300fc15b49ff83a622c215ec2c305792406022890093cb04f419e830513c927f6182843e92d3071c04143d7827a25a2118c3d704610a6e14d83c893bf23fc28548a38222277a24fc031093e228c4bd432186420d2c4fdc2d9056527e6209831e920b0094027890500c527de1a5893e88e311c407349f588220e524f9c419072900e604c803893e3000c07d49ef85d60bfa3aac03b0ea9066e0cd820093cb279419a498788c6139212ac093130e0842119c11d010106b601e8233035a060a107c20f04aa08424f6c13311c9105e017894687a3105c1e848db8256236a4e1c3410546270a4ccc123133127ae28a81f913d3261c10749e780820774046489f8236227a222c0ef00e10dd62228060839f00f40e74347868e0dd24f2c4e508c6023a4f1c1bb003e041a01cc03901112786094808693bf04dc0ae84831132024a4eec00701f5276e11a818293b307bc4e5437383220d0c1b9413b8276141a4ebc267037d27560ed849a93a70de41be8352836f026c0db49d18616044407d49cf8072077404449cd80620aba4e5c16904ce07024e4c1cb00fd271e085890c897312e427c8384922f0c5c48b84da85fb231c03e40d581aa0bf247cc01f003203120c5c04711f2062a4e2c1690315270e072816081e3043c4ce4015802a03c2256c0a30959034609f8506815f034405749c18832105c1b149bf8262030a14ec29d079126f638b872106a21cfa4ddc03100fd26e62098322936f0d8c0ed836889d7225c44c84ea8c87013c02b8642927f00c449f40d981b200824dac057012926ce01888cb055d26c602b804f0cfd26be0278062935b011c05f43f3854e0fca4d5c211130e10724a0c9411353225425648ff809e23fc22649a783960ebc1c448b5823e267c45a8314934b00c44c9491188360cda47ec13311f9235646a8082857b015c15e48dd86162442102c025009e140404788dd00c20a240668205031e123a4d1c45508c201fc000808e9343007c0e0499f805a047c03e499d806201f2233c0e5021a028c05c84671337226445349998156265e13381069163026c04544c980ee04fc188897f011d068e228844f096a22c40d182b0897f00bc24fc1cd00fd0afe2018394836f010c0db41a380a2111c25f806100c60afc12c81a2828b051424f4295852a2302248c4c9092125560138954932b00944c9c11d00f9111647f84448877108c22840a9815210ea4c8c05105df0094177498f881e0c6a4c6c30b08c9262e016807e9313052c1084987913212524c2c13d0125260e44c897880df006c037498189ea13ec224848908d205f4109800902aa017a4bfc4630999147e161802b0a3d22a649b83348a3f22a41a8851e92fb001c02f497b806e0d44159497980ae023a4bbc12f11c525d6127814692e707e404940978072025a2a1c2dd0a8612dc48d4921812a242e0fa81be8a8f00d402882c30a8d100605188cc852f100414b841e8a8f25544858542852b0a540834543806a248229fc53f0a860aec2a3497183d60222237c13d067a25a21aec46f09990d5e1ab835d07a125be48d896108c6136a4b6c3a50a061182453c1370a0d02ce059817e812f025c453496b80be08b40ce8182914b0d44079c379114903ae07980eb04a124be22788d2925705a4497491b867a246a482c447089e142a255c139062211021dec4ab0779233609c831101f50dc6482842085df04644958954834706440d18370809301241774189861604dc46680fa81db03b447d40f1803a0622074c0f101d209424b4c96102b6259e243845e8a3b00ec28e4965826e023a4b1c0a30171258609e808e92bf) (ReplayFast.packedGroup 6 0x114c27c88b307660b2451743fd824e2392117c13712f105161178145034909861fe8260895f045c03e44938682289a247c1f503a206ea07dc47901f512360d088b6888f0fcc319414d838a0532210c1df029b08a411381c0829305340a881490ad505362ad814d0a99105644d899c8457089c1158108881b260c22643f38452089c0ea81c0830b06ac0c243e5848e091411e824904a10f4608783d087c7120c0ad43d1912e189400888cc878f1314246417383a205ca13ac16d04e90e4e16c817e839f10640e74383881e0e42169c13908020c4416942ab858626420b3c16705550e060e889d683cf079c09388b082e704ac0b9436989a6110a1b1c02f005a1d6a177c2a90595061601e818485a711e426f833685130b2419b41e3823a078a098c13112b90a1608781190ea5073e01884b3039e0ac213fc0bf072d09d61b483e507c623e205fc27504f202fa132c419145108de2098a28844b10341e841fb883228920d4c27f0189032e09b84e913a102b617589b8815306a411280a90062032a054c225043606a405480ac82eb07ec1c940ad838a05d408c80ad127d05d63c3811d02e908961db81a8843706a4102c3b7118907f604e82ce839f0d2c1cb41a98152018439f80610f2a0184469844d113221bc0c3888482e7099c4f140ad86960e4a054c0a9076e02b209dc3b7126502b601880ad019701fc22884b5039d02a60568031015200ec06580ef013a1114035804d00fe14b429d844d0436226429e814f011d032e030873e815302b40308031040602a40b786310c6a1cfc3528a33111d02a605680b100c200c415380750c6218d439f880f0d4a23dc46f804f089a11444d98899089212d44d782b104b2067c0b9842105a6032c453813b015105d61db81a8815b0ab405683b703520edc0fe40ad82ea01843198637013a11143aa81af015905d60ba83b703520ab40fec10f023a071446287d5126607ee1338395082a143a0bac06100621a9439f8175033a26bc482844702160474259887d121a0aba0bac06103f6241449f81750696143440741fb80c2043c4cc87e083c7043c3eb41cf85620d2c49941a993ee24ca0d1c13713a1062e0ff82848187030c13a81c1003e00640604187827a25e2076c03b00da03b4038406982462302030c061013a01a40e8853a830b08941148182815f0ee416740ad803a099447d4069838a01841bf82ad013a02b40c281ab007a073c0b48265035a060c112823706c60f1c1e6806911f6008411180ae830b02b4030809d039a071438b875f023224fc1c185310a8228c413c890a815b01840328061039a027401880ad00fa24fc22983831166061440384431011061605681310a6102b608789990f5501960d589ce80c704ac4cb406180c6018401880650c9a2684337895b0d2d01960fa80610c9a0194030803100fa113444c841d0d2d018e0308031138e018c45784bb08ae020c032c10f023219bc4cc865a80c719ec030c03100c601fc2288449089a2264257820300c202b402788f705de038c2f885ed0efe01940d140ad8df226443964065809e04ec0fd809080c3018c030803100fe114422489b305b20fcc1a5818480c300c4031807f095e1c5c257860b0c1a080c01880611021018e10281c5040600c4031807d127e11441a5844908d6019405689050316067414440ad8c0a1be2031c169038a042c087811d0232078c03187510f0e17bc3cb85f31342099c0c3826503fa041c0d480ac80c7013c0188381033a018c22384b3091e0ac20f1c70b13321be20c3c1c507020464087810b095e080c01881870bb6176403081e2830f00c44d0826703ea041c28081871272116a0f1c4af0bb617640f1438182d2276a102c4af04061c5c02782ef0ebe2044257820503170de402784af006201d4153843b00fa24fc1c0818a840b043c08e820513321e9a102c031133217e42fd80610bf217ec0f1c4930409062e22a8503145601820c2c1e3031501960728065030a184a484c22d121124e6259893881a7034c07a4957844e08a40e145c3803a006403545c184ea07020e7c1ab039d09462e185c104a10dd60278374840b111c22d8204834700c40d148f791be23dc4ab4a3380c2237a286c1e30a1928c6018807d089a114444c84b5115e107440049c7839a19ea144c9cf0f2d0186027844d08a22264224808f01220a24030448f86961812144c0cd051207ee0fd848e892712cc4e342e986360ba42494a2f823a23d2516c10f027226b247ac40511e928ae1f383e9074528a6095831e92bf08d44af4443867a110a191c131064506160ce822d030926e609889b8944b0bac19142fd821e0bf45124a27854605820afc33f0546057a1bec37d061e10fa512c10f1199288e0a7821081bb037416a82f8892f125c4e44a2181de26fa50fc0ef05d60c0a401c1c7100527161a589c489cf0c2c2734a1d86460b644bd4a1b91d619924e9c40305b20c8a1bdc37b13a527f61bc89fc94330de421f4a1786f21192148c291079126fe17589be942b10043d544338546106c219438986f20e22504c379075e00dc1a881c9043d280e00189d091d30c5405088e8939f05a40eb89da939704c418e49c583ae18124dfc235137d232608688c892a30c2c4e2447f826607744a8447b81ca100423f847b0916112450149c582220c52056c0ad04a1))) (q (ReplayFast.packedGroup 6 0x2632220c26903810c564d48926857f0b7418a4197857e116a0a0c299028208020a9c1c10532065a0a5c9ed014105260a48153029e052c2a7443b861611020f2c1dd03c906e601582b281b702ac0208103052a051c0dc80da843704f410d442b86f20ebc215422f821e247c1174439821e233a1edc27b08710e3e09989f885a30474168425383f200c44a2414584a60512149c29313a906560ca811304010ac601882b086bf00644924359804e11ea174c2a708750b860138a0c85030a042e042d1827a2562152c96302a22372121c0570ad508d613c81c081ff226c28a4073801222644b2405184860a92023c3610db20d2c02386b700a21b844ea822304be03fc360405186c20d644e085c70b8a096c1744047808e191436d805105a20d8436c802b069608d41c782b1097601cc0b4893513b508d611a835906be0d844db839485a3011c322836105a21b620f7c1ef072908d6023864506c21b6411a82d185861b6a11ac3b70da60d8436c80470c8a00ac1a582b1008e191437584b111321454358404794421b8437280ef0d621b6c02b8235067a0c1402380b112c2116c26a8479088e044447488cc839f0ebc0e581cf03f2000424b41d78766234a0d6c16903ae06b20bbc2d1019e11cc170414587b605dc0a2444b930e0cda223c6c112be1ada215c51503f225b2213c459135d02fe00f8019017d107e2da85b70856168a10cc2d904310f9644c8379087e002c4564225863e0c74171822487bf077c4f943cf9392226c45643cb848608fc0a341a9835203021e2c12d11c90e5e0d08029048d0c5e2368215139d0a3e147814684ef09dc1cb42bf89aa0afc18b43a1825227fa1bbc1cb01e613c427d889908ae22b400089c8847b07240d0823c86cb006c135c26b021106d60ca8251036903ee07d845a85a706f40df816d04d2247207fc0ff08ee108a12dc2690935065e0cb820084a308fc1004247809e26bc22c88ac847b0ebc4f5422981c202f2073c1cd11bd037e1ef825b0471036606f80d8819f033c07342278266252a10fc403122d08661a5836a83a70b0c054406180c2111c30a40618c2a018404d81d280c3185410c85c50bde018210cc03707c9085e1bc84cc806f185401b81fc83a700dc167418588360b4a0a6c393089500de0a6863b0af20f3c1e583c5048a08f401b83b707720ddc20f83ed043206141b284cf0c6618f40e985990b3a166c1d084270b22085c2c9421983a215e20e9c53d014100de1238579047a091401b82290492089c2e982510b8a013c46f844d1132123c0484037806e15e40e985790452089c0f28219037500de30f8579076e17b431d83ab006e091c122823d049218cc128837906a2087c2f7c2c30c5517b62bc81b70141176e09c859588360cfc2c44579848e09141008956839f07e40e7453d86a2187a275c3b707290dae01888cb056502f601680bc834f230c0d3811d0d81069e08888c2817b047c4cf836b017903b60d380ec87c704dc27583e289b714f426d4571823625ba1bac13d06e915ae018893d12c10cb609e897283030654100417b8052017a002c181000a05ea195c0a11062068434f424b808222aa0d8c13d026e1f6a089c24b047e06c2075c10f09d6113407840d182262254068406d85ba281a02dc07100da016c07541c384da070a194c32b0ae20ca42bc432b86560cb42ca455b834202822a6c351014104060ef8100852b02ac14a4261850e09821b1c03106c50dc601983708a93116c2278416822b028c08a89408a7f01dc44c843f00162582271c3790c71045e1548a188007045c09b84e3089a264c000800303110f361e6836483b3076401c453b86f2269a022c045115514b604c89e08a1f072c4014507802e227224dc1d70935006e00b801b00d90d1e14981c0853b00c448c82b2839f27a404840a18e2e200402b81cf0d8e202409e896108b6117c26a8487053a201c19e89e505e602843af88c7113e1fdc33d8099099e0d1c29f40a190121c5c400805712c20a74403830508b60aa403b8811039e1b1c02080a1142e1eac407812112990a76283829d0ebd141e0e786c710121c5c400805712c2116c23c853b010e19ec22e844912aa0b0c28744c5823611ba050c29d100e20240e786c70272028422f87170a0e023c33d804d01321d52050c111101204e419e8305039e1b1c020847d090e22cc4e8815b062a028407082d9025a030214ec1cf12ee1b1a0e7c1cf100e0a743fb89a5089a226438b8809027a131214ec52d0e2e0a7433d804f039e201c404899f0767113444c8960853b073c40388090e2e00fc15b82d90a81073e0e78031005a0eca0e7c1cf0fee0bc43af89030cf6202438b813d0a0e24bc22d421b867e106c299829d0a91073e0e7821b10121c5c09e880112b625e43d5845b024a113c469875e843719ec1618800839f202438b813d0a9a19ec283837508b603943af82f10fee086c0e7454d8a9a02a448187f68a9b202438b813d12061fdc0e7845b098b25e440041cf8fe2113c262807f101e07140e745418c5204744b784db000214f622b89928a7720240978129142a1d7a298c0e507ad14b6024875e8a1f04cc0ee8a0f0fed14360fc821089d301040f0812d011912be01882a700ea0c2c21f844d095d09561d78254898b072c03f898b00620ece3af82f10fed0b260e5823308aa) (q (ReplayFast.packedGroup 6 0x53e1f482c0817702ec0e5824300aa221a0a2c2c5055d02ee02a8870816f0154469844d11321074438405591a6113444c84fd065a03c402a81cb038e02ec435405591a6113444c897301e20cb427e84550932015405d886f03f20ebc51180b681771ffc4ec87cc80ab234c22a84f9114a113444c8973115a015400380f109fa07e428a845108d6126412887d1026a046401688db00a60b744a480bb017205140a7820c84a3234c226889901e20cb427e820302121f3211cc521070106e61bc838707160b1426183ad07f2132a0b3c379039a127c1a882dd05b60b7c1c3838b073a0eb41fc8167080d02ce0078451096a115424580b30371070e19e8305027a0e7c1e0416d823200b4159416b84da070a068c82f0c1e03443db81091066039c12d87ec8247048c42841538842077c17282d302d624741ab834902da054a0b5c1df05da102c1c8826902d6094411c42d383be06f416984b684b71364025825b06b6247415b4415882a13f2152c2a512a10f5609e844b0a2d095e09b825686431064190425792f2116c23c895b021e27c20bbc44304ae0f540bb45b585861a922d8c03112b61f82284c0ef00760bac50f89ef0a12036406245a780ae20c416888368b4b209433f83cd104d162e3e580eb10c1159e4d2869e8a73164434c40858a72162c04285668a230a9c288459d828614ca225c33d0895166e1e687868b331964075864e8b27015c0eb88788b230b0c437415f81ca04f428b896702bd0dd6161802b06e903ee051810d026e03ea2bec76703ae20722afc1430ac5152e3f780eb0f41121609e89ac885f1f644ad886687ef12141fb424983d622c2122c1490a9610bc2af422b8d360f344334147849209140a3822a8aa321b42a088668a0b0b6450044ff8dc613fc206886689ff220c0e586e2885f03840ac842e890b046408686c288631534429412d825a279a217c5510afa05542b043a986ce14d21b1c7cb090a1e9a0a9c347033504060ef8267092e054c080421d860a0cc205bc119005a07e41d781cb085e0f3c27f8451000e0ea423580b7043a10c2011c5e10ef617941bb807f039e0d2c0118363033a2362145c13d05160cb227fc4ff0a0a140c2278469134626240404579894a0b5a0b9c1cd0999035e06b8172888f1f144ad8844812b225c4ee809487e7111c22d89648247186c30e807f103501a609180688437109410d40db8242036a1dec3f3077910ce19f84328aeb05ac4a14433876210ca2a4c6190c2e10c43ba444187fe0c6a04ac899112e025422080fc8a27152428a43bd83aa06f44a1851284c70ef413145718a9213f2213c67f0d3216fc2de807e87f71d643b085df0bba01fa123c55b048d0f9e1c682ce87b3026c47e42c7858e004a1d3c029009e068449843a5827a04dc35f4353863e0ffc2d843238646273a0c1c3d906a506064ea890f02d209cc0c08182870b09943df42b3826e256201ac2dd006904a6094831e851b0e144e982b28507212402b872484d30e4413482d302d60a34141437b8df607e43b842d791320b5a078c0f1026e15c2105c8eb0cd5081e103820b084e14021a9c3a906f611941d383a507f60d0c1a943a987ce0fa41d4450b86a20afa1f0c3e11275139e0ce890883ff043c28540d791b6018c0ff80d7028d10ee22784791406264a211c13708750f06182853e852b07540df410983be125c13381c1003e05ac10082990211054645288d112e500d605180350616044415f842309ce05441e04069852a01a22b1c54d06ce15d42b180850a6915d61b3854d0ae9014e0298728886310c4217405390ca2724226889908aa140c24c862100a6219203fc1cb086201fa2b8c89b12e510c622a84310899153e0ef8952897312e4211410584e20412029c62300a6219a247c323125512160e38252881b1034040446791e6227a218c4990a062264029442f8396262a214c311027e10a214ac2950c5a257a216c34b0691107e153841f0a290f6e086894086630a9c20f832c85af0cc416b43cd804a123a198c467066225ca1e1c3c307990d660e4835886e7015c266433580ae15c2145c9870669036600f80d88477104c1ed405383960ebc1bc81f906ee073c456846709fa25cc10783a503220dcc029828b047510a64b9841f88c6085a11fc425047d0e66516848501e10c8601889bb133a071408583210731070e084801f038508fe2dc829107fe08fc20f43ef91d61eca1f6c5b90522168a0bac1df02e90f9647f88de85370fc414d81be877f07a41ca43338b72161c19985b28647243c0c0c293030108fe1e483ef047e0efc1f640d9802e0362174c07505d10c5e175832285af01dc1f242d392ae0b4a0e8c1d1062d085e03b821681b30b5c06c82f8883f107c21485bb0862169a214c42f085a10a42d244c581ca013c262453d8082048404644b780320ada247c04f05a10afe21184b7057d11060fa848e8723077c22041f383e627ca10cc39104320c6a26ec2a306820572266c02d023213744b044bb854614da258c92311a511b623687328937047408c878a892f077c4eb43eb8d5e240c35641258f661d9c33e8125103503ee07d897885830fac160448f84be06fa13bc27904ed0c5602b831488f7239405044778d7a282c35a447383be251a236c64d12061c8222cc8eb0c910dd6072837480df005c037444780f2) (ReplayFast.packedGroup 6 0x1ae035868a8123018c27e81870d060edc0358057012207d4496813b077e243c1f040ad802a196a035c05700c6005402480c90cb2194403585710ca501ae00a80490192194401783b705a2231432b4063816621fc353806b00c602ec4438999015a0c5c20c814301d604f43f287e707ca0cfc0e581cd0a661ef40e887ae8177266442a87c9027e26643e4810f13bd02de20c831681671a9c1e6888680d70124031c0150f2d01564c980d10899014e19f8184805b081405b4017876e0b3a00ac06b002a014c02b800700aa00b41738903056e1a5400b806305fa19a2029c0550166035c02940b382da01ac02a801503ae240c336406b80aa014c0278119005a035c0d8895880ab01540298015023200b405980bb1326108c2268451113211ac06887cd04720134003804f00d61a52068c4a31132070a05dc0b310c204f400a8053023200b446981d713be114402680070d2611ac035c09d140200fc489806a816700b42c98993089a226420e81f500ae0b444ad805307021f6a041c09d015d015602a808300ae03540eb887a8107015407f801480ab015400a8119010621b434d808f827a277a041c119005a015c4ad82e7056e005c0eb89590fbe04d4095810280ab240c00ac053002a015401688d3089a226420e81f50702111a02ac0151089014e00a802d00aa023c0298083108220644c9844d11320cb4421408380a6023c0418055002a00b405981230212213a059c057005a264c2268899115a207a029c05300ae023c0418055023200b406880b313260b444ac844d026a2264456841d0c2a18440fa816b017502ce02b80b303ae20ba068c05300ae023c02a814501661854417868112c2226c068414580a6015c047802d13260b442268899115a20da029c08f00aa00b40298993028a11342d288990a2a0cb434a405380aa023c08c802d104a2184029832d0192116c3fe844f12d1051650082d9099e0d2c04780b10a82209c313837710d603240a9408f80aa0054047884901ff21b42a885050455023e04780d5805a015c05ec2d1110d02ee500891d04ce23c2047c08300aa046403d8835021213fc09e887a810701540168083085e020c21187e2810700b404189930846113444c808f0f6a015c16887b8811f13f419687cc8107015400a8119005a020c2ff87b70f9617f43e0807f09fa1f5c22d80c9089e25a43d3408380aa0464016895b014620940fc894110c1015600a8119005a02c402a808f016602ec05e818d1206143c21380ff010502f62a488468177005402a808f016601ec05b8843065a116c23c8401070902de1738903056a027c1f3831a816707e4258408f811e02cc00a802d1092217c4ad82370f9102ce047805500f60b9c0c68903056a027c18d82cf071a016c40b888d10ee071c1b9408f80aa00540478849120621b40af869a811f0464016805712b602a4059844d1132023c09a88db0fbd02ce0168083038e21540c6880c815312144b3896080ab005408c8055107e02a4411882d1072240c02b833f0a621a1a054c01500f602a440c88271206027c10d40a9805a015c4ad81d7103a1ee4173812b0639015602a8057002a02a41da840f131e0e5417381c5099a2072054c05500ae0054058807b0afa016e48182e7031a027c15a831b059e10dc1e180d480ab005440c890305ce06344d8898f0fd6209c0b9882a802b005402a8829002a015402b81d7106d005602a806111a6113444c802d002a02a402b82ab12b6075c4bc81350d421f6c317809d035600f41b2805a8153234c226889901661a5c04e80af015102ce28b8868802b234c22684bd1132115427c8457023201dc00a809d03fa02bc1db80a900ae107417481d7029e02844438167110902a64398869043621c200ac015040a234c22684bd1132115427c8457023201dc05480b300ae0aac20e85b505d2053c3538167014102ce29c88d308a211ac224844d11320a9c08c802d00ee02dc02780e50a2e017c3ff837106a2073405940b7802a0c4c469845509f2115c15386770d36127c1a881cd042e0b7c0dc4015816e02ec05e801511a6113444c841d097a015c0a7811905d2115427c845700ee02840a2887f10fa059e0b38116828b0284469844d113210740fa82dd093e0e042d84015817602f4469844d113210740fa802d12b600541c087d4802b02f405d805703ae0aac16e89490696005435040bd80aa20c4469844d113202ec016895b016e01544a480bd0a9a20ea05ec41d03ea26843dd40bb80aa20a405b8863129202ec2a6886e817721c405b886305ba25241a5801511a611442358a11096a112422b802d0176013c072805f09ce02f205dc2a70d3216fc10b8145069a0d3c1838309078d005604e88a103560054038822d045102de05b8055017621e44a4834b005a04ec2d340bb816e01544308949069604ec41340b791a6114c459844d113204f4463898512f207d424b858a80ab0464469844d1132114c24380550176094416c82dd04d202dc0fa802d10da256c1064269827a26b44bc887710ea263c4334251817601544698453090e113444c8119053a0d2c1288269027a26b44bc887710ea0ed41c1426984a2234c0168055089a2264436895b12f204d446d87e284a3234c02a844d1132094409e89790aa1094605d80b700aa00b42a8895b03ea08363f184971115)))) (q (q (ReplayFast.packedGroup 6 0x4f44b0898701590086509885a803b012450082d9002a1e3c2a08786803700c41594003803a000c00a801b0042008c059803b0ec6071c035403b802a094c07881c702121d1a011c021002a1dfa010c021003a000c0188023007620b44128055104d00ee0018021133221c407887ce80470bac4c7850880430074077803b0036000c15681df016e26640108439133a113444c841d03ea06f40df801f04ea09fa010c03112b6008420a811d06c50086018895b0fc5006e00e803d004205a40ed854f003623b414082cd03dd0076011806f038a00744e7816912a50076011806f00e626640e6801d0a96000a039c83b003b01bc00e802301de000c0e381cb01e226643d689bf03c610543e8406f803a008c001806f04a626ec2268899115a013428e819d039e0cb4435406f9076008c05d8023003a000c1bc8999006201bc4ad87ba80df209425787b4803b000c00e883d0062071c0e5881304461f944ad8874803b000c00e803110e202844ad82230fc50076001801d06a2223a00ec02301de00ec001801d13760dac4488455089a0b64039848b000a08b406280ab0fc500760ce802301de00ec00189bb06d6113416c88990a3a01bc00e804d018203142b5886d083a07d40d482730375008e0018031002a008c3b8876912b6015c3a4807b039a088c3ac407b802a15ac3b640238062005403d80230062005402b8253082a0f3c0e3828504461d8203dc0150f361e0c0e5806b84861e4a011c7810bd217ac03f4003802a000c03580490eda01ac267834b0092008c001801506ee1e440358a010192012400a85f302a501ae001885280c711141758a1f059e097418d402380062154001801500921e4a001c05d002a008c09e806b0092208c001811d0a820cf402a80d10002120c26989e508de05dc0ae40038006012441080b71035008e00180150046018c0e281c700f6240c2f185e70ef61d6c01e81810812123a03dc01500f6280416c85410f1203243ae407b827a00543be877b0eee1d6c19689d908b610ec3a5406380c2000c011801500c61e1c2a0823305b2113450080d10ef9018e011801512061de2011c04900c6217402480b710a201ec0e3802280f7047409e840d1091018e196845b089e012409e841700c61fe44cc8a210f8e10ec4274063889e105c011c049064626643f987a30622095a001c06100ba000c0e5813d134613e424c85030046018c0fc83af039e0ddc29d82d709c6083c1e9844d03220d0c25f81a509220d52031c049109208bc4cc87c880470dfc00a806300461df2031c13d06fe018403d84cf1402240c1a582d906ee150424d84fe80070174035804900c6208c18883790a7e000c226881b097e28843f4406b802a1d9c500890305b215043b54063802a012409287b3104601542a0802f05b2031c3f4406180c203ac035806313321f6c09e89df0216238a031c06101d601f403189990fa5018e035807b00c604f40d389de80fb01ac1e680eb0fb6018e4cc806180fa01ac031801500f601843b6809f079a04f44ef876b02160c7c10d8413107d018607580150ea20054030806b01fe0f3406b82230eb9018600a878f00d6013c047806b01d6018405f80150ea60f3406b8788811f0ecc0734061811e0184024806b002a166c3c7408f80c20124035801511ce042c047878e80c303e4048810900c102fe03e80b2812303e4048806180fa03ac3dd807d00c203ac0358025002a0edc0f480c30c061d3c46287d31326113444c850103ea062c1df8295125a15d407480be81870edc035813d0a2e0f344ef845b089e12cc061832101a9030e1db88c5021607a41db807d00c203ac03580250c0204ec0c583bf0aea030a07cc07d01d601ac07c87c30f660edc46283cd0f8103e603e8999002a1d9c048c3b702e901f6075806b004a018c101851508b6113c07c81010206024403e412381920282081c01502061d2c06485130e8d040e02487c48203013c01283cf002a04043e380490ea504064cc851508b6113c0278025079e080c00a877b0bee17d420b825b07f503e6081806b00c603ac080899901f100864878169052600840cc820081f3018c03580eb009e00941e787e100c601ac07581030202145422d844f082e080c07c812306461e92091c51508b6113c20b88df054e117425384610a0612cc0278025079e07e403b81228203145422d844f082e237c153845d094e118428184b3009e00941e781f9002a01dc08085d90e9a048e16182bd05ea0ac44e682070305040628a845b089e2674085804f004a0f3c00a879504060402081c06b00c6145422d844f009e00941e7820301d600540818123082e080c09f87dd06461ea209fc99d0216105c10182230202202a081c0eb0206005403580eb00c6013c01283cf0406048e3a781090f21040e02489990f8503fe00a878e81d701ac075899b089903ae0ff806a81870d2c07489fb0185035600a878681770bac4e540b3802a1dba056c30512210246085810080d701ac04880ac80d701ac34a4091816603ac048406b80d602ce05680490d1501ae02b8015006201ac05986590b320b4406b8656816700c44ad8091933219ba035c03100d600544ad80910cba2664338409180c600c402b82a9002a01dc1bc83cf0ca61a0c4b0897f06222664332406b812201ac22d844f015a26742b3810b03f5) (q (ReplayFast.packedGroup 6 0x1fc023800f000e01ec0498047002e003a049c00710360dd441240918016003c003824b106101ee00b876a8017023c02c8047001e002c00383a700420394274807a811f0164023800f0016001c04783a701ca13a43c2408f808e003c003882f002f026c00b407f8016001c03f808f074e03940248784811f003c02384ef000e20ba03fc00b02de001c007804709de0174195804f0a2e1174224817b01ca01fc024876a80ff013c005816f000e003c02384ef00ba0cac28b845d089205ec0728021009201ee02a878c808f001c43e8047001e1a94037c133010d011e0378047107501be0078901111e002c1cb859110ad011e007800707b221f2007c0010dd2001c0238205001d0186003804780021b82010c32d03f20082007c0070002003c37180b704ca1ae436183f701461b7418a86e6801f001c000800f0d9e02dc13286b50d7a1b44029807a801f001c00086e103f2000405b8265074a024c22d847900aa0f7c1d5803d001e1b1420086ba801702840058023008d0166003887e808f002c00389ed10f900861d8800e8017000400586e8801f117c27084610a06106c19f813d0512241a005c00700021b84000804708e5001e003800b036e0284003800b01361464010800f00b22212010c061001e001c00581b7049600841bc84310f1e222442983ad080a12e2030c0070016026c057400f80b2001c005824b01360084182833d001e131428b84630f2a148c10b400f80c2003c0054061827a0164003800b0496026c010807700c2025c182865d0caa0de4153846509be02b4057866080c3001c005809b015e01bc08d833d060a016403086a90a161a42037c11b027a0c1402c800b0042001c05684df09aa231c47a80970d190166003800b03d613ac003800b013625c400c824903d608d2026c5870b120e6c2c2400b800e023c00583b500fa01643508059011e01bc010807f001602443c7804910a600ac161804d048d024603f800b00de016401080e50a8e0e9c0918852811f01bc010807f09fa117c24381f900b2001c444834105460ec445189ab0fb6071429e80390f1e1a8408d89c280ff0164434407d81320b3a025c0410242036c046400b80160164442400b80b20084005804b0fb501ce07280b880df20dc02cc021060a0cf409e80590126118c03782170a4e01ac292406f80e601bc41d407380de01cc03dc055107d0166037800700b2026409e833d060a008447581430a4a01ec10b800b08c6145c332407b80de01cc41f8055000e04b402c809900421a14262837a80e701bc0038059013204f41828021083602b41ea84df09ca11e423180cb143501be0038059013204f419e802103f225cc22f84e1015a01bc039806b025a23ac03e8757001601ea03ec4c5022a19d203dc12d01321e743308023032a1d940d0856e80e7008409e805912e6117c27080ad00de118c0fc800701320cf4182857b0a4e050c1e583dd042e049c1fe859f0ad205542ac80d30c5a13a408986a9102a06842c6406f80b2008409e897308be121c23181f9000e026419e8305025a01540ee88eb028615ec2928573042e01bc0ae88a302361d4a037c209036a15ba035c29912ea0802030c221000d016609e833d000e23ac2ce404b91d6001a010c04b0042221c26287968097001c11086a6804304b4003401f83b2158a00dc181129d005650480a0801f0114003c03d001e001c50082d90092000435b83350db5001e00a80010dca0a9c0078007000201dc182813d0036020c37586e90dda0de449b80ac80370004375800700021ba4000821d0da5003e0008077001e007c010801b009e00741bc86d90dca0a9c28884c908c608e436040218002191400f800f002a000437283050dd6000420f86d2801f003c00fc00700021ba2007c0010dd60004372804900021adc06884d3090604f419e8379009201dc08d891b02b60b6407080b5056e0c0c17f804b01be0bcc29488a8800f0004372813d067a0c1400e801f00020154010883f0b92172c0fc832d0516042422d846108be1b1423c84e1022210040d180fd11460f8c19b86bb001e001c05280a704c20a1c150832309521b2423a84d1087a033c17b819f06de064a010c1df027a0c1400e801f000202b426f84e508f2118c19681090d7a1b3408881a301fa015c0104055876a077c4fa404d876a10440f7401f803e007201dc059035e0ef200fc3b7077e10441db83bf0806075401e804d052a07040fa8055003e0c1419e813d00c200ec056406180021b7c08389b50216065a02ac305000204f401d80ad0d8a044404a8368807700ec272404d876e0efc189827904ce07540a1803d027a0a6c00086ed0836069c2b2403d80021b92005c04d001600f4026c30b06f20fcc10b80070902068a01ec011031100ee2318984806f009c072896b05c1008e0f888bf129e010c47789d5030209cc10a88e08043097c07b8920803b0004375401b8002191200ac6d90003000403040038102224c29d40018006005404e80830002018c3cb879904361e3a000c001002a1e5c00d8001003a000c04e8755009a216401880bc803721fc000c00110c6000400e80150f0e2134018895b13321f52000c01d002a00043c7800110a6000c04e875500b201340778507023a00c400d8959026a080c01b87db0c5e09ac07640018006020c01080550002) (ReplayFast.packedGroup 6 0x16e41d181f707e20d0c15d85a10b9e098a02cc32500b101860008379022e10fc153871e80b30c6c19380590aee160402dc2fb04750166095814280af14ac2d7843f064e0c942bf80dd0b59013e167809913f2042c02580470007072c001404b80021ac201ec00700160ebc010803d008f000439f403d80020eac167809907621d0c01bc00100261ac2010c00108d90076000873a8027103c007c395038a0862005c0010e39001e39980018002003c00388788003003c00086e5001e0074005806f0d45002e00e8013001e002c1bc83af120204cc4f680870cf21a240e48058803b004c007800b13da0074406890110aa147c436401d93da04cc009800f00160de41d78515085608f422d836d0c12181c27984b312021fd4112802b085a0a32009c013001e20da009c01307b2003c01e4013800e00043708013001e001c04b882e802723ac00387d5000e004c00e8021036e1a02010c8a708b61174224847900ce013c0f68043026e001c03b81b7011a0f143b5810b0146009c01b88c902c60b1a00ec00f000e2012009c00f000e1a74453845b08ba1124096800f000e004c00e814d0f09007600780071095004e014804f00ee0a9c04880e500be019c01480a3021a004c0b882e0801f0074096800e803b0074010800b008e003c00089990dd6023c36040478096003a010c00f0042011c025c00100921b62023c02100021bac00582a7003a013c1bc84c90042003c00089990d8100860078977001e092c024801d009e002c003883510360de415384c900961eda00ec021001e25dc010800f0496007400388308043001c00086e1001e012400e800b0002266401086410c8e18fc15383790c861322010c00f1332000402480b10016018c0a1809d08ee1b2c36a82a706f2132402b86cc803b003c024800f0016000400e899900421904323863f054e10a2010c061001e007e07789ef01b204c200ec007003a2134007812f010e1a2a00ec01d000e007c43f801d003e003c09780870d4d007e0078977001604f4003833102a20c4433581d90f4d0076025800f808e003c11b8020801f011c00e800b06fe24040358039010e050c09e81c50216007c00e806b010e042c007805b008e24040a1813d00f6207c256847d08be0c4419680fb109101ee3e28087021600e40ec81c500160dfc2b1406b80d600740238901001604f403d80930cce19cc0a889ed0cc5024e0078027009e039428b845d0892017c0d080470296007203dc06b00b61eea035c00f003a011c04981f508fd016e02383d900390086023801d00160dfc02d82ad004206dc04d83a1028604f42a683a88043002c035837900b60a9c023801d001e04f4165807b004205444f688eb0f6101ee00e807b010e20fc19f806b083604f4023809502520ffc2ca856d07960f7406985a902aa157204ac01d00f6021c005805b001e01ac1bc82a7059619941ba87b480d7016c023801d00d601bc007868706ea20b2035c06b008e007409988eb003a021c02d800f0286025400588170d561f9c1a881a106b1025609e815f067e19cc086856080d7011c4f6801c80b7016c04a8047003a240403589ed0ff600843f44095808e0074480805b10b2007404a800a80b7016c00e800b06fe0eec04d809f0a32216204fc01d008e002c1bf83bb0136240410d885a812b01ec0438095047a00843484095803a011c480800f107e014c1f7407b803a04cc023406b803a01ac043810b00f6208c14180a910bd01ee0238901003901ae023801d001e2404411868f02be217a02cc00b06a20c7416c8387117625ea023c04700b20ee402dc01d01360b3a02cc01d008e003c0038059009e039402d83d7067e220202dc10b13fd016600e8047012e01ea023c0071062016400e800f0016001c0fc8093008e08f405083fd0fa9011e023801d001e001c34081f90126082a023c221003b003c0238061003a016c04a809f028e000401085cd025601aa04fc09500021b3441f833f0836002c1d6813d00c20de44bc846108be140c27083a306720aec0958352812b000404a86bd00a620fa04ac1f90126000401086c480b7002c0078047003a0de4030837f0002016c04a809f0d82000418880a501f61b5a052c3110662002a04fc0010d9a0bbc35e4095846e0182035c8db04ce089403588f08127028c1ed40478002011c00386e0808f011c00780010106190c000896108b611e420082370d8101fe2ab85550736154a023c0010dd60004376833f0836002c1d6823f059a086a007c0010d6e011c00781b70edd003e023876f0142003c048813d00fe024c480809b00160dfc1a883670a8a14d40ac83cb01a614ba03fc039010e14b40e2810b028601fc049c9010ef101fe005837f055a158a023c0470122003c28b82a308b612cc03f89ed001608f4050407f80161e7c48089ed0266104c3be8a1d0ec5011e048804700de197a023c0910042011c1c78090808f01bc330400f800e1e1c02389ed120202841ec877900160dfc03f8773039204f4007865f010e14b4085855e80ff1dbc00581c900fd02460038786811f0c4420f407f80160ebc28685790929011e00086b6801f002c09e800f0a3e1e0a007c00b03f20952005c00f008e002c03f82cd03e501fe005800f044e011a03dc0070d3d002e00580070d3e011c502800e80170244005808f00b2))) (q (ReplayFast.packedGroup 6 0x4c0258005000202e2009c0950012280416c8a068023000c003400f8026003c02580030022002404c81e48023001403d80110175003e16c8003001e001c1548305067a006445a807c803318a4269833d060a01d44fe88b50165003e00782b905b2000c1b080070032281c048401985b200bc061400f800600fc007401380062804007c009000d000e007805b00062404025802500c202040168119003a011c0108379046e009c04f400f9206000e040800f0006006404180130096008608c8061003a018c19f80530836027c0958a2907fe15b2009c01300c100660308059001e000c02d80130096074c039801900b6074c25580a480330e84006804a8007003c02c800300b6018400980290095004e18980128007003c02c800300de012a009c011008d000e00e8047001604640e5899d08aa13e42268075054e0c4c0308067006e00f40108003022e03cc1be83bb061a0d3c1a68425080d003e02c801900160014025800f003a00140258119002601841d5800500962674229848708aa131c031833f0546106c0b0843501c20fd4180830305aa0be41268051079216a2014c2ab00cd009e1e8891480470074036808080270ed40094019800a012c1db81fd00b6003603381d300b1002600e805b00c2008c0258009001a006402c899f0092020200cc04b00ea1134182811700cd00361bc80750a22115c4ca4009808e016c0308023009600740068097060a009402a80c900c6028419d804905a602040fa811f0012002c1db8018801b016403381d3001624a400680a106460202011c061000a0004023401b806200943454019843e0efa00bc33d00390036161834480130ec4246400580c2005c47580050012001c16683de80130024005805500460784113808b06be015c047895303820684151826f0a6d001600480050016078400688bd0112022c1af804112a60704137827700aa0d2c2ad84bb00310036166800c803302d401a80bc801b015427481e100720e5400681bd03820d1c0a08279052e09c40cd8201049e090407a8149048a01fc0ab804c801b07841ca8055004613a4004800b00720064046827904fa06fc0ca800d016a02f40608068801b0a8c1a0855b0b1d00260f0803900b50016002804900b100160028059012e054c0bf400583c2010c00d40018442016c1bf802b02de00340048005000100261a588b9017d00160d0802903920ebc4c080f28003003401581c9002206840148001040608840b781b3075e0de41bf802702fe22e416c834b01e613c427a84f709f612942248489116611a40bc800502fa084c004816505420a7c02f815901c60c64118849d14561282013c0bf06ce0212000c00d04060884015816f036607241d7801106f20dfc08d8001017e0d9c28d807703420212000c02b0066004408d800d039208840bf88b905b20d2c07984f109ea13dc44b844908d622cc01382a50001009e01981a101ca25f4013400d801600340228058801b079c027824b002202b408d800c809f0044015835100f20ab40b7837f006a013c0a18367018900361258011044202b416e800d013501e619e804f006a026a027c24b015d00ae02788eb0126088402d8059013e00ac153801106f2028c07282dd00f1028e1e28080812723ac027801106fe024c05180a7017e00d2053c12d0121013e47582210022029c0bf82d9025a028c088800d009d029e008822107fa23941e2810b003a0e4c006c91b09a6135c44b800d08d62334053802701590046003813308f60044003890100b10046156816f0196088402d800b00220b0c03340cb87b2001a063c1d9017d00561d680628023005402c400d802200344fe40c58272160a061c4db0c5101e603c830b06ba258a060c33d080204e423340018002116205fc001137902f6000870e8177000439a40b980021cba05ac0010dfd02ce00086fa815f000437b40ad80021bba055c0010e6102a60008702814f000432440a580021c1a051c0010e01027e000870a8137000438440978002175a04ac0010de9024e000871081230004378408f80021ce2040c0010df101f600086fc80f7000439b40778002192a039c0010e5501ae000871a80d3000439e406780021cb2030c0010e81016e000864c80b30004390405780021c4a027c0010e2900f600085d4806f00042e84027804e01ca010c2cf013a007401b802100b500de00082cf013a007402783130132008401b83ea80430b3c04e801d0626017401e800b1206015c02c80130041016600080590e4e003e20c800e80af0b3c04e801d0626017401e800b009e015c18d831f05c6018403182a3067e168a031c0010e8501860008051052209ec17c828f06660ca419f81cb0e89016e000831300ba00f4005807d0d660166151841b067e0fb202bc001009e0ffc201831300ba00f4005805900b6000c29d811909ee1304219805705e21bfa02dc0010e8a106c19f85b880b3000420180590396071c3a28719035a0a8c20d83990b561c341ee827d0209013e189805d007a013c0054059800226ec22a84f9098e0e24219874480af000439183790396000c46b8119021e00bc379870500d21c42027c2cf0132104c027804b00020c6c4fc810b00ea011c1bc81cb0102115422684f90a0603cc515834b07a6133c02b8061061a0c4418780590b2e016c2d9832f09da) (q (ReplayFast.packedGroup 3 0x240308379002a047416488d50016073403280a08003000402a80468003001c000808300110006006804b00020182006c0030092016400380311326115427c800b0396000c1bf8049001a02fc007400d800e00c44c9845509f2002c0e5800d001f03cc030400d938a000a003c007001a011c05b8002801b0184003800500062664175804906f226e418b80150882100c008805b0036235c0e5800d001d004600f8002801f050c054806b0bb620fa002c003025a012a001c00300b200440028023009500160088003003a02040338305000a003c04380170216031c15f400f80b60b0c2a14003803a000c003800f0156) (ReplayFast.packedGroup 2 0xa018400680470002018c001804900b200f401b80070162002402e811d001e002c1d882a3133a11542298499090e124c26e80cd0022071c19180a080230844109818f03ee0964238400f800e002400180ef001a011c04b809d00e2170c01d8754801b000c0248059006200040318007080a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14703 : (runProg 6 (evenMask 217) (s14703,get4 s14703 0) p14703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h100 h102 h103 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1199 u71 71) u119 119),(R u121 Z3144 121),Z6272⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7839 u52 52) u116 116),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u94 Z1544 94),Z3449,Z6823⟩,⟨(R Z665 u69 69),(R (R u108 (R Z2274 u100 100) 108) u112 112),Z3823,(R Z7054 u71 71)⟩,⟨Z909,Z2766,Z5288,(R Z7262 u99 99)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z7649,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u57 (R u27 Z1269 27) 57),(R (R Z3262 u111 111) u119 119),(R Z6577 u99 99)⟩,⟨Z406,(R u16 Z1623 16),Z3572,(R (R (R Z6874 u52 52) u111 111) u116 116)⟩,⟨Z702,(R (R Z2380 u102 102) u109 109),Z3891,(R (R (R Z7133 u52 52) u71 71) u116 116)⟩,⟨Z1001,Z2824,(R Z5689 u112 112),Z7308⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7735 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1380 91),Z3322,Z6721⟩,⟨Z507,(R Z1791 u39 39),Z3645,(R (R Z6928 u52 52) u116 116)⟩,⟨(R (R Z771 u71 71) u80 80),(R u16 Z2451 16),(R (R Z4866 u8 8) u100 100),(R (R (R (R Z7168 u52 52) u71 71) u116 116) u119 119)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u121 Z2932 121),(R (R Z6014 u52 52) u116 116),Z7356⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7782 u99 99) u111 111),(R Z163 u8 8),(R Z163 u8 8)⟩,(R (R Z1469 u21 21) u30 30),Z3388,Z6763⟩,⟨Z565,(R Z2141 u44 44),Z3754,(R (R Z7023 u52 52) u116 116)⟩,⟨(R u16 (R Z803 u8 8) 16),Z2586,(R Z5066 u112 112),Z7212⟩,⟨(R u85 Z1131 85),(R u121 Z2977 121),Z6193,(R (R Z7392 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7557 u52 52) u111 111) u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1212,Z3192,(R Z6384 u111 111)⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R (R Z7845 u52 52) u111 111) u116 116),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u27 Z1570 27),Z3491,(R Z6843 u111 111)⟩,⟨(R (R Z670 u69 69) u109 109),(R u37 Z2284 37),Z3833,(R (R Z7063 u71 71) u111 111)⟩,⟨Z933,(R Z2777 u38 38),(R Z5297 u112 112),Z7280⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u91 Z1295 91) 121),Z3275,(R (R (R Z6585 u52 52) u99 99) u116 116)⟩,⟨Z429,(R u37 (R u1 Z1672 1) 37),Z3593,Z6882⟩,⟨Z706,Z2388,(R Z4443 u112 112),(R (R Z7139 u71 71) u99 99)⟩,⟨Z1026,(R Z2831 u39 39),(R Z5737 u112 112),(R Z7315 u111 111)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7739 u99 99) u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1385 91),Z3353,(R Z6732 u71 71)⟩,⟨Z511,(R u37 Z1885 37),Z3663,Z6958⟩,⟨(R u16 Z778 16),(R (R Z2537 u97 97) u117 117),(R (R Z4888 u8 8) u112 112),Z7176⟩,⟨Z1108,(R u121 Z2938 121),Z6097,(R Z7360 u119 119)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z7787 u52 52) u99 99) u111 111) u116 116),Z188,Z188⟩,(R u94 (R u85 Z1482 85) 94),Z3413,(R Z6770 u99 99)⟩,⟨(R u108 Z595 108),(R u108 Z2155 108),Z3776,(R (R Z7031 u52 52) u116 116)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2591 u116 116),(R Z5108 u112 112),(R Z7229 u99 99)⟩,⟨(R u94 Z1136 94),(R u57 (R u27 Z3014 27) 57),(R Z6197 u99 99),Z7502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7562 u52 52) u116 116) u119 119),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1225 u8 8),(R u94 Z3199 94),(R Z6476 u111 111)⟩,⟨(R (R Z323 u8 8) u39 39),(R u91 Z1586 91),Z3509,Z6847⟩,⟨(R u16 Z675 16),(R u37 Z2291 37),Z3861,(R Z7085 u71 71)⟩,⟨(R u27 Z945 27),(R (R Z2800 u102 102) u117 117),Z5425,(R Z7284 u111 111)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7674 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1330 u30 30),Z3282,(R (R Z6689 u52 52) u116 116)⟩,⟨Z459,(R Z1735 u38 38),Z3632,(R (R (R Z6897 u52 52) u71 71) u116 116)⟩,⟨(R u94 Z716 94),Z2398,(R (R Z4758 u8 8) u100 100),(R (R (R Z7143 u71 71) u99 99) u119 119)⟩,⟨Z1036,Z2868,(R (R Z5773 u100 100) u112 112),Z7319⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7757 u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1393 91),Z3375,Z6750⟩,⟨(R u91 Z541 91),(R u57 Z2067 57),Z3719,(R Z6977 u111 111)⟩,⟨(R u16 Z784 16),Z2560,(R Z4930 u112 112),(R (R Z7184 u52 52) u116 116)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R u121 Z2945 121),(R (R (R Z6153 u52 52) u71 71) u116 116),(R Z7367 u99 99)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R (R (R Z7792 u52 52) u99 99) u116 116) u119 119),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u94 Z1530 94),Z3432,Z6776⟩,⟨(R u108 Z607 108),Z2161,Z3810,(R Z7039 u71 71)⟩,⟨Z885,(R Z2616 u52 52),Z5214,Z7235⟩,⟨Z1140,(R u121 (R u91 Z3040 91) 121),(R (R Z6219 u52 52) u116 116),(R (R Z7508 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7643 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1237,(R u94 Z3204 94),(R Z6535 u99 99)⟩,⟨(R u104 Z392 104),(R u91 Z1596 91),Z3550,(R Z6853 u99 99)⟩,⟨(R u16 Z682 16),(R Z2355 u38 38),Z3874,(R Z7092 u71 71)⟩,⟨(R u91 Z979 91),(R Z2805 u102 102),Z5494,(R (R Z7289 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7680 u111 111) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1357,(R Z3316 u112 112),(R (R (R Z6693 u52 52) u116 116) u119 119)⟩,⟨Z481,(R (R (R Z1761 u97 97) u100 100) u102 102),Z3639,(R Z6915 u119 119)⟩,⟨(R u16 Z728 16),(R Z2407 u39 39),(R Z4793 u8 8),(R Z7162 u71 71)⟩,⟨(R u85 Z1073 85),(R u104 Z2905 104),(R Z5849 u112 112),(R Z7338 u111 111)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7764 u52 52) u116 116) u119 119),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1402 27),Z3382,(R Z6759 u111 111)⟩,⟨(R u91 Z554 91),Z2117,Z3746,(R (R Z6997 u52 52) u116 116)⟩,⟨(R u16 Z796 16),Z2574,(R Z4972 u112 112),Z7203⟩,⟨(R u85 Z1127 85),(R u57 Z2954 57),Z6169,(R Z7386 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z7833 u52 52) u111 111) u116 116),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u94 Z1536 94),Z3443,(R Z6801 u111 111)⟩,⟨Z639,(R (R Z2222 u99 99) u111 111),Z3816,(R (R (R Z7049 u52 52) u71 71) u116 116)⟩,⟨Z904,(R u37 Z2703 37),Z5221,(R (R Z7253 u52 52) u116 116)⟩,⟨Z1158,(R u57 Z3111 57),Z6237,Z7528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7536 u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1201,Z3158,(R Z6276 u111 111)⟩,⟨⟨(R Z272 u38 38),(R Z7840 u119 119),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u94 Z1548 94),Z3469,(R Z6824 u111 111)⟩,⟨(R (R Z666 u69 69) u109 109),(R (R u108 (R Z2275 u100 100) 108) u112 112),Z3824,(R Z7056 u71 71)⟩,⟨Z930,Z2771,(R Z5292 u112 112),(R (R Z7263 u99 99) u119 119)⟩⟩,⟨⟨⟨Z35,(R Z7650 u119 119),Z35,Z35⟩,(R u57 (R u27 Z1270 27) 57),(R (R Z3263 u111 111) u119 119),(R Z6579 u99 99)⟩,⟨(R u1 Z411 1),(R u16 Z1626 16),Z3574,(R (R Z6876 u111 111) u119 119)⟩,⟨(R u94 Z703 94),(R (R Z2381 u102 102) u112 112),(R (R Z4023 u8 8) u112 112),(R Z7134 u71 71)⟩,⟨(R Z1011 u52 52),(R Z2827 u39 39),(R Z5734 u112 112),Z7310⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7736 u99 99) u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1381 91),Z3341,(R Z6722 u99 99)⟩,⟨Z508,Z1822,Z3653,(R Z6930 u119 119)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u57 Z2490 57),(R (R Z4876 u8 8) u112 112),(R (R (R Z7169 u52 52) u71 71) u116 116)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u121 Z2933 121),(R (R Z6016 u52 52) u116 116),(R Z7357 u111 111)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z7783 u52 52) u99 99) u116 116),(R Z164 u8 8),(R Z164 u8 8)⟩,(R Z1470 u30 30),Z3390,Z6765⟩,⟨(R u16 Z570 16),(R u108 Z2144 108),Z3756,(R Z7025 u119 119)⟩,⟨Z830,(R Z2588 u116 116),Z5067,(R Z7213 u119 119)⟩,⟨(R u94 Z1132 94),(R u121 Z2980 121),Z6194,(R (R (R Z7393 u52 52) u116 116) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7558 u111 111),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1214,(R u94 Z3193 94),(R (R Z6385 u52 52) u116 116)⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z7846 u111 111) u119 119),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u27 Z1572 27),Z3495,(R (R Z6844 u52 52) u116 116)⟩,⟨Z671,(R u37 Z2285 37),Z3839,(R (R (R Z7064 u52 52) u71 71) u116 116)⟩,⟨Z934,(R Z2778 u38 38),Z5321,(R Z7281 u119 119)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7657 u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1296 91) 121),Z3277,(R (R (R Z6586 u52 52) u99 99) u116 116)⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1678 1) 37),Z3596,(R Z6883 u119 119)⟩,⟨(R u94 Z707 94),Z2389,(R Z4575 u100 100),(R (R (R Z7140 u71 71) u99 99) u111 111)⟩,⟨Z1027,Z2859,Z5749,(R (R Z7316 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7754 u111 111),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1387 91),Z3359,(R Z6738 u71 71)⟩,⟨(R u27 Z515 27),(R (R (R u37 Z1888 37) u38 38) u39 39),Z3666,Z6972⟩,⟨(R u16 Z780 16),Z2541,Z4904,Z7178⟩,⟨Z1111,(R u121 Z2941 121),Z6099,(R Z7364 u99 99)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7788 u99 99) u111 111),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1487 85),Z3415,Z6773⟩,⟨(R u108 Z600 108),(R u108 Z2156 108),Z3780,(R (R (R Z7032 u52 52) u116 116) u119 119)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2593 u116 116),(R Z5141 u112 112),Z7232⟩,⟨Z1137,(R u57 (R u27 Z3015 27) 57),(R Z6199 u99 99),(R Z7503 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7564 u119 119),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1227 u8 8),(R u94 Z3200 94),(R (R Z6477 u52 52) u116 116)⟩,⟨(R (R Z324 u8 8) u39 39),(R u91 Z1590 91),Z3512,(R Z6850 u99 99)⟩,⟨Z676,Z2329,Z3866,(R Z7089 u71 71)⟩,⟨Z959,(R (R Z2802 u102 102) u117 117),Z5458,(R (R Z7285 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7675,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u94 Z1344 94),Z3288,(R (R Z6690 u52 52) u116 116)⟩,⟨Z469,(R Z1737 u38 38),Z3633,(R Z6900 u71 71)⟩,⟨(R u94 Z717 94),Z2401,(R (R Z4777 u8 8) u112 112),(R (R (R Z7159 u52 52) u71 71) u116 116)⟩,⟨(R Z1038 u116 116),Z2874,(R Z5819 u112 112),Z7333⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z7759 u52 52) u111 111) u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u27 Z1396 27),Z3376,Z6752⟩,⟨(R u91 Z544 91),(R u57 Z2074 57),Z3742,(R (R Z6978 u52 52) u116 116)⟩,⟨(R u16 Z787 16),(R Z2563 u52 52),Z4932,Z7185⟩,⟨(R u85 Z1124 85),(R u57 Z2951 57),(R (R (R Z6154 u52 52) u71 71) u116 116),(R Z7383 u111 111)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R (R Z7793 u52 52) u99 99) u116 116),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u94 Z1532 94),Z3433,(R Z6777 u119 119)⟩,⟨(R u108 Z611 108),Z2170,Z3811,(R Z7043 u71 71)⟩,⟨Z887,(R Z2618 u52 52),(R Z5215 u112 112),(R Z7236 u119 119)⟩,⟨(R u94 Z1141 94),(R u121 (R u91 Z3041 91) 121),(R (R Z6220 u52 52) u116 116),(R Z7522 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7646,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1238,Z3219,Z6545⟩,⟨(R u104 Z395 104),(R u91 Z1597 91),Z3551,(R (R Z6854 u99 99) u119 119)⟩,⟨(R u16 Z684 16),(R (R (R Z2376 u102 102) u109 109) u112 112),Z3875,(R (R Z7113 u71 71) u111 111)⟩,⟨(R u91 Z980 91),Z2811,Z5496,(R Z7290 u119 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7682 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1377 27),Z3317,(R (R (R Z6694 u52 52) u116 116) u119 119)⟩,⟨Z484,Z1773,Z3641,Z6916⟩,⟨(R u16 Z732 16),Z2438,(R (R Z4803 u8 8) u100 100),(R (R (R (R Z7163 u52 52) u71 71) u111 111) u116 116)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z2907 u116 116) u119 119),(R Z5850 u112 112),(R (R Z7339 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7765 u52 52) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1424 91),Z3384,(R (R Z6760 u52 52) u116 116)⟩,⟨(R u91 Z555 91),Z2126,Z3749,(R (R (R Z7005 u52 52) u99 99) u116 116)⟩,⟨(R u16 (R Z799 u8 8) 16),Z2577,(R Z5005 u112 112),Z7205⟩,⟨(R u85 Z1128 85),(R u57 Z2955 57),Z6171,(R (R (R Z7388 u52 52) u111 111) u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z7835 u111 111) u119 119),Z247,Z247⟩,(R u94 Z1540 94),Z3445,(R (R Z6802 u52 52) u116 116)⟩,⟨Z640,(R u108 Z2252 108),Z3817,(R Z7050 u71 71)⟩,⟨Z905,(R u37 Z2712 37),(R Z5228 u112 112),Z7254⟩,⟨Z1167,(R u57 Z3117 57),Z6239,Z7530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7552 u111 111),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1202,Z3172,(R (R Z6277 u52 52) u116 116)⟩,⟨⟨Z287,(R (R (R Z7843 u52 52) u111 111) u116 116),Z287,Z287⟩,(R u94 Z1550 94),Z3470,Z6826⟩,⟨(R (R Z668 u69 69) u109 109),(R u37 Z2278 37),Z3825,(R Z7058 u71 71)⟩,⟨Z931,(R Z2774 u38 38),(R Z5293 u112 112),(R Z7278 u111 111)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7654 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 (R u91 Z1284 91) 121),Z3264,(R (R Z6581 u99 99) u111 111)⟩,⟨(R u1 Z417 1),(R Z1657 u80 80),Z3575,(R (R Z6878 u52 52) u116 116)⟩,⟨Z704,Z2383,(R Z4227 u112 112),(R (R Z7135 u71 71) u119 119)⟩,⟨(R Z1013 u52 52),(R Z2829 u39 39),(R Z5735 u112 112),(R Z7311 u99 99)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7737 u52 52) u99 99) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1383 91),Z3351,(R (R Z6727 u52 52) u116 116)⟩,⟨Z509,(R (R (R Z1843 u40 40) u44 44) u52 52),Z3656,Z6931⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z2511,(R (R Z4883 u8 8) u112 112),(R Z7171 u71 71)⟩,⟨Z1095,(R u121 Z2934 121),(R (R Z6086 u52 52) u116 116),(R (R Z7358 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z7784 u99 99),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u94 (R u85 Z1475 85) 94),Z3403,Z6767⟩,⟨(R u16 Z576 16),(R u108 Z2145 108),Z3757,(R (R (R Z7027 u52 52) u111 111) u116 116)⟩,⟨(R u1 Z833 1),(R Z2589 u116 116),Z5072,Z7214⟩,⟨Z1133,(R u121 Z2981 121),Z6195,(R Z7395 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7559 u111 111) u119 119),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1222 u8 8),(R u94 Z3194 94),(R (R Z6387 u52 52) u116 116)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z7848 u111 111) u119 119),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1584 91),Z3505,Z6845⟩,⟨(R u16 Z672 16),(R u37 Z2287 37),Z3841,(R Z7065 u71 71)⟩,⟨Z935,Z2790,(R Z5333 u112 112),Z7282⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7658 u99 99) u119 119),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1307,Z3278,(R (R Z6657 u52 52) u116 116)⟩,⟨(R u65 Z443 65),Z1712,Z3613,(R Z6891 u71 71)⟩,⟨(R u94 Z714 94),Z2392,(R (R Z4741 u8 8) u100 100),(R (R (R (R Z7141 u52 52) u71 71) u99 99) u116 116)⟩,⟨Z1029,Z2861,(R Z5764 u100 100),Z7317⟩⟩,⟨⟨⟨Z88,(R (R Z7755 u52 52) u116 116),Z88,Z88⟩,(R u91 Z1388 91),Z3372,(R (R (R Z6744 u52 52) u71 71) u116 116)⟩,⟨(R u27 Z518 27),(R u104 (R u103 Z2047 103) 104),Z3670,(R Z6973 u99 99)⟩,⟨(R u16 Z781 16),Z2547,Z4910,(R Z7179 u99 99)⟩,⟨Z1114,(R u121 Z2942 121),Z6100,(R (R Z7365 u99 99) u111 111)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z7789 u99 99) u111 111) u119 119),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1493 85),Z3417,(R Z6774 u111 111)⟩,⟨Z605,(R u108 Z2157 108),Z3784,(R (R Z7033 u52 52) u116 116)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2594,(R Z5177 u112 112),(R Z7233 u111 111)⟩,⟨(R u94 Z1138 94),(R u121 (R u91 Z3029 91) 121),(R (R Z6217 u52 52) u116 116),Z7506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7565,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1233,(R u94 Z3202 94),(R (R Z6478 u52 52) u116 116)⟩,⟨(R Z326 u39 39),(R u91 Z1591 91),Z3545,(R (R Z6851 u99 99) u111 111)⟩,⟨Z678,(R Z2351 u38 38),Z3868,(R (R Z7090 u71 71) u111 111)⟩,⟨(R u91 Z967 91),(R (R Z2803 u102 102) u117 117),Z5487,(R (R Z7287 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7676 u119 119),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 Z1350 94),Z3289,(R (R Z6691 u52 52) u116 116)⟩,⟨Z475,(R (R (R Z1759 u97 97) u100 100) u102 102),Z3635,Z6905⟩,⟨Z724,(R Z2404 u39 39),(R Z4778 u8 8),(R Z7160 u71 71)⟩,⟨(R Z1040 u116 116),(R u104 Z2899 104),(R Z5847 u112 112),(R Z7334 u99 99)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7761 u111 111) u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1399 27),Z3378,Z6754⟩,⟨(R u91 Z548 91),(R u121 Z2093 121),Z3743,(R Z6980 u119 119)⟩,⟨(R u16 Z789 16),(R Z2565 u52 52),Z4933,(R Z7186 u119 119)⟩,⟨(R u85 Z1125 85),(R u57 Z2952 57),(R (R (R Z6155 u52 52) u71 71) u116 116),(R (R Z7384 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7794 u99 99) u119 119),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u94 Z1533 94),Z3434,Z6778⟩,⟨(R Z612 u80 80),Z2181,Z3813,(R (R Z7044 u71 71) u99 99)⟩,⟨Z896,(R (R (R Z2641 u99 99) u116 116) u119 119),Z5216,(R Z7248 u99 99)⟩,⟨Z1148,Z3052,Z6222,(R Z7526 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7647 u111 111),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1258 27) 57),(R (R Z3258 u111 111) u119 119),Z6547⟩,⟨(R u104 Z398 104),(R u91 Z1598 91),Z3563,(R Z6869 u111 111)⟩,⟨(R u16 Z686 16),(R (R (R Z2377 u102 102) u109 109) u112 112),Z3881,(R (R (R Z7114 u52 52) u71 71) u116 116)⟩,⟨Z989,Z2813,Z5498,Z7291⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7683 u52 52) u116 116) u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1378 91),Z3319,(R (R Z6698 u52 52) u116 116)⟩,⟨Z485,(R Z1787 u39 39),Z3642,Z6920⟩,⟨(R u16 Z733 16),(R u16 Z2439 16),(R (R Z4849 u8 8) u100 100),(R (R Z7166 u71 71) u111 111)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u57 Z2929 57),(R Z5993 u99 99),(R Z7341 u119 119)⟩⟩,⟨⟨⟨Z141,(R Z7766 u119 119),Z141,Z141⟩,(R u91 Z1429 91),Z3385,Z6761⟩,⟨(R u91 Z557 91),Z2135,Z3750,(R (R Z7007 u99 99) u119 119)⟩,⟨(R u16 (R Z801 u8 8) 16),Z2584,(R Z5041 u112 112),Z7209⟩,⟨(R u94 (R u85 Z1129 85) 94),(R u121 Z2973 121),Z6177,(R Z7389 u111 111)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7837 u52 52) u116 116),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u94 Z1542 94),Z3446,Z6819⟩,⟨Z642,(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3818,(R (R Z7051 u71 71) u119 119)⟩,⟨Z906,(R u37 Z2714 37),(R Z5261 u112 112),(R Z7255 u119 119)⟩,⟨(R u85 Z1175 85),(R u57 Z3118 57),Z6269,(R Z7533 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7553 u52 52) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1205,(R Z3181 u30 30),(R Z6382 u111 111)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R (R Z7844 u52 52) u111 111) u116 116) u119 119),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u27 Z1566 27),Z3472,(R Z6827 u119 119)⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z2281 37),Z3830,(R (R Z7059 u71 71) u99 99)⟩,⟨Z932,(R Z2776 u38 38),(R Z5294 u112 112),(R (R Z7279 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7655 u99 99) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 (R u91 Z1293 91) 121),Z3271,(R (R Z6584 u99 99) u111 111)⟩,⟨(R u1 Z424 1),(R u37 (R u1 Z1666 1) 37),Z3577,(R (R (R Z6879 u52 52) u116 116) u119 119)⟩,⟨(R u94 Z705 94),Z2386,(R Z4395 u112 112),(R Z7136 u71 71)⟩,⟨Z1021,(R Z2830 u39 39),(R Z5736 u112 112),Z7314⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7738 u99 99),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1384 91),Z3352,(R Z6729 u119 119)⟩,⟨Z510,(R u37 Z1882 37),Z3661,(R (R Z6955 u52 52) u116 116)⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R u121 Z2516 121),(R (R Z4884 u8 8) u112 112),Z7174⟩,⟨Z1107,(R u121 Z2936 121),(R (R Z6088 u52 52) u116 116),Z7359⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7785 u99 99) u119 119),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u94 (R u85 Z1481 85) 94),Z3412,Z6769⟩,⟨(R Z589 u44 44),(R u108 Z2154 108),Z3774,(R (R Z7029 u111 111) u119 119)⟩,⟨(R u1 Z840 1),(R Z2590 u116 116),Z5082,Z7228⟩,⟨(R u94 Z1135 94),(R u57 (R u27 Z3012 27) 57),Z6196,(R Z7397 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7561 u52 52) u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1224 u8 8),Z3198,Z6472⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R Z7849 u52 52) u116 116) u119 119),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u91 Z1585 91),Z3508,(R Z6846 u119 119)⟩,⟨(R u16 Z673 16),(R u37 Z2290 37),Z3854,(R Z7067 u71 71)⟩,⟨(R u27 Z941 27),Z2797,(R Z5366 u112 112),(R (R (R Z7283 u52 52) u111 111) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7673 u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1329 u30 30),Z3279,(R (R (R Z6676 u52 52) u111 111) u116 116)⟩,⟨Z455,(R Z1734 u38 38),Z3620,(R Z6895 u71 71)⟩,⟨Z715,Z2394,(R Z4745 u8 8),(R (R Z7142 u71 71) u99 99)⟩,⟨Z1032,Z2863,(R (R Z5770 u100 100) u112 112),(R Z7318 u119 119)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7756,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1390 91),Z3373,Z6748⟩,⟨(R u27 Z522 27),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),Z3708,Z6976⟩,⟨(R u16 Z783 16),Z2558,(R Z4914 u112 112),(R Z7183 u111 111)⟩,⟨(R u85 Z1122 85),(R u121 Z2943 121),(R (R Z6133 u71 71) u99 99),(R (R (R Z7366 u52 52) u99 99) u116 116)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R Z7791 u52 52) u99 99) u116 116),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u94 Z1529 94),Z3420,(R (R Z6775 u52 52) u116 116)⟩,⟨(R u108 Z606 108),(R u108 Z2158 108),Z3789,(R Z7037 u71 71)⟩,⟨Z883,Z2613,(R Z5201 u112 112),(R (R Z7234 u52 52) u116 116)⟩,⟨(R u94 Z1139 94),(R u121 (R u91 Z3038 91) 121),(R (R Z6218 u52 52) u116 116),(R Z7507 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7566 u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1236,(R u94 Z3203 94),(R Z6533 u99 99)⟩,⟨Z391,(R u91 Z1592 91),Z3546,(R (R (R Z6852 u52 52) u99 99) u116 116)⟩,⟨Z680,(R Z2353 u38 38),Z3873,(R (R (R Z7091 u52 52) u71 71) u116 116)⟩,⟨(R u91 Z973 91),(R (R Z2804 u102 102) u117 117),(R Z5490 u112 112),(R (R (R Z7288 u52 52) u116 116) u119 119)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z7678 u52 52) u111 111) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1351 94),Z3301,(R (R Z6692 u52 52) u116 116)⟩,⟨Z480,(R (R (R Z1760 u97 97) u100 100) u102 102),Z3637,(R (R Z6913 u52 52) u116 116)⟩,⟨(R u16 Z726 16),(R Z2406 u39 39),(R Z4788 u8 8),(R (R Z7161 u71 71) u119 119)⟩,⟨(R Z1041 u116 116),(R u104 Z2901 104),(R Z5848 u112 112),Z7337⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7763 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1400 27),Z3380,Z6758⟩,⟨(R u91 Z550 91),(R u121 Z2106 121),Z3745,(R Z6992 u99 99)⟩,⟨(R u16 Z790 16),Z2573,Z4936,Z7187⟩,⟨(R u94 (R u85 Z1126 85) 94),(R u57 Z2953 57),(R (R (R Z6156 u52 52) u71 71) u116 116),Z7385⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7796 u99 99) u119 119),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u94 Z1534 94),Z3441,(R Z6797 u99 99)⟩,⟨Z630,(R Z2194 u44 44),Z3814,(R (R Z7048 u71 71) u111 111)⟩,⟨Z898,(R (R Z2642 u116 116) u119 119),Z5218,Z7251⟩,⟨Z1157,(R Z3100 u116 116),Z6224,(R (R Z7527 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7648 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1267 27) 57),(R Z3260 u111 111),(R (R Z6554 u52 52) u116 116)⟩,⟨(R (R Z400 u71 71) u80 80),(R u16 Z1614 16),Z3568,(R (R Z6870 u52 52) u116 116)⟩,⟨Z689,(R (R (R Z2379 u102 102) u109 109) u112 112),Z3890,(R (R Z7128 u71 71) u99 99)⟩,⟨Z992,Z2821,(R Z5535 u112 112),(R Z7292 u119 119)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7684 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1379 91),Z3321,Z6715⟩,⟨Z506,(R Z1788 u39 39),Z3644,(R Z6927 u111 111)⟩,⟨Z739,(R u16 Z2445 16),(R (R (R Z4861 u8 8) u100 100) u112 112),(R (R (R Z7167 u52 52) u71 71) u116 116)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R u121 Z2931 121),(R Z5995 u99 99),(R Z7353 u99 99)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7768 u119 119),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1447,Z3386,(R Z6762 u119 119)⟩,⟨(R u91 Z558 91),Z2137,Z3752,(R Z7008 u99 99)⟩,⟨(R u16 (R Z802 u8 8) 16),Z2585,Z5062,(R (R Z7211 u52 52) u116 116)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R u121 Z2976 121),Z6179,(R (R Z7390 u111 111) u119 119)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z7838 u52 52) u116 116) u119 119),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u94 Z1543 94),Z3447,(R Z6820 u99 99)⟩,⟨Z643,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3820,(R Z7052 u71 71)⟩,⟨Z908,Z2753,(R Z5273 u100 100),(R (R (R Z7261 u52 52) u99 99) u116 116)⟩,⟨(R u85 Z1176 85),(R u121 Z3132 121),Z6271,(R (R Z7534 u99 99) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14703 ok14703)
