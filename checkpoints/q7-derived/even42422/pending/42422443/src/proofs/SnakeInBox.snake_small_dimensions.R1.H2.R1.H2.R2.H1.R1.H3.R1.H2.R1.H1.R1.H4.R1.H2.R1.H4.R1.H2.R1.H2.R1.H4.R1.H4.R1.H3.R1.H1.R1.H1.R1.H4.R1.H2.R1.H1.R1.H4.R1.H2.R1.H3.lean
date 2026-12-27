import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s34130 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 401449) (lf 9298023790048298139676) (lf 401449) (lf 401449)) (node (lf 5436416071) (lf 8781641049076476379150) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 1062970465587003472) (lf 15906726115) (lf 15906726115))) (node (node (lf 927837191354310790) (lf 3375481) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719405) (lf 7084387492795500675124) (lf 3288719405) (lf 3288719405)) (node (lf 7852433477) (lf 8781713113267584204826) (lf 7852433477) (lf 7852433477)) (lf 8657707057)) (node (node (lf 6241361947) (lf 1135014321366990912) (lf 6241361947) (lf 6241361947)) (node (lf 12416524441) (lf 882803944261713956) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 846766895268331556) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 106113677910173) (lf 1008922874427998292) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 6493947546356924235790) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 8781713125362212110384) (lf 15101321377) (lf 15101321377)) (lf 141304358969569))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 6641602578033813061672) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794253) (lf 9445453626350655242266) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 9445795937305731367006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5704491033) (lf 105562780491840) (lf 5704491033) (lf 5704491033)) (node (lf 864788446912512144) (lf 8265042170506912530496) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134471) (lf 8191147090228696973344) (lf 14430134471) (lf 14430134471)) (lf 1859763)) (node (node (lf 14832607389) (lf 1144037459110920203) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026797) (lf 990890336124108848) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 8707755005684329529380) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719037)) (node (node (lf 8265006124671624741008) (lf 7379454317788934766616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288241696) (lf 9445453619753585475598) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1062952873400860732) (lf 7315693637) (lf 7315693637)) (lf 3326211))) (node (node (node (lf 891803995751956615) (lf 3342673) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 103915728511141) (lf 7822320299542938452008) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 8781442897289941483546) (lf 5436465223) (lf 5436465223)) (lf 7449927727)) (node (node (lf 10671546503) (lf 878300893853155356) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 98415820800014) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950549) (lf 8781532972581023940640) (lf 16711950549) (lf 16711950549)) (lf 16443547861)) (node (node (lf 105014166282395) (lf 711654512695427100) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 1062952878165819452) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862875) (lf 7305757426680649449520) (lf 140202833862875) (lf 140202833862875)) (lf 141304358985967)) (node (node (lf 55528894341157) (lf 8412426952121298173980) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602263833815416992) (lf 8191147080333092323342) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003074083391570215076) (lf 8707755023276515573828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195157))) (node (node (node (lf 112161730035844) (lf 3375457) (lf 112161730035844) (lf 112161730035844)) (node (lf 11879702671) (lf 6862999537914772619308) (lf 11879702671) (lf 11879702671)) (node (lf 1071978770998018190) (lf 9445615755937240875034) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7449976881)) (node (node (lf 85232590957989897410068490) (lf 900827139401121836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 1062947928685772826) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 9445723845626832846880) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 8191210140627843104910) (lf 864785696119324716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 120958292295760) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 8191246178216592326704) (lf 70925010329693) (lf 70925010329693)) (lf 8658083961)) (node (node (lf 8412526040113556504708) (lf 7822194192156302082076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8707745986390446866446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991335) (lf 9445804930211334963268) (lf 991335) (lf 991335)) (lf 3211553)))) (node (node (node (node (lf 548883) (lf 3195197) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 9298113862040845713436) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436416069) (lf 9445732842930482954254) (lf 5436416069) (lf 5436416069)) (node (lf 16846282987) (lf 1071978764487606352) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 4362477609) (lf 8265006135112823734324) (lf 4362477609) (lf 4362477609)) (node (lf 121510330785989) (lf 7231862355198526914592) (lf 121510330785989) (lf 121510330785989)) (lf 2056437)) (node (node (lf 51131384602653) (lf 1026930679290298440) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 1062947929356861476) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8781496945983028166692) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658419804)) (node (node (lf 88521223381137) (lf 5829873772398985314328) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325179) (lf 8117261024846317568014) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 8117450201319434911804) (lf 141302345474209) (lf 141302345474209)) (lf 141304224555201))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 8412490009113151242280) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925327) (lf 738675006653104154) (lf 1925327) (lf 1925327)) (lf 139104127590605)) (node (node (lf 1243039678521868306) (lf 136352529252472) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 417811) (lf 9371954901322555981888) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 7305757417884556427296) (lf 122609976533143) (lf 122609976533143)) (lf 8121131093)) (node (node (lf 52229017165851) (lf 1135032463510175844) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504349) (lf 1062947930162167856) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 999889283538616356) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104664527069)) (node (node (lf 11208532131) (lf 7084324427007554584600) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 7305649321597894688782) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162274341) (lf 8707854098070271393852) (lf 59930162274341) (lf 59930162274341)) (lf 3211529))) (node (node (node (lf 1188989886728962054) (lf 3490135) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 130304812916909) (lf 9150485872852442087464) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 846761397710192666) (lf 6375989319) (lf 6375989319)) (lf 140203773485231)) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1112518859862933518) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 8191246169420499304480) (lf 16711852185) (lf 16711852185)) (lf 1040503)) (node (node (lf 105014166282383) (lf 900805697045331996) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187741) (lf 1153057306910392380) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612375) (lf 8707709976285125509168) (lf 140202699612375) (lf 140202699612375)) (lf 141304358756543)) (node (node (lf 10773348927599370608674) (lf 6641584557038233780252) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 7231970431693979353102) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 999906875724660804) (lf 7449927751) (lf 7449927751)) (lf 3326229))) (node (node (node (lf 9961593105863866925062) (lf 3539297) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458762415) (lf 9297969755648862617644) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 8781541976481743814682) (lf 14430150867) (lf 14430150867)) (lf 8657952849)) (node (node (lf 120409073885339) (lf 900827139937992756) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639541) (lf 806241101060374560) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 8781713116566119088160) (lf 6376087579) (lf 6376087579)) (lf 8255266875)) (node (node (lf 35736342749213) (lf 954862086713409588) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 129754385449040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 990888681219424304) (lf 70925010329633) (lf 70925010329633)) (lf 8658083905)) (node (node (lf 6912532515) (lf 7084360458003596869660) (lf 6912532515) (lf 6912532515)) (node (lf 98530627489893313900199942) (lf 8117459183229922230286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827465) (lf 1071965570347958342) (lf 827465) (lf 827465)) (lf 3457315)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 101166882300068) (lf 6346436652957855711262) (lf 101166882300068) (lf 101166882300068)) (node (lf 13490503876) (lf 6051252716781923729434) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 1153052355081388112) (lf 1941613) (lf 1941613))) (node (node (lf 679955) (lf 3441021) (lf 679955) (lf 679955)) (node (lf 106114751783057) (lf 9298059832039456702516) (lf 106114751783057) (lf 106114751783057)) (node (lf 134705007206597) (lf 8191093047033168429088) (lf 134705007206597) (lf 134705007206597)) (lf 2056439)) (node (node (lf 103914654638235) (lf 1144024269602144328) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 1112492473865175088) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 8117450188125295378468) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224768237)) (node (node (lf 123708011454621) (lf 7822122132363240767512) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 6493974567954688507918) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 891816085681651772) (lf 15504023779) (lf 15504023779)) (lf 1157564759124213952))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (node (lf 1450157) (lf 7822230227550390878248) (lf 1450157) (lf 1450157)) (node (lf 1053962173398220994) (lf 8781388854094412939290) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1067481769849749676)) (node (node (lf 5838675991) (lf 878307490654584856) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 9150611991234194735176) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 8707709967489032486944) (lf 16711868629) (lf 16711868629)) (lf 7852433461)) (node (node (lf 17044242358287) (lf 1144040762276560998) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 1153018270220443696) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034719) (lf 8191345250811324891172) (lf 53332690034719) (lf 53332690034719)) (lf 9445872513900345131196)) (node (node (lf 1859747) (lf 9297996766251510611992) (lf 1859747) (lf 1859747)) (node (lf 106115288670369) (lf 8707601871202370748430) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079493) (lf 8781650081564498575420) (lf 134706081079493) (lf 134706081079493)) (lf 3326217))) (node (node (node (lf 10537279621) (lf 3277149) (lf 10537279621) (lf 10537279621)) (node (lf 15906218149) (lf 8412679160297501147176) (lf 15906218149) (lf 15906218149)) (node (lf 6375989263) (lf 8781496940485470027802) (lf 6375989263) (lf 6375989263)) (lf 1144045712696983726)) (node (node (lf 10805780631) (lf 774711499381112872) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 846775146571595802) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 990879885126402080) (lf 16711753881) (lf 16711753881)) (lf 2089207)) (node (node (lf 122606218076311) (lf 810734804009386014) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399599773) (lf 135802840023108) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194702) (lf 882802289357127728) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302)) (node (node (lf 99517413531813) (lf 8264898035527627112476) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 8191201123528620867598) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 8191345268403510935620) (lf 131407143297191) (lf 131407143297191)) (lf 3277083))) (node (node (node (lf 96216999387271) (lf 3309933) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819226767) (lf 9297996777246626889772) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 1071941381092147226) (lf 14430134419) (lf 14430134419)) (lf 893009)) (node (node (lf 981886983952629915) (lf 1144021519816441908) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 98417028759584) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 7231916400593078714404) (lf 16846135515) (lf 16846135515)) (lf 16980598971)) (node (node (lf 35736342732825) (lf 1135006071808557108) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 140749501890640) (lf 4362592287) (lf 4362592287)) (node (lf 70925010214945) (lf 1153018270220681264) (lf 70925010214945) (lf 70925010214945)) (lf 8658067521)) (node (node (lf 15503515811) (lf 9297969746852769595420) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9445624756539425865742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 991273) (lf 8781641079862801956934) (lf 991273) (lf 991273)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 7084324430306089467934) (lf 102266259734690) (lf 102266259734690)) (node (lf 876635) (lf 8117288053041151606810) (lf 876635) (lf 876635)) (node (lf 59930565189677) (lf 8781713149551467921500) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 945853788618670227) (lf 3539327) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7084346957107568115856) (lf 9150620987438333214772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232641372183) (lf 7231916398394055458848) (lf 52232641372183) (lf 52232641372183)) (lf 2056419)) (node (node (lf 121508719730843) (lf 1144031966183538774) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 96762392371248) (lf 16845856923) (lf 16845856923)) (node (lf 121510733455517) (lf 9445615761434799013924) (lf 121510733455517) (lf 121510733455517)) (lf 139105067180221)) (node (node (lf 123708011454609) (lf 6346391613663047041048) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567457) (lf 8117288046444081840142) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 8781541995173441486908) (lf 15504007331) (lf 15504007331)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 7379562412976084877352) (lf 15906218149) (lf 15906218149)) (node (lf 15906611405) (lf 792718202181648410) (lf 15906611405) (lf 15906611405)) (lf 1957999)) (node (node (lf 10268893319) (lf 1008889885857701912) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 806232303759261710) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868617) (lf 882793493264105504) (lf 16711868617) (lf 16711868617)) (lf 16712114357)) (node (node (lf 52228882882575) (lf 711652313672171544) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221912093) (lf 103359462211635) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 8781713118765142343716) (lf 69825364418591) (lf 69825364418591)) (lf 9445872510601273245884)) (node (node (lf 29140078338083) (lf 6641539521041959993372) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595545776) (lf 7231916388498450808846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 9445804925813288452156) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260687))) (node (node (node (lf 94568470151300) (lf 3211615) (lf 94568470151300) (lf 94568470151300)) (node (lf 34637904994319) (lf 9150620980841263448104) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 8117450182627737239578) (lf 13893165199) (lf 13893165199)) (lf 9372022478413690945710)) (node (node (lf 32437673631771) (lf 1035935127954047016) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 135800021450778) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 1153009474127659040) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17249018101)) (node (node (lf 122608365592719) (lf 900812294115098664) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 1062957276212330564) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918370892693662) (lf 8781532981377116962864) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473)) (node (node (lf 6641602578041397330052) (lf 6641602571436743295004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459221260487139394) (lf 7305793436785970806798) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1108016365720617126) (lf 8707863109667572662340) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359007))) (node (node (node (lf 783713206245908614) (lf 3391859) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 9371810775139363586092) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820755) (lf 8781641055673546145818) (lf 6241820755) (lf 6241820755)) (lf 7315529777)) (node (node (lf 2214830107) (lf 954870336271843392) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 1062947929088426016) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 8191147092427720228900) (lf 14967070875) (lf 14967070875)) (lf 16846119099)) (node (node (lf 10625756950164884652056) (lf 954873081829687368) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 1071986465699643500) (lf 4228243487) (lf 4228243487)) (node (lf 15101321437) (lf 9445723854422925869104) (lf 15101321437) (lf 15101321437)) (lf 8657838145)) (node (node (lf 1384489) (lf 7379562406379015110684) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1071934784022380558) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 8781713137456840015942) (lf 7449976939) (lf 7449976939)) (lf 3408183))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 9371810766343270563868) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 9445723835731228196878) (lf 5436416071) (lf 5436416071)) (node (lf 16846266603) (lf 1071977664975962192) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805715087) (lf 3408249) (lf 10805715087) (lf 10805715087)) (node (lf 3288719401) (lf 8264979113515059462196) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879364) (lf 9445795899922336022554) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007733)) (node (node (lf 51131384569883) (lf 954873085252239432) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 98417297195044) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 8117414159328276348964) (lf 68725987057749) (lf 68725987057749)) (lf 70926889492541)) (node (node (lf 123705863954585) (lf 1026943870007279712) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 7231817309306648477710) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490593) (lf 9445795912016963928112) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969537))) (node (node (node (lf 873787397950718084) (lf 3342661) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 7379472340983537303592) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 6493992588950267789338) (lf 1925325) (lf 1925325)) (lf 13429788191944845590572)) (node (node (lf 5704687641) (lf 107215269789760) (lf 5704687641) (lf 5704687641)) (node (lf 864788446778294416) (lf 9298113881832055013440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14967038151) (lf 8707655924293503942688) (lf 14967038151) (lf 14967038151)) (lf 1728691)) (node (node (lf 990895282853224602) (lf 1144037463741677664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026781) (lf 1112510066051481648) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 8781541981979301953572) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224653533)) (node (node (lf 8265006124671490523280) (lf 8486258962213521129496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288176160) (lf 6493992582353198022670) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 1071960072789819452) (lf 7315693605) (lf 7315693605)) (lf 3416479))) (node (node (node (lf 145138219417606) (lf 3342675) (lf 145138219417606) (lf 145138219417606)) (node (lf 11879686309) (lf 8265042157312772997160) (lf 11879686309) (lf 11879686309)) (node (lf 6376005711) (lf 9445525683944693301274) (lf 6376005711) (lf 6376005711)) (lf 8523735087)) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675319574692) (lf 135799216144398) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101239449) (lf 9445615759235775758368) (lf 15101239449) (lf 15101239449)) (lf 16443547829)) (node (node (lf 122606352326811) (lf 756690508969213980) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 1112518862949941308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025195679) (lf 846773492338098224) (lf 123710025195679) (lf 123710025195679)) (lf 141304358985951)) (node (node (lf 10773132750418941878306) (lf 9297870667660967264284) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 565315) (lf 8707655914397899292686) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 8781541999571487998020) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227925))) (node (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 16040468655) (lf 7084360466799689891884) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076936) (lf 891797393983979546) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1056879)) (node (node (lf 87421711769747) (lf 1026927928967725100) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023575) (lf 1112518860668239898) (lf 2023575) (lf 2023575)) (node (lf 6241869907) (lf 8707863089876363362336) (lf 6241869907) (lf 6241869907)) (lf 8389615723)) (node (node (lf 8191210140627843072142) (lf 900814493138354220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 135804450734160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051105) (lf 8707755012281399296048) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808609)) (node (node (lf 8412526040113757855876) (lf 8412490002516081475612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 8781532962685419290638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843849) (lf 990900775847329862) (lf 843849) (lf 843849)) (lf 3244321)))) (node (node (node (node (lf 548899) (lf 3309885) (lf 548899) (lf 548899)) (node (lf 96768366002340) (lf 8412724189696705167388) (lf 96768366002340) (lf 96768366002340)) (node (lf 598085) (lf 8781713106670514438158) (lf 598085) (lf 598085)) (node (lf 1958123) (lf 1153043558988234832) (lf 1958123) (lf 1958123))) (node (node (lf 96767761850510) (lf 3219847) (lf 96767761850510) (lf 96767761850510)) (node (lf 11215908654132681343016) (lf 9150449850652492824628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804037) (lf 7305649331493499338784) (lf 14832804037) (lf 14832804037)) (lf 2007267)) (node (node (lf 6241624093) (lf 1035937878545055816) (lf 6241624093) (lf 6241624093)) (node (lf 11585104751533025091634) (lf 846773490995847216) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861204) (lf 9445579732637779984420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658288700)) (node (node (lf 106113677893785) (lf 6198808653873847435288) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 8707556835206096961550) (lf 12819226783) (lf 12819226783)) (node (lf 17248821409) (lf 8707746011679214305340) (lf 17248821409) (lf 17248821409)) (lf 1157564759124410592))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 9297933724652820332584) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794243) (lf 8117306067439661121562) (lf 1794243) (lf 1794243)) (lf 139104127590573)) (node (node (lf 1243039680132513810) (lf 138551552508028) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1482931) (lf 9372062987713613070400) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 846764696245076000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061)) (node (node (lf 18144022421519) (lf 1144039662764933220) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 1112518862144634928) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 1062939679261327396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527037)) (node (node (lf 1351843) (lf 6862999526919656341528) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 738668409583337486) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681093) (lf 8781641074365243818044) (lf 130307497681093) (lf 130307497681093)) (lf 3227913))) (node (node (node (lf 145140367032344) (lf 3178845) (lf 145140367032344) (lf 145140367032344)) (node (lf 15906250925) (lf 9298059825442386935848) (lf 15906250925) (lf 15906250925)) (node (lf 7449731143) (lf 8117414153830718210074) (lf 7449731143) (lf 7449731143)) (lf 140203773452463)) (node (node (lf 204823) (lf 1134992876326379548) (lf 204823) (lf 204823)) (node (lf 1515699) (lf 1112519959374577678) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 8707755003485306273824) (lf 16711950537) (lf 16711950537)) (lf 974951)) (node (node (lf 122606352326799) (lf 954848892573876252) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472891) (lf 891820490371940420) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610245099679) (lf 8781496952580097933360) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824415)) (node (node (lf 10773348927599370633253) (lf 7084306414808068325404) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1728707) (lf 7305757407988951777294) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1062957271447371844) (lf 6912794663) (lf 6912794663)) (lf 3162395))) (node (node (node (lf 9961593105864873598986) (lf 3309929) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403519221903) (lf 9371756731943835041836) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 990876586591518746) (lf 14698586323) (lf 14698586323)) (lf 8657952817)) (node (node (lf 120409073901723) (lf 954870335466537012) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 1112485875721568288) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 9445795903220870905888) (lf 8255135771) (lf 8255135771)) (lf 17114833147)) (node (node (lf 35736342749209) (lf 1008905282241953844) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298010295745849426076) (lf 135805524607056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 999895880608383024) (lf 70925010313297) (lf 70925010313297)) (lf 8658067577)) (node (node (lf 11745435815) (lf 8264952078723155656732) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 8191246159524894654478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827433) (lf 1153030364848586822) (lf 827433) (lf 827433)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 12550791341) (lf 7379454321087469649950) (lf 12550791341) (lf 12550791341)) (node (lf 647235) (lf 6493974574551758274586) (lf 647235) (lf 647235)) (node (lf 7315742821) (lf 8707863122861712195676) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 97318390276241) (lf 8412670159695316156468) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098999269653364932) (lf 8707601881097975398432) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023651)) (node (node (lf 121506840682651) (lf 1008922877850550356) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845873339) (lf 882803945067020336) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 8191237164420267802660) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768221)) (node (node (lf 106113677861009) (lf 8264843990133075312664) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010401) (lf 7231844330904412749838) (lf 35738222010401) (lf 35738222010401)) (node (lf 15772459235) (lf 8117459208518689669180) (lf 15772459235) (lf 15772459235)) (lf 1157564758855778496))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (node (lf 15906250925) (lf 8412526037910170271784) (lf 15906250925) (lf 15906250925)) (node (lf 14832738501) (lf 6936768489915630878746) (lf 14832738501) (lf 14832738501)) (lf 1135037413930401964)) (node (node (lf 5838725143) (lf 900827138058944536) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 9150620998433449492552) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 8781496943784004911136) (lf 14430150809) (lf 14430150809)) (lf 16980582645)) (node (node (lf 52228882915351) (lf 1135043458626453624) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221977645) (lf 1153019922709741616) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 8707854084876131860516) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345000124)) (node (node (lf 1351717) (lf 7822284261949826400280) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 8781388847497343172622) (lf 141300197695649) (lf 141300197695649)) (node (lf 134706081079461) (lf 9445732868219250393148) (lf 134706081079461) (lf 134706081079461)) (lf 3162383))) (node (node (node (lf 11611021445) (lf 3293533) (lf 11611021445) (lf 11611021445)) (node (lf 15906349229) (lf 8412724196293774934056) (lf 15906349229) (lf 15906349229)) (node (lf 7449731087) (lf 9445579727140221845530) (lf 7449731087) (lf 7449731087)) (lf 1076488969238724782)) (node (node (lf 12416458905) (lf 864783491928686632) (lf 12416458905) (lf 12416458905)) (node (lf 2023609) (lf 882803943590625306) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 999887084515360800) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2023655)) (node (node (lf 105014032031887) (lf 864777999537930270) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 990899682174271556) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265145767599913156766) (lf 8117450194722365145136) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230)) (node (node (lf 125905692598437) (lf 8486258964412544385052) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910847266882) (lf 8707709957593427836942) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720846534) (lf 8707854102468317904964) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293467))) (node (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040583343) (lf 7379562415175108132908) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1153006175592775706) (lf 14698569875) (lf 14698569875)) (lf 892977)) (node (node (lf 981886983818403986) (lf 900827140340645946) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 87968916832288) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 7305703376888051138596) (lf 14832853147) (lf 14832853147)) (lf 17114816747)) (node (node (lf 53330676293661) (lf 864793392700719162) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523358271) (lf 140754065293392) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695248) (lf 8191345257408394657840) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70926889394241)) (node (node (lf 11745419399) (lf 7084387479601361141788) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 990869989521752078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 598057) (lf 9445723866517553774662) (lf 598057) (lf 598057)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 128654538801314) (lf 8265006123018195828766) (lf 128654538801314) (lf 128654538801314)) (node (lf 12175328519692063621130) (lf 8191075029336124031002) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792478765) (lf 9445795936206219739228) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1946361875) (lf 92368640958504) (lf 1946361875) (lf 1946361875)) (node (lf 864788446912544936) (lf 9298194940028278063156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12618104422856248672278) (lf 7305703374689027883040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056403)) (node (node (lf 12684894365) (lf 1026943873429831776) (lf 12684894365) (lf 12684894365)) (node (lf 9224227824150620029082) (lf 98418102501424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 891802891542118436) (lf 139103053766813) (lf 139103053766813)) (lf 139105067049149)) (node (node (lf 8264866511433774596240) (lf 6641539518842936737816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35737953509409) (lf 8191075022739054264334) (lf 35737953509409) (lf 35737953509409)) (node (lf 8634112179769926238370) (lf 9445624781828193304636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 1548461) (lf 8265006128515753967656) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 8117360110635189665818) (lf 1810637) (lf 1810637)) (lf 8523735147)) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163571364) (lf 1112477078420455438) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430052505) (lf 8117450185926272122912) (lf 14430052505) (lf 14430052505)) (lf 16980549861)) (node (node (lf 86441664369572614550798358) (lf 810731505474502680) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 103366106153020) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 9445795905419894161444) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2089087)) (node (node (lf 55528894275619) (lf 6862900449926877265948) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595545760) (lf 7305703364793423233038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820260004) (lf 891820483728162884) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293455))) (node (node (node (lf 112160656195716) (lf 3277151) (lf 112160656195716) (lf 112160656195716)) (node (lf 61026184060943) (lf 9298275998224501112872) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 8191237158922709663770) (lf 16040845519) (lf 16040845519)) (lf 909421)) (node (node (lf 85232590831888008332066826) (lf 1116999921246863400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 990890334647713818) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 8191345248612301635616) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16712114361)) (node (node (lf 7010483411371519295630) (lf 1026913083681701928) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 1112519962998456388) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 9445615768031868780592) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401)) (node (node (lf 8412526040113757855906) (lf 6862963500321660567580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 882783597659455502) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 8781650085962545086532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440927))) (node (node (node (lf 927828394321764486) (lf 3506547) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8781505959783715618958) (lf 9298167914032467279916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933445) (lf 9445723842328297963546) (lf 5704933445) (lf 5704933445)) (lf 1056849)) (node (node (lf 33537319477275) (lf 1008913531800387648) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 1112518861070893088) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 8707655926492527198244) (lf 14698569883) (lf 14698569883)) (lf 9372081034554964132026)) (node (node (lf 10625756967207516225564) (lf 1008916277358231624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 1153051258992459884) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 8707863098672456384560) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002361)) (node (node (lf 3288670245) (lf 8265006121918684200988) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453701) (lf 1152999578523009038) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742819) (lf 9445795924111591833670) (lf 7315742819) (lf 7315742819)) (lf 3424567))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 8265042150715703230492) (lf 101716705222821) (lf 101716705222821)) (node (lf 598087) (lf 8707863079980758712334) (lf 598087) (lf 598087)) (node (lf 1941739) (lf 1153042459476590672) (lf 1941739) (lf 1941739))) (node (node (lf 11879456911) (lf 3424633) (lf 11879456911) (lf 11879456911)) (node (lf 4362477615) (lf 9297996781644673400884) (lf 4362477615) (lf 4362477615)) (node (lf 14832804051) (lf 6493992592248802672672) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586)) (node (node (lf 4093911069) (lf 963880284506996808) (lf 4093911069) (lf 4093911069)) (node (lf 16711622809) (lf 135800692539428) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 8191201135623248773156) (lf 53332555767837) (lf 53332555767837)) (lf 70926889361469)) (node (node (lf 106113677910161) (lf 1144037460319125600) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325103) (lf 7305604285601620901902) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 9445804919216218685488) (lf 17248821469) (lf 17248821469)) (lf 141304224751841))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 7822194198753371848744) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695939) (lf 7231862351899992031258) (lf 1695939) (lf 1695939)) (lf 139104127639781)) (node (node (lf 5704687645) (lf 109964250185800) (lf 5704687645) (lf 5704687645)) (node (lf 483379) (lf 9150593972437638709312) (lf 483379) (lf 483379)) (node (lf 14967038103) (lf 8781442900588476366880) (lf 14967038103) (lf 14967038103)) (lf 9224480056518695862450)) (node (node (lf 1302559) (lf 1035953271707844708) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 999897535378866224) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 9445624768634053771300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653501)) (node (node (lf 1335331) (lf 9150341748868272947224) (lf 1335331) (lf 1335331)) (node (lf 96718788228420168508112928) (lf 6936714440123032567822) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 6778560549) (lf 1153024867290447932) (lf 6778560549) (lf 6778560549)) (lf 3383707))) (node (node (node (lf 145140366901254) (lf 3375445) (lf 145140366901254) (lf 145140366901254)) (node (lf 130304007577765) (lf 8412616109902717845544) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 7231970438291049119770) (lf 7449747535) (lf 7449747535)) (lf 140203773485287)) (node (node (lf 14429642887) (lf 900827138327379996) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 1112510063769780238) (lf 516153) (lf 516153)) (node (lf 16711852233) (lf 891800692518862880) (lf 16711852233) (lf 16711852233)) (lf 16443416757)) (node (node (lf 88521357582479) (lf 774704907478728732) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 1071960077420576828) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862863) (lf 8117414165925346115632) (lf 140202833862863) (lf 140202833862863)) (lf 141304358887647)) (node (node (lf 10773348923201055662114) (lf 9371657643955939688476) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 581699) (lf 8781442890692871716878) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 9445624786226239815748) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 25840603750407) (lf 3490145) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524477583) (lf 7822230229749414133804) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 8117459189826991996954) (lf 5839167571) (lf 5839167571)) (lf 909393)) (node (node (lf 102815008792731) (lf 900827139535339566) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 1071955127940530202) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 8781650066171335786528) (lf 8255152219) (lf 8255152219)) (lf 8389615675)) (node (node (lf 8191210140077751713934) (lf 864790094165835828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 122057803939920) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 8781541988576371720240) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 3154452519) (lf 9297933718055750565916) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 9445615749340171108366) (lf 1630279) (lf 1630279)) (node (lf 843817) (lf 999907975236288582) (lf 843817) (lf 843817)) (lf 3277089)))) (node (node (node (node (lf 9518817198302440800262) (lf 3326269) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 101166412513444) (lf 9150620974244193681436) (lf 101166412513444) (lf 101166412513444)) (node (lf 663625) (lf 9445795893325266255886) (lf 663625) (lf 663625)) (node (lf 1925347) (lf 1071986461069115472) (lf 1925347) (lf 1925347))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 9298023803242437673012) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443482325) (lf 738678305187987488) (lf 16443482325) (lf 16443482325)) (lf 2007251)) (node (node (lf 10478164998020239958042) (lf 1117002671837872200) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 94905178124558541550665754) (lf 846775148047990832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 7305793448880598712356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672121417788)) (node (node (lf 106113677893777) (lf 6641530511643681980440) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 8781343811501069385742) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564941984) (lf 8781532987974186729532) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157564759124410560))) (node (node (node (lf 122887) (lf 3162443) (lf 122887) (lf 122887)) (node (lf 11879686309) (lf 7084360464600666636328) (lf 11879686309) (lf 11879686309)) (node (lf 1925315) (lf 8191093043734633545754) (lf 1925315) (lf 1925315)) (lf 1135037413930598604)) (node (node (lf 1243039680132513816) (lf 878287699444989976) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1532083) (lf 8486511190180933402696) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 8117414157129253093408) (lf 15101255893) (lf 15101255893)) (lf 8389566549)) (node (node (lf 52229017165839) (lf 1117019164512288870) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064438813) (lf 1071955129416925232) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976408625308) (lf 1071946878650286116) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664395965)) (node (node (lf 15235063971) (lf 7084360455804573614104) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 8117306060842591354894) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 9445723861019995635772) (lf 130307497681061) (lf 130307497681061)) (lf 3260681))) (node (node (node (lf 122891) (lf 3195229) (lf 122891) (lf 122891)) (node (lf 12684992677) (lf 8265096200508301541416) (lf 12684992677) (lf 12684992677)) (node (lf 5302181903) (lf 8191201130125690634266) (lf 5302181903) (lf 5302181903)) (lf 140203773255855)) (node (node (lf 270361) (lf 900827138461597726) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 806241100657721370) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 8781541979780278698016) (lf 15101141145) (lf 15101141145)) (lf 974935)) (node (node (lf 122608365609119) (lf 1026906486611935260) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665309) (lf 1112497972765573188) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612319) (lf 9445579739234849751088) (lf 140202699612319) (lf 140202699612319)) (lf 140203773386943)) (node (node (lf 125905424130211) (lf 7379454319987958022172) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 846754800640425998) (lf 1859779) (lf 1859779)) (node (lf 61029808365639) (lf 1071964470836330564) (lf 61029808365639) (lf 61029808365639)) (lf 3195163))) (node (node (node (lf 81605370723245044522893318) (lf 3195245) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419407) (lf 7084387488397454164012) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 999883785980477466) (lf 14295916691) (lf 14295916691)) (lf 7449747505)) (node (node (lf 837756402579759250) (lf 1008913530995081268) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 1112497970349654048) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 9445804910420125663264) (lf 14967087323) (lf 14967087323)) (lf 16980599019)) (node (node (lf 53328528793625) (lf 1026919680751468596) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 130853897093200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 1062946276331094064) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590849)) (node (node (lf 15503532199) (lf 8412526031313100505116) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 8707754993589701623822) (lf 127008023060679) (lf 127008023060679)) (node (lf 8120999977) (lf 8191345269503022563398) (lf 8120999977) (lf 8120999977)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 15772115117) (lf 8412471989217083588638) (lf 15772115117) (lf 15772115117)) (node (lf 745551) (lf 7231844337501482516506) (lf 745551) (lf 745551)) (node (lf 8389501035) (lf 8781650099156684619868) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8265105214304626065460) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8781388857392947822624) (lf 1761367) (lf 1761367)) (lf 2023635)) (node (node (lf 12684861595) (lf 1135023667417153620) (lf 12684861595) (lf 12684861595)) (node (lf 12819325083) (lf 891811144321777712) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441811996) (lf 8707745998485074772004) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224768189)) (node (node (lf 123705863905425) (lf 8412417942723020161048) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221944865) (lf 7305631307199385174030) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 8191246184813662093372) (lf 15369789603) (lf 15369789603)) (lf 1157563659344150720))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 12684992677) (lf 8486313014205142695976) (lf 12684992677) (lf 12684992677)) (node (lf 15906480325) (lf 7231916395095520575514) (lf 15906480325) (lf 15906480325)) (lf 9298226494919463764140)) (node (node (lf 10268893331) (lf 954870333587488792) (lf 10268893331) (lf 10268893331)) (node (lf 3825639461) (lf 9372063005305799114848) (lf 3825639461) (lf 3825639461)) (node (lf 15101255881) (lf 9445579730438756728864) (lf 15101255881) (lf 15101255881)) (lf 16712114405)) (node (node (lf 34636696870927) (lf 1144050657881211000) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977629) (lf 1153018270221000752) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 8781641061171104284708) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513899808129212)) (node (node (lf 29139809902627) (lf 9150620972045170425880) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197630113) (lf 9445471634152094990350) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497435301) (lf 8781713131959281877052) (lf 130307497435301) (lf 130307497435301)) (lf 3211535))) (node (node (node (lf 11611119761) (lf 3342685) (lf 11611119761) (lf 11611119761)) (node (lf 1433647) (lf 9298167911833444024360) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 7305793443383040573466) (lf 14966972615) (lf 14966972615)) (lf 1144045712696787118)) (node (node (lf 101165808427158) (lf 900827139132686376) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564851) (lf 891811142845382682) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 1062937480238071840) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2023639)) (node (node (lf 122606218076303) (lf 774711504548495400) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 1112510067393658948) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194654) (lf 8191237171017337569328) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766)) (node (node (lf 125905424130181) (lf 9150341751067296202780) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459212463588810818) (lf 8781496933888400261134) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1108016365720846502) (lf 8781641078763290329156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326235))) (node (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040452239) (lf 8265006130714777223212) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 8191345245313766752282) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8657936465)) (node (node (lf 981886983952621714) (lf 1144021520219095098) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 135800424103968) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 792723699739787300) (lf 14967070931) (lf 14967070931)) (lf 17114816731)) (node (node (lf 53330676293657) (lf 1008908580776837178) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1062970470351863900) (lf 4228341791) (lf 4228341791)) (node (lf 12987084341976450695200) (lf 8707854091473201627184) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034785)) (node (node (lf 15503581351) (lf 8264979100320919928860) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 999877188910710798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196221107966115880) (lf 8707863110767084290118) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 128655344124076) (lf 9298113863140357341214) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695949) (lf 8707583863400931000346) (lf 1695949) (lf 1695949)) (node (lf 8389501029) (lf 9445804943405474496604) (lf 8389501029) (lf 8389501029))) (node (node (lf 5704458259) (lf 107214464483380) (lf 5704458259) (lf 5704458259)) (node (lf 797232803100295312) (lf 8265006138411358617658) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104422856248573974) (lf 792721500716531744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056371)) (node (node (lf 14832378013) (lf 1117015865977405536) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 96765009854512) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 8117459195324550135844) (lf 139103322218701) (lf 139103322218701)) (lf 141304224719085)) (node (node (lf 8265006124671624773784) (lf 6862900447727854010392) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862469153) (lf 8707583856803861233678) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876069) (lf 990895278289190972) (lf 1876069) (lf 1876069)) (lf 3260675))) (node (node (node (lf 13355901063) (lf 3260753) (lf 13355901063) (lf 13355901063)) (node (lf 15906349229) (lf 9150449844055423057960) (lf 15906349229) (lf 15906349229)) (node (lf 1941709) (lf 8191147086930162090010) (lf 1941709) (lf 1941709)) (lf 7449960495)) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 806241099852414990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868569) (lf 8191237162221244547104) (lf 16711868569) (lf 16711868569)) (lf 16980549845)) (node (node (lf 86441664369572614550765582) (lf 837753103238774808) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33538661785629) (lf 103362079621180) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 9445804912619148918820) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023726687)) (node (node (lf 55528357437477) (lf 7084261378811794538524) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595480224) (lf 792711605111881742) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1062975421309026468) (lf 8117459212916736180292) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326223))) (node (node (node (lf 112161729937540) (lf 3318163) (lf 112161729937540) (lf 112161729937540)) (node (lf 11879702695) (lf 9372080988917983051816) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 8707745992987516633114) (lf 14966972559) (lf 14966972559)) (lf 8657952877)) (node (node (lf 85232590957989897477251082) (lf 1135014319756378152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 1112510064575086618) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 8707854082677108604960) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17249018041)) (node (node (lf 8191075032088930599054) (lf 1134999474738790440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 108863664291910) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 891809488611885104) (lf 1843297) (lf 1843297)) (lf 8658083965)) (node (node (lf 8412490009117514285188) (lf 7084324429206577840156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 8117450176030667472910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 8781713136357328388164) (lf 843877) (lf 843877)) (lf 3522847))) (node (node (node (lf 927837190414786694) (lf 3539315) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 6241820741) (lf 8707863086577828479002) (lf 6241820741) (lf 6241820741)) (lf 1056817)) (node (node (lf 51129505521691) (lf 1035935129564659776) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 1112519960582537248) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 8781442902787499622436) (lf 16846119067) (lf 16846119067)) (lf 2072701)) (node (node (lf 10625756967207516209176) (lf 1026930675867746376) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 5903651735997144842254) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 8781650074967428808752) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002337)) (node (node (lf 3288670245) (lf 8412580074508629049372) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 8191345238716696985614) (lf 4899528773) (lf 4899528773)) (node (lf 8255283307) (lf 9445804931310846591046) (lf 8255283307) (lf 8255283307)) (lf 3473719))))) (node (node (node (node (node (lf 286739) (lf 3178813) (lf 286739) (lf 286739)) (node (lf 828759099802173604) (lf 8486403079600620503068) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436416069) (lf 8781650056275731136526) (lf 5436416069) (lf 5436416069)) (node (lf 16040943843) (lf 1062971565098647632) (lf 16040943843) (lf 16040943843))) (node (node (lf 97317584773263) (lf 3449251) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362477613) (lf 7822284277342989189172) (lf 4362477613) (lf 4362477613)) (node (lf 14295916741) (lf 6936714450018637217824) (lf 14295916741) (lf 14295916741)) (lf 2023669)) (node (node (lf 6241394717) (lf 1008916280780783688) (lf 6241394717) (lf 6241394717)) (node (lf 9150449853405299277976) (lf 1112510065246175268) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 8707709969688055742500) (lf 68725987057693) (lf 68725987057693)) (lf 68726792364093)) (node (node (lf 123705863954577) (lf 1117018061578109028) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325087) (lf 693632413309550606) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 882808886426894396) (lf 15101304993) (lf 15101304993)) (lf 141304224751809))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 59926672416805) (lf 8264916056523206393896) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 7305649328194964455450) (lf 1794255) (lf 1794255)) (lf 130307900350637)) (node (node (lf 1243022086335823890) (lf 125353990062147) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 417827) (lf 9298167925027583557696) (lf 417827) (lf 417827)) (node (lf 14430036119) (lf 9445525687243228184608) (lf 14430036119) (lf 14430036119)) (lf 8389599349)) (node (node (lf 18144022454287) (lf 1117018065000661092) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 999895882286219312) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 990882084149657636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224522429)) (node (node (lf 10699552943005363372067) (lf 6641602569237720039448) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115691421857) (lf 7231862345302922264590) (lf 106115691421857) (lf 106115691421857)) (node (lf 64328745918533) (lf 8191345264005464424508) (lf 64328745918533) (lf 64328745918533)) (lf 3178761))) (node (node (node (lf 145140367032326) (lf 3359063) (lf 145140367032326) (lf 145140367032326)) (node (lf 12685025453) (lf 8486403086197690269736) (lf 12685025453) (lf 12685025453)) (node (lf 5436465167) (lf 7305757414586021543962) (lf 5436465167) (lf 5436465167)) (lf 131407411994799)) (node (node (lf 7895918115861830975622) (lf 954870333855924252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466967) (lf 1062947927880466446) (lf 466967) (lf 466967)) (node (lf 14295834777) (lf 8117459193125526880288) (lf 14295834777) (lf 14295834777)) (lf 991351)) (node (node (lf 122606352326807) (lf 810733704497758236) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 1153024870713393212) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 8191201142220318539824) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887615)) (node (node (lf 10773348927599102173218) (lf 6346436651858344083484) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1614019) (lf 9445525677347623534606) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 990899676335702084) (lf 6913024071) (lf 6913024071)) (lf 3293461))) (node (node (node (lf 9961593097067773902854) (lf 3514795) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221927) (lf 8264952087519248678956) (lf 131403519221927) (lf 131403519221927)) (node (lf 102157552558725185994768402) (lf 8707755000186771390490) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 909361)) (node (node (lf 102814874558611) (lf 878307492533633076) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543157) (lf 1112479278651703328) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 9445732852826087604256) (lf 6241869851) (lf 6241869851)) (lf 8523833403)) (node (node (lf 1318945) (lf 900818891184865332) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 135804584968272) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 9445624775231123537968) (lf 53332689952801) (lf 53332689952801)) (lf 8658083937)) (node (node (lf 3154436131) (lf 6862999529118679597084) (lf 3154436131) (lf 3154436131)) (node (lf 98531217821735768226848834) (lf 891790796914212878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 991333) (lf 1062958370958999622) (lf 991333) (lf 991333)) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 101166882300070) (lf 9372080982320913285148) (lf 101166882300070) (lf 101166882300070)) (node (lf 13490512069) (lf 9445804900524521013262) (lf 13490512069) (lf 13490512069)) (node (lf 2056427) (lf 1153051255569743952) (lf 2056427) (lf 2056427))) (node (node (lf 221203) (lf 3416479) (lf 221203) (lf 221203)) (node (lf 97318524493969) (lf 9371810779537410097204) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443416773) (lf 8117306070738196004896) (lf 16443416773) (lf 16443416773)) (lf 2007219)) (node (node (lf 10805813403) (lf 1135017070347386952) (lf 10805813403) (lf 10805813403)) (node (lf 12819341499) (lf 846773494955343920) (lf 12819341499) (lf 12819341499)) (node (lf 105181121531399715726983196) (lf 882795692287361060) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 114852675792886373586534460)) (node (node (lf 123705863938193) (lf 7084252369413516525592) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 6051252710184853962766) (lf 17114325151) (lf 17114325151)) (node (lf 6913024035) (lf 9445615774628938547260) (lf 6913024035) (lf 6913024035)) (lf 9482770506747171569856))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (node (lf 12685025453) (lf 7379508369780556333096) (lf 12685025453) (lf 12685025453)) (node (lf 1925339) (lf 8707601877799440515098) (lf 1925339) (lf 1925339)) (lf 1135037413930598572)) (node (node (lf 2080579607) (lf 878300893584719896) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 8486529204579442917448) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 8191201133424225517600) (lf 14430150857) (lf 14430150857)) (lf 8389566517)) (node (node (lf 52231030448159) (lf 1135033563021803622) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860077) (lf 1112519961656279088) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 1153011673150914596) (lf 1826911) (lf 1826911)) (lf 139104127525053)) (node (node (lf 1368227) (lf 8412526029114077249560) (lf 1368227) (lf 1368227)) (node (lf 141300197728417) (lf 8191093037137563779086) (lf 141300197728417) (lf 141300197728417)) (node (lf 125909316706469) (lf 8707863105269526151228) (lf 125909316706469) (lf 125909316706469)) (lf 3293449))) (node (node (node (lf 221195) (lf 3244381) (lf 221195) (lf 221195)) (node (lf 130304812884133) (lf 9298113868637915480104) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 8707709964190497603610) (lf 7449862223) (lf 7449862223)) (lf 1144045712696983758)) (node (node (lf 466969) (lf 1144021518340046878) (lf 466969) (lf 466969)) (node (lf 1515687) (lf 1112485875318915098) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 9445624766435030515744) (lf 16711950489) (lf 16711950489)) (lf 2040055)) (node (node (lf 87421577519247) (lf 756691608480841758) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 107764152664132) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 7305793455477668479024) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106334)) (node (node (lf 125905692565667) (lf 7822176177757792567324) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 8117414147233648443406) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1153029265336959044) (lf 131407143526599) (lf 131407143526599)) (lf 3244315))) (node (node (node (lf 87420906365063) (lf 3244397) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040452263) (lf 8264979109117012951084) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1062934181703188506) (lf 14698602707) (lf 14698602707)) (lf 1056877)) (node (node (lf 981871590655615122) (lf 1135014320561684532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 87966299349024) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 6936768495413189017636) (lf 14832853203) (lf 14832853203)) (lf 16980599003)) (node (node (lf 53330676293663) (lf 1116991673299042356) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 135805658841168) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 1071953475720052784) (lf 70925010313249) (lf 70925010313249)) (lf 8658067553)) (node (node (lf 11745419427) (lf 9150395794262824747036) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093634) (lf 8781541969884674048014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 991305) (lf 8707854103567829532742) (lf 991305) (lf 991305)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 15772115119) (lf 6641602572536254922782) (lf 15772115119) (lf 15772115119)) (node (lf 647179) (lf 720660608143589402) (lf 647179) (lf 647179)) (node (lf 68726792478821) (lf 9445732885811436437596) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 106114751733905) (lf 9298167918430513791028) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641470535) (lf 6936768493214165762080) (lf 52232641470535) (lf 52232641470535)) (lf 2023603)) (node (node (lf 14832345243) (lf 1144030866671910996) (lf 14832345243) (lf 14832345243)) (node (lf 16845889723) (lf 1112497971423395888) (lf 16845889723) (lf 16845889723)) (node (lf 139103053766869) (lf 8781532974780047196196) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180253)) (node (node (lf 123708011454617) (lf 9150287705672744402968) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 720654011073822734) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 8707755018878469062716) (lf 15772475619) (lf 15772475619)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 1417381) (lf 9150395800859894513704) (lf 1417381) (lf 1417381)) (node (lf 1679557) (lf 7305703371390492999706) (lf 1679557) (lf 1679557)) (lf 1135037413527748780)) (node (node (lf 10671562903) (lf 1008889885857349643) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 9150621013826612281444) (lf 4094074917) (lf 4094074917)) (node (lf 15101255833) (lf 7305793446681575456800) (lf 15101255833) (lf 15101255833)) (lf 16712114389)) (node (node (lf 52228882915343) (lf 702645114417414168) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 1153057306105086000) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 8707863092075386617892) (lf 69825498701855) (lf 69825498701855)) (lf 9335178535360133824700)) (node (node (lf 55528088969251) (lf 6346391615862070296604) (lf 55528088969251) (lf 55528088969251)) (node (lf 7121298999747529801888) (lf 6936768483318561112078) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134705543946405) (lf 9445795918614033694780) (lf 134705543946405) (lf 134705543946405)) (lf 3244303))) (node (node (node (lf 13758734481) (lf 3162463) (lf 13758734481) (lf 13758734481)) (node (lf 26941189316623) (lf 9150611973642008690728) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 882790194729222170) (lf 16040714439) (lf 16040714439)) (lf 1144045712428351662)) (node (node (lf 1269787) (lf 1026927928699289640) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 98416626106394) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 1071944679627030560) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 13872528070710259515448)) (node (node (lf 122606218043535) (lf 810740301567524904) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 1112511166905303108) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 8707746005082144538672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054)) (node (node (lf 125906229502117) (lf 9297915703657241051164) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259681833026) (lf 9445579720543152078862) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1108012517094375590) (lf 9445723865418042146884) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440925))) (node (node (node (lf 113811198713999) (lf 3359091) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 9298023798844391161900) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 8707854079378573721626) (lf 1744981) (lf 1744981)) (lf 8657936433)) (node (node (lf 1286173) (lf 900827140743299136) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1112510064977739808) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 8117360116132747804708) (lf 16846151899) (lf 16846151899)) (lf 17114816699)) (node (node (lf 10625612834976808796184) (lf 1135012668878323776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 1062971569863491678) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450596896) (lf 8781641067768174051376) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658034753)) (node (node (lf 8486285992611741450374) (lf 9297996768450533867548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 1062927584633421838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8781650087062056714310) (lf 1925227) (lf 1925227)) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 128655344107682) (lf 9371954882630858309662) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679555) (lf 8781370839695903424538) (lf 1679555) (lf 1679555)) (node (lf 8389500973) (lf 8781713150650979549278) (lf 8389500973) (lf 8389500973))) (node (node (lf 3557007385) (lf 107214867136570) (lf 3557007385) (lf 3557007385)) (node (lf 864788446912544912) (lf 9298023806540972556346) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038163) (lf 8117360113933724549152) (lf 14967038163) (lf 14967038163)) (lf 1859795)) (node (node (lf 121508719763613) (lf 1135030264486920288) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 135801497845808) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 8191246171619522560036) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719069)) (node (node (lf 8265006124671624773776) (lf 6346436649659320827928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241712) (lf 8781370833098833657870) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162520133) (lf 999902477678149692) (lf 59930162520133) (lf 59930162520133)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3293521) (lf 13356032135) (lf 13356032135)) (node (lf 1941677) (lf 9371810772940340330536) (lf 1941677) (lf 1941677)) (node (lf 1695823) (lf 8707655920994969059354) (lf 1695823) (lf 1695823)) (lf 8523735143)) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 882783600276701198) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101239497) (lf 8707745996286051516448) (lf 15101239497) (lf 15101239497)) (lf 16980549813)) (node (node (lf 88521357615247) (lf 1008889889079164952) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 135802303152188) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 7231970450385677025328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 115457138711704186634747966)) (node (node (lf 55528894308389) (lf 8264852999531353325596) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 8117360104038119899150) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099004218327990436) (lf 8191246189211708604484) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178773))) (node (node (node (lf 112161730035856) (lf 3342687) (lf 112161730035856) (lf 112161730035856)) (node (lf 12819243183) (lf 6641611587432091074604) (lf 12819243183) (lf 12819243183)) (node (lf 16040714383) (lf 8781532969282489057306) (lf 16040714383) (lf 16040714383)) (lf 7449976913)) (node (node (lf 85232590957988797898440714) (lf 878307491996762156) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 999897533902471194) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 8781641058972081029152) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 8191210140627843104918) (lf 810742500590780460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 135802974240838) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051153) (lf 8117459201921619902512) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345)) (node (node (lf 8412526037914533249156) (lf 7379472334386467536924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 8191237152325639897102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040425) (lf 9445795923012080205892) (lf 6913040425) (lf 6913040425)) (lf 3178785))) (node (node (node (lf 927837191354318991) (lf 3252619) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 35737416622125) (lf 9371954891426951331886) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852499029) (lf 9445732849527552720922) (lf 7852499029) (lf 7852499029)) (lf 663601)) (node (node (lf 4093878299) (lf 1116999922857476160) (lf 4093878299) (lf 4093878299)) (node (lf 16711688377) (lf 806241101328810020) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 9445525689442251440164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732019293)) (node (node (lf 88521357631633) (lf 1135017066924834888) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575599) (lf 6051225688587089690638) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 9445732861622180626480) (lf 17248821471) (lf 17248821471)) (lf 141304359002305)) (node (node (lf 335909) (lf 9150449837458353291292) (lf 335909) (lf 335909)) (node (lf 4899528773) (lf 8707854072781503954958) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 999920069864292432) (lf 16040960235) (lf 16040960235)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p34130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ece1e3802907c138b61568e2c9f631054209847d0a260f54428c85110e6207a52ec0ef002e01ea52dc6f50ea51d8e52d8a550ec629727d7c27105c93dee17e8f7b01a90c6e156838706353eb613a81d49f571a6430485d70cb13e4e7c985289eef0ab418d44179eee105a7d4c2750c16086a7d3c7030e0e300a3e5c7cb015222243df4fa58c1e1a927d1c2371cc53e8611b8f9f8356087a77fcf031dfd3e76305821c9f2308a47c84f9b88d21a927ccc0c9014d3e5e10080429f2b080472e487984ea2f32403c8790d09105e20b8415100d3bd677a8a009f27015453b4f5d84ea182c7ae4f91844608947808d2a900f0d0c06e8e33100d3dde1848f149cef03ec220844b1c1a2dac5b4843b087e148c7bb84771cee372a7c7c43b0896110421f86fd0e0614a42918b731c222dc407b811708ee3ddc6398dcf1cef023c73b4f8d86363c5613a8f149f1739dc2458dcc9cef104c06683ff1ced3e2643987ac9f0f3c6441c4f858246016a7c1c4331eed3e060548f7f8f521f0644587c08f5721fc3d5804a9efb03240d04f7b85ba0eda7bbc3c71eee148a7bcc49109123d927bbc49109123d9a3e1c87f0f853dd63e5888910313dce307860d0d493dc60668eb31edf05dc7b6c7cb11121f7a7b5c2751e2d3afe2768ebe9ed3161429447e7901e1f9a7b3c4311ecb182430386a49ec700ac0224f6182961c827afc39502f53d76110801901013d6e18482209eb300641104f579eaa37a42278de49eab11142218df69ea7050c77b4f51856607827a7c08f014d3a562768f031d2a155a7a6c5af0d4a3d2e27b860908613d26184821e9e8f13e40784f4583620882390c5830e413d0e3a685569e831d1432a4f3f8d661cda78ec0251e393cf62188f3b879a1a9279cc60b1e693cde2768f0c9e6b08dc73c4f3383560862798c1ab03b13ca60878f2900b5202644588089e5f0bf41db4f2d8ac21442795cedd03413ca621080ee9d67105c20a8eb29e4f00440794f25885e0882791c5a303893c860128f0b83563c2a78fc48b0a493c7611b80609e3721cc3f24f199116213278bc60b0ca93c563058221004210c2789c0831e2309d403f4f0f81063bcc007807a9e1b182c2184f0b846e0762784c57f0aad3c1e27685569e0713b43a28f029e0b13b4781c57b0aad3c0613a860b1cf13bfe2be843b023a13b42ab85250a521d2c77ec6bd0e613bee08485109df3182c1104ef789f203ba77aca7700aa25da779c43b01063bc608e805a9ddf1b54368855a9ddb1b5436885509dd705641c680809dd30b5c35085d49dcf09ac03e4ee5862203c23e8c8730fa13b8e25185508e431d142ab47158e2a1c843524ee18dba136a76fc1ab03b93b761d583b305c93b6e15882af00453b6613a80809daf1b643524ed584ea01f23fbc85d0fed3b4e42088551da3118c20a850c9d9f0044766c43d00c1394e21c8e529d9705140a482e490e321744384559886e01822aac559084e1552764c429085e154a746c6d107123a323a9c6d10ea50d4e1a986f10e613b1e181820e9d8b0aac17b82be9d8701143d9c7b311121e9a760c2d1059a059275fc57d0a5120d641a841a9d7b206c41c4ebb90fe1eaa436c88b10d90c3615280d906193ae616882cd02b53ade4088893912a224a36fc6cf06061b7a75ac4e9026e036a759c08f01b53ac63da881b9116206a757c2e102b53ab6414887f0f6d200644a88009d5707b42eb4ea985ba0352753c6cf0dbd3a9634086770cd63832745c6cf1d153a8e25185529d4312143524e99871a194a423ce99108d3a7e35f82c09ccb04ec1648e650fb53a7636886eb0e9d3a6e0808c149d1f1b4c7474e99912a22023d1c7a310060c2a442c88711093a5e35d873285870aac1614e958dd61cc20b0c2ab05e60afa0aec15d05ba05823f0c88b0fc13a4e35f87329d231b3c35a8e8f059e1b7a43bc6cf0d720be436f47a58f4a21dc3424e8f8b22175a746c6f70ea53a2e35986de9d131a741724e878dd61a92742c6c305813a0e15686d10dee1a9215ec2ab05790b0615582c09d031b94185c2a5061539fe44a88469cfb1bac3a84e7b8c0a39e60d5821a9cef0f5473ace73015107de0d481f69ce7207c3e2c8730f891ce627980ee85770aac15d47358e721a2439a4a3f8d761cdc51ec6990b75170e35e87368b7b1b4c0f885990ba90f062de868b0b850ef61e082cd077928ee51f8a3b0ec628f2738c11d1cdf009c02d4e6d8d8216e2735c301041d21ae25183f08f3f1e7c4354e6984a210f4012805c9ccf21bc40ec87f10391276366849c9c57009c7154e65910e1fea1f9c3c907e5398e013843700b9398617d830103410846121805c8417082c16782109cbf07d42c885d49cbb101471f4e5b878616841eb4e5990e6214272bc3c30b520f5a72ac1ff008d394e30284309ca317fc2184e4f83621a92726c3c307ae0724725c8210fe721743f94e4989ea1a92723c25b00d1391611f86329c8713e42184e4183f60ffc71fc02f008d01a60268068904b22244124e3d8fda222c3d44e3b819a05e271cc03500d138de44487b29c6b1e9c719c8890f9538c63e6888b0f691fbe43f87ee90cb219c432449b88ca126a717c6d303da0b92716c3890dee0c6a0eac45f010107360e681d5004538ae21b83e09c531b443258e2783ea176a712c03d07ed388e173831f073d) (ReplayFast.packedGroup 6 0x16bc2db86a4892f13e4390446788fa0f62048c479092e02442334f7d87223df40214fe38dfa1c046d283b50e8a1e427ebc55d1fae14427f0c4df09c21c846cf4fdf9c66139c7ef80da912f1fa444b4fdf80121fea7eec4e71fb7023c06f4fd98b920faa7ebc7010b1636927e6c1251f5700b40334f6b84d601fa7aac6731a853c0e22b83f09d6b021c135845f00fd388e202804494bb1b5c6c849a98852086a44ac4ed0aa612541f483ff1e3e361a447c45900760202446c1a70ff1222e12d8e38911304dc39f88878002019a43fc12501ae04dc7168d9f0afa13b422d855690fb116401d807a90f719bc6d248759c6e01a2433c45510cd21ae21f808700fe01ec135803b1b46112c6c8486789da3a8a42ec6911f551c8622d87208e7f013c75a46d788aa21aa1eac3c307a90f661e183d887a70f0c1e943d787860f5a24dc6cd09351b1e36386d68d931b2439f40e1809e038206fc04f01bd037602780dc87cf0f141f343eb878a0faa06dc04f01b501ae026806a80db01340364067809a019a1f4c3c507d1215e1b78e22902f205c4d4484988be3daa421c45d14b9205e2208f54901f116c7814805902e20123eec8170fb91fa644387e88f43203c3d0480d901e20323fac80f0fe91f5640787d48f93203c3e447bd901e1ef23fec88b0ff91e6644587988fdb222c3f6483390ce21220d3c875034d201e44788069063223c4464803911e200a3ecc8950fb1202e42e880a8f3721fc3cd482990fe20a23fdc8890ff51e5e4448796905f222442b468590fa1a12416c87b0d09119e4218466883720cc20d47ff9062106a3fec82f08351fee416841a85931ffc16447f98ffa0b223f4c7fb05911e763fc82c8834f1fa40d3400d8f3a00323ccc79900191e863d0800c8f371e6c00647978f2e003271cc44d009a38e2755c6d31d5539f63688e7c9cbf1b4c72f4e5b8816396a1fbc3c907ed0fbe1e483ee9c4b0f24712474f8da21d3a3abc6d10ead1d46368875088eb0f2c23a43df878e0f7a3aac6d10ea902661588098857f0aac15f45d78da6175a713c6d31c4d176e36985da8ba71b4c2e945d58da617522ecc6d30bb10fd61e483f487e30f241f8459b879a166a1eec3c707b90f8e1e383e287c30f1c1f044ab8daa12aa774c3c71f9937d622f8df48d2f1a5c7744e7b847239ea715c3c71c5521ce23b852490b721cc42d4fd5845a39e27e9c81b0f513f4611681dc9f9f13cc7e54fcd805210cc24885b707c53f2e2c38f1e9f93115c218497789e225da7e3c40b1b0d3c7e2198f1e9f8b11547514fc3883a109c2924fc188660f1c24583e29dcf117c7734f93811210ec7c94fbf8de2087a7dec04d0f521ed40228067019204940cd4fbb811210ec08e8f938462017a7c8c0891de310ec7784f8f8b522532738c433011239c23d8c80f0f613e2e2198e709f13044c39c4f718dda3d8635d87309eaf0f1c219848b00520f7a76cc60b04c6086a20bc7070a21078e20b81e31b4210fc6c8844b1b4619dc6d284491ec2367a0f1c4410cf2365a0edc1e30026076a74ac739002e3b626fac03904ee01f20a7c14f05c925de27786a4882f105c4bb8df5089239de3398e069beb25dc3398de6943313cc08b873901e2004400b8061042602024d4cf570892112c70449778882110c33c8df4882f10fc20b814b12ee3f1422089a900fe112c13a8a1892ef10fc4d48417029601fc7c582751f21105e74a8fc508823f1c0828e951f8a26a473b8441089628647e3839504fa0ef420b873512ed105e7e38395087e13b4788812502aa10ec20b4e779d2a3f144d48e77087e11042258f6b143139de2208f891ee213b42258a191f8e10fc78881550a8e1bf42208f8f1cee31ba7c8cfbd1f7526a604189a89f1b19cc7074e95887e3e2c74a8f611f793cfe3c88f3f0f253a5621f8e949f1710fc2208e959ec23eea4d4c9a904fa3a547e2844108963f1c50c83951f223dc47c48109077a1cd453b805514013e2638287071c1d3dc670086771c093a5621f8e951ec31d147b547cd91161f323f2cf890fc93c0611b8f009e8b3d140818109182d3d1666880fb18d53d0e01281de9e130bec1db4e959f7e3a52782c60d1e892136172803904da02023f0c7e110993a5621f8fbb0e8a3a54784843f00e63c5a74ac43f085e09d432a4a73861204947ae49a993523f1422086730cfa383a4d4c43f09da26a47b08fc0935326a413e83bd1f8a11047e385790882112c50c8f91072a10ec276843f14e61bf474a812502aa105c07d8c6f0cee31ca20bcf91087e3c1433b841718dd3c1621f841718e53a5621d84ed1e86155c74a874b0d1e1af429281171f1929ce220843b0a523e4c02a8f8f14ea1dbc7074a199d4a38424d4c43f1f863eec220844b1c1a335c11481050882112c66b8395087e3e2c4d4812502aa3dc463849a999ae15ec21d84ed1e0a154c3bf8fc913ba286446f8a7500a214840b689a9097629cc1ef83ff1b993f26276857b0aa610ec02a852513f626f40b684b3131d3e2e22584410af610ec27685230a5211dc08b8c71011e3e2a7e3ccd50cee33627e1c60b1f853f167e28de70d0237ea7e2c6770cf237aa7e1c7451e0601cc32a4fc19f763efe2208fbd889619cc7064fbb9f76379c2228df89f77198433c8de894bb13e40aa8a5c9f7308040254fb783a6082a7dac3cb0861)) (q (ReplayFast.packedGroup 6 0x4346c38f1d1a0216a415a808900ce350c3da87b71ff607ec12b42b588763c74680802d00be088c1188d4303f6019c3da87b704af1fb440d8ebb03963fc41ec41398f6a019a086c02d023a10ec02b81251ce2009c6a180670f6e3aec78e8d0103f6011c1fc848b07bd015e7fc9003083a015c7898bcc80af3fe415a82591a8604e46d0810d04ae015c7ff82371a0216a423388230f621eea446c6c109251eee01687ba80af043412b810118920ad4801842101de007421181391b42015c10d862184aa00b403487b50c2f206c72d4257821a04e415a900304ae368420c861908fa108c21083cf0786140431080571fc6278462480ef01e2025c18c84930b861b044f2861713c518866d08945046e340480d8f8e84b3022411890270026016212bc10d027211f415a804d2006108c21083c31b423fe459c8b3d005a18846a18ffd189203bc0468fe10ffa20d43fd87b50f921e8440c80690152119c12c82570196033c2d4859f11193f867f08da08c430ad47fc90270026188230dc47d0f9e38cc40e884b08ce185c289461988fa186c30c90298a2621442335025811e139c1318fd5043a340418485a901be40867ba84669fc700b471e4fe18cee3f82310c139009a0f0c6d0810d1ff2022402c8621048634042d48e5b1042206443887fb0c4613847f18d9ea0370f3c280847d12961b04249869f0b81400e7fc9021009a3fe4305813907863684086802d204a004c00a80252036340423e85a907b2208440c881f10461fcc3fd8e590f62409c6a181fb00861f5c1139002a04f08c476c47bb83f61eea812c2b500b602246a18f1d1a0207ec09c8da10b5200b4086846710461ec43ddc40b008d0ad60168139009a3fe430583c31b42043407b810f1892139c71e822300aa08c411b8d431a0216a40fd84670f76208c12a82b4a047206427387fa82733fe409c9021979a117c78941399b0e368409c80f7204104e66c38da102724086737901f81123d5280ec20b1391390e22d8e42a037137c270843108b6367a80cc7970f4e1fac02381c507f216741f04ffd89ce01343fe88350f6a0ad412a80689faf1b042dd4fcf9c6201b24a0c1cb0156167423b83e28273043c624808f021a139c6d08ff9005a40146a1813900aa2504305889b1a0207ec71e820b11a13df625183ee9c7b023c273804d136e095403487b50f9a1e647ee81a51e9126de10d821d034a0c243cd87cf01bd226e7d0889b1cf125061138d010356182c10d821f1137095418480691c62037a09cd0051a8600b4086810f1892139c0268027086e36847fc8e630446182c11b8d0103f61eec12a81390416226a3ddc02d00d21ed43dd87b71e321fdc75d8fd71efa0a2a09cc08f09ce0ad442a883512821f3409c879892831ea402383f907be11dc3ebc6150a250ad604787d50f4204e67ee81a51eb504367fc8da102ce2ce459e8d9d0876047477f8d9f1ffa2f340168941136e02246a18ffb1f9e361c78e8d010b5207ec80b806900ce0de412b8137027204343eb87e9019e0ad40218e3d0395405e3da87ed1036072c80ac0a507b1404e3da80689f9f36747fc8ffd179a00b477f8d9f023a404c03381371f9d404e08e843b004e01846d089b70112350c7fd89411ff23ff45e6802d201a1edc75d87b50fda07ec021804707f20f842ce9003813e072a4dbc9411ff23ff45e6802d1dfe367c08e843b1b423e2c02f805b1b0e088c00880250e72340462485a9026e08c46a181fb00ce1ed43db87ed1d76072c04f804292833fe47fe8bcd1dfe367c08e843b1b4225040448d431ff6400c6c39015136e312439c84f3202526de0168137136e019c3da87cd0fda036c00382371a0216a40fd81c4a02b10ec26f84e918921ce4809c011003e018430582370862340422b85a91b220ffc72090119fa60f5a801c11d1ff23bfc6cf8ffd179a00b480190111f9f3f3c6245011826e019c807c7b50f9a402e04780daa007047426f8fca9283047421d805b00221ce4624813712813ff622f8f0e9dff116c77f4ff99b42368c7fe8bcd01063fe46ce86611a86400c6d18da10cc2350c32e8da5076a3ff45e680832016368c6d086611a8619746d283b51ffa2f34041887d1b220f147fc8d9d0bf2043c624804f09ce023c41a87fb20021f244258d871fae11f40d080c90151403611b8d00a00f139c2708c491086367a7fccda11ff2368a7fecda11b463ff43308d430112400c6d086611a86022432e8da5076a401c805c58b033d4026425850ca00f36843308d431ffa01342fc810f1892139c8028d87078611f43fd88191096119c30e8512a00b0224800500384623ffa737c4371cdd40061188e628c43088c7ff804d005a18827ffc0f700be0164210801101de040462446218446398c6c383c31ffe1f24310805f00b21084008802501de3404624847d011e02ac0dc87a08c430f0c6d0810f1892139c23e87fb1032212c23386210a253ffe7318d87078620d426f84e71892043c077801100b13ff66d08d9d1ff319847fc4ffb8446089c03080251a013fe608e8da11a86022432e8da50b120ed40cf4ff7805a391a7fac44f08a6367c0a58bcc9fe710bc3274ff18146010a7f7c5e90bd6011a7f6c5810aa53f867f08da49fd7138441a4fe38e023f8c2c18da49fd3139c06e4899900a22627f3c4190a213f96009821a8e43) (ReplayFast.packedGroup 6 0x41e61e3843508613f862258fe0a0ef3a3c32950758816418a839c2330c61177e2ef83d6a0e310d47d9506f9fee41b63d98042a0d713b42798d9f1892415622890549e27002c21c81b916762cfc2058d870b0e3f2c245852d09e213bc1ee87291e2541a66d190678bfe3f227d9c5b51f653ab61f58ead1c7140c68188044a0cb1814119821aa0c707fc7f890619fa6011a82fc4350b5616c41ed89770a561894218505d89f61a9282dc2751cf541663948fb58e2e25dc7da86a48feb112c2e487f4a0af17fc1228630a0ab04dc0335053847218c2828c0290b6a3f0281ec23f00b940be1e3901987c20f7c8298430945309c46c34a2588fa02a2508c3fd0825267e11c901e91a31c7435244138b4a0f5a138c47d07a906e6005843d021e06e40418e690c0a08fc731805d0026086c10f82711ffd06e608e8d9d021e3124273808f009e002c21e80f7179a00b48288d91079206e46c383c30c0a08fc20989b71f4238f41c28f77087e1be421841b9a0a236441e4811d1b3a043c62484e7001610f40dc80f7004e41346a1902f1a0207ec302823f207a01747918ff702fe06241618da308ae10c4105802d011e013c59d8b3f11a2267c5088a21203204dc0dd80a31b3e28a4512905389ee16ac80b5051805a04746ce810f1892002c07b83c5089a181411f8e3ca09f0bd436282bea09b0224825c24b1cc5412601485b507c5177e71f85df07d5411e1c486f70ead3f662258fd8a08b40e41eb50438b221752820c77b0e6540fe20e84290c6140ee4bb8430a06b01ec01b82e49c9f40e40e248d38dfa144a13fc5ff0c6106e60878c49011e013c08e8d9d001610f411180f7206a3404302827f1b0e11f40dc8d910792104c5e6808308b221f402e84310026043410f44139b0e11f41e1800b0c0a312404784e7009e00b44db84132066350a209c605087a022412f805d00263ffc10f41b987fe40dc1ea81b9103e1f14055427f8016181481a8d01021e3124047811d1b3a139c027843d044603dc59d8b3f078e009c7318f230112020c0c68d43179a07ec016903b1b2240f47fb8da308ae10c413f841308a226dc6cf827309ea13dc7bb8e4e84ff18141118e3d00d209fc10588d29fef114c7fb503d805a023c3da87b70f9a3aec06f873f008e0c246cf83f9043e006436b503b878a113471e50398b3a18c281bc3c3005e0ffc3d0882307a940d60878c49011e04746ce84e7044603dc0058e69010605fc0c78bcd005a181473d8fa111360e147bb8e2d087e114437c85571b3d40ce100840b008e40c67e983d4a05f16d42078e2aa05b11f420583d4a057098473d502589d220d43ea80daa03f00a42da860503563c8c80dc1e103ba0bd415f5017890e123c352501589ce037a801c4e10a193ffe7bb86890d321bc47fec5bf0c693fee1f48ff907a93f862d283fd1fc13fe641288189feb129c0634ff18b4a102c1eb4fe3837a0f5a7f0c3d70b92206441283ea9f1f16d43184f59870a3dda7aac0e909f613f4727ce4f043d3c8e21a85b10c6a1af41f14f138b561a924f0c6bd0e6522863e887b91f551fd602383eb00db20943d3400b9b42407c005843f0fea01b243cd02104ad21ae012824300b11fd600584531b461fd46d082591ea91fd6005843f0fea01b65e6806d1fea052c6d18d9f04ea112403e803b1b2101b6036800a8feb002c2298da3021e312407b80571b3a36843fa8d871eaa182c11890248feb368473182311ea911b62368098830f1684233406d90d621f40f18d4280af002c21f8b3b167e10ec08e80571fea368c036818701062f3422684511b22367c1e484ed1d7e149421886bd0c123d9439884690c371d142a8406d8016015c7fa8da3023a10ec21f805b00260054305843109e613b40868d9f0442114443c4057801610fc7878bcd08a611446d18eff1b3d002e6d0805700da2f3409f8083001617dc2fc8da308be37d413a807d003200ec110831b030338b442e400b830236740368bcd0106002c7378d870786015c0a58d9f027e3124274804f024a0ad620d87d104af023c08080da830336840368bcd0106002c7378d870786015c0a58d9f027e3124274804f024a10ec779805f002a00941118d01011e16a411882571a86106c41a87ff03f61f443fa881d0396405406d400b80ae01b45e6814b1b3e04fc62484e9009e020c0928da101ee04740c082b51b3a1f5430d8c49009e1f443e987f3078e10dc7318223046208dc6a18d0104ae106c00582891141095e2fb85f91b46117c13a843100fa3d64086c6f90635002e0058f2280db015c0928da1021a3eac3da881b00da361c12b8d010c4316a423342579b42015c0928fab0f6a0134086825700da361c1e187fd0bee08dc3108e7880db015c092806d0112350c7d587b71d761ed478c87ed005a05fc08682571b42013421b80271e3a3fec68081fb008e010c1fc83e107be167423b81cb038a002c3fe809f0fad01b602b810d024a278403649e39c6e019a036ce6f1b0e36840368223046208dc6a18d011f5607ec2d490170416250a036ce6f1b0e00b402f80590846004c012821b1a0209542d4806d1d62119a4f0c057021a095c09289e10569186e6c383c30c3620d24f0c7d10f723f323ddc7d10f72019a15ac0f7021e402c624425789ce138462481431b3d043602b81251b42367421d811d005a))) (q (q (ReplayFast.packedGroup 6 0xf7c3e18804825f04b42b190c28123009c21b8d91221e21ec04883df08ee002c65580cd0c4a367421b8b3b167e04bc6d1839b08fe367c24c90028a1f13f427d86fe893300bc4278ebb1c4511fe1e38e430c12181c80b439b805e002c65580cd1892023c05487c50f5a388a097c00b221a32aa048cd91001632ac888800b19560fe46c8802f03721eb478d87a7104a1ea478c87b1078a03343128d9d004e10dc1e38b3b16722cf459f8a7321ba3dac6a18a291b3e1124270856307d20fac048817902fa1264097839b0b96171c3ce847f1b4217fc21884fd09f61bfc1f1862d08ee1bf428746ff8b5616c4352447f8ac61384801851108fe1bfc4034f6b810a3daa539c00b19560fe40dc87a90f9a18946ce8c49011e139c7ee8a7301b521ee6c8800b195621ec888d10d1b45437e30790dea21b00bc202911890f718946c8910f179a21ec21b802707be11dc0058cab1b3a00bc226911318920f1c8868e43222a367a886c437004e0f7c7158b3b167e164c304901690f7002c6558d9d005e11348898c49086e0f1c1fc81b90f4e38dc41290b71f560fa46cf8125092a13e42ad8431221a17fc3a2887b1b41443e6c886251b3a444488d910ea23f396420d511d89c2033404781290f96095a88dc45f1b460fe4017800b195644660dc91178f4e20947ec51119b2218946ce8bcd2222443a88ad003216e1ef442a510f886e009c1ef8477005e002c655840503721ea43d38f19104a400c8875113811e4322888c00b195600bc1fc81b90f4e38dc41290b7221f367c22d910d9fb2368a87ec60f0861189621b8027220a189287cc23101153e5e01690ba9f0700b40dc87a90f4e1f3471b90ba8c4b43f4013843716762cfc3128c49022e13cc7b8c3c70862122c78f83df07c614ac2c2905f1ee118960058cab21f2350c6c880cd21fa023c0058cab005e009c21b83c716762cfc2458f9707be0f8c3d487a707f21f3441290d91fb2367c6d1857909da3e0c21886bb0dda18947b28731093e186a885c1271f5543e6013843721f23124884c117220143e66c88027086e43e45e6808521fd43e6047802f001632ac06683c5089a049c09c90f900ce34043da87b70f823aec05381b5008543f6013843721fa4416245840f07bd43f68828d4321fa312408b8e6f004e10dc0308d91084e002c655808b019a00bc03a873901e202348838d0103f6010c3d487c1015211dc1f1852b0a4a1aec315858506a5441e21b8f1ca20b43f462481172207009c21b91018462018287ed0fd1b2143fe118805c8273013c1e28035024e1e6409c50fd878a10fc0058cab019a00bc87e8d4321f2340487d8027086e122c1ef83f903fe012287ec02f001632ac0668f9721f7023c0058cab0f521e9c3e68e3721b242ec6cf845d179943e60058cab019a023c0278027086e090c1088085179a049c03387b50f6e1f043cc8ebb014e069487bc043056607e40ec50f59b4219846d150f38af2148a878cda31e6e367a79ec4ed087215e42928529091a121438b90951e7943be302902ea01338cc80450ed8d7616ea875c4ed1ca543a622787faa1cf0e746d250e58f922152871c27704f20b92870c5790a493ebe1368faea007158c80150df89fa10c286ec00b195604940aa81790ac6367a402c00b195611dc06690b88d0b201434250db83fe012a86cc12909d2036a86bc5850a45415e01b803905c9054e21a9056829f054c0a750d59ca63682869d095086143462fb8430a19f139c09380db219b3db40bc50cb862a15fc3a850c989ce049c3dd80daa18f3d9472150c5880a06e2833c3c920cd430e85b817921833c6c3dc50bf807e0b9285ec81d1cb542de22890b6a177049c7598066a173023c05450b7825a019a85ac0cd216707fc02150b1893e11d27e8c1ab1fa142be2ff8e42a15b033449b50578b6a415a855c1ff1cb942a601680449453182c721487f9d7606e60668044801706e40058f13214a28a46ce820b10fd41a610d821f03d60e1413d4a29945241a47e3450b8ac2142a835c43d215141a600581b9200f009c11f8558945306e48358d9114522f34041900710fa39bc092813f1b0e312423e82571eea0f52514c00b03723c4c68090a51a8610f40fd802d008e1ea440d906900c2009c514506b8372002c21e906b0372002c21e802f1e2634048528d4303f6011c3d38e371fee38e46d182550bfe08fc853c21b00260182834c23f00153c4e21e8251004a018243fc00b037242946a18201214e3c4c43f8bcd0106256243fd0a71e26002c0dc90a51a86080421e802d20d2011c6c887a71c6e21fc854c23f00c1429e00581b9214a350c100843d16762cfc1fc90a720d241ae5e68083047e017a834c02d20d21ecc02350698792002c0dc90a51a8600b421e8ff720d641a2853c411078e009c7e58fc1084e417a852c43d0112092c02f50a38f861f3a850c1b10b3521fe00980110372113401a8e3900ce41ac12a825b024a03bc6d18c4910fe3be284fc25d04354276228813700d5426e378831a9dab117c76a50998b1214a284bc44b0b920f9a84ac603212718043525091887218c2847c63308621bf426f8512a11b1b0c161508b836216fa844c1d903ba16cc15f5087824a1ce2842c7230c65420e1f582550b8a194a840c6030c02405a83fc9770d4a180c218507d84ea088283dc59d07ad) (ReplayFast.packedGroup 6 0x3cc10a8e530c16017c4328da090f712641e4800b1956023407c8c49020e3674279862508b210c407b805b00c202146a1823f0c1643d224cc08d01ee12640128d011676361c6c8887b00be08c411f8d432196368243dc625001632ac04680f91892041c6ce80f70932004439c80251a0213cc00a8d911676361c04280751a86432c86a44999676361c6c88625011a03dc02d8061010a350c7b88d01219612623f2c7bd106918965e6800b19562cec6c3808d01f2041c0668c491b3a18946c8887b1036102c0058cab011a03e462481071b3a13cc066802d1676361c07b80450f4e38dc85b87e51b3d21ee1e484f3005a002c65587a90f6a011485b83f91b3e15e436b84a308aa154400b887b07de19142184625811a002c65581071b3a03e462480cd179a00b459d8d8701ee11341ff80450f4e38dc7d581250e7200443124f71811a03dc78e4b3b8016023407b8e6f21f62cec0454b3f8c1641f259dc027011a03dc2ac8e6f001632ac59d8b3f01f2041c6248d9d091613cc78f852b07c63dc42c286bb0c5601d41a980f0a1f7023407b9102a1f3041c6ce50f187ae208441187f30f620714873c003008d432e1ff90caa1c3167437e8634a1bf1bc47bb503d887a40f286ece4b0389436604290d8a1b707e414e50d9846243620abc15700f54366130805d00fa108c00c821aa19739042d49010a01b16443524fcd89ee43f27e3c4f709ea1bfa7b5c5a907b13d9e01a844d00cd3c5641487fe9d67129c1f84e958bfe1d143274e478a7a12541f84e2388ae3d9a6d1c25b00d52ce62298e4694bb10ec08b805a912b11f4138885120051f961ea847721c1024612d8e390f6e20a47ec408d812202322e6c4ed0946085c218847b8b2e0fda10bc4a30baa0fda048c0911f8d023644a808d002a003c0088d9d08761f9423d8d9108b21734624811709e603cc2188e53042e182c6d0807d10cb368c04286611a8517363f2847b1b22116444a808d004a3404007800b195603342e68d9f09021f3c75d8b390095173604787e508f6364422c8895011a0094680800f1b3a002c65580cd1c4621943d490da88f7225404680111b3a10ec0058cab019a02446c3802f03721ea43d6881b1e3611ec624811709e61ce409281790aba173223dc7a90f9a00bc44a808d002a367421d800b195643ec2408d9f09da3c3423d48958122361c0058cab019a102c23e827110e7207c41187c50f62078e0f180a8900b00bc1ff8804811b02446c3840b011915ce29485250d7a1bb435241e380020112046c7e51b3a10ec44a8c49022e016c0f184f300c211641e48431010a350c0058cab019a21cc0258573011a0854079487380b602146a1806103f640322b9c43b0f521eb43e08f1b015215cc43948958fca078c01d84591b3a02446c3800b1956297444a8e23879210ec2768431167b13b4251857907ee19142a84a5d801632ac0488d8714ba22566cf84810f9e3aec2058894967307ec6a18261010a01f252ec08f0fca078c01d84590792367443287a91f9a22563f28d9d0876002c65580cd009607fc1008d011a860214108486589da10ec0058cab019a02446c387c1103602a423b84a30af215442918553071e39f472d87231b41078e6c88d9d0fca21946cf845d08f6078c08b81551d29078e6c888651b3e13b43f2845d001632ac0488d8707fe00bc0dc87a7104a1ea440d87cd0f8210ec06683c31892013c0478799014e06941598579112a3acc1eb81250b3a06ec7b58d011a86078412881e2912b11741f484950aa238b478a4865801632ac0488d8707fe00bc0dc87ad1e361ea440d87cd08761f9406684811892045c279805b010a350c2b985cd8a4a11dc1ea4573801632ac2ae858521ce05f2240c08f21b111ee01780911b0e0ffc0058cab03721e9c4128da308960fa424a83eb0b9a1eb478d87a90f9a1f046ce87e508ba13b423d8c49022e055444a80f10ab615ec1c4c6f707121d4223dcd9d09da1f9422e852f0876002c65580cd0122361c59c8b3d011e02a423b848108f615e429185530aa204940ac86eb0ea205e406d875909d615cc416c86510591f960058cab019a02446c38bcd005a1f94008800f002a388c6ce812f100e367c1fc83ff14b9388e5e6843b1c4610fc229845121e13f361fc86d69c472f347118d91005a002c65580cd0122361c7e68c49022e1ce40928fab0f6e3aec20580449f9b002c655808f024e3e0c7d583f90f6a1f3436b873f1b3d388e016800b195602446c3844d07fe3e0c0dc8c490f4e045c71b8fcd0e711f965e6800b195602446c387e50876388a3f2cbcd001632ac0488d870fca388e6ce8a738816201a43dc4f91b46114c7d5812501ea154c2ad83192195201e016880583723f4c13847e58122361c2058bcd005a002c65580911b0e3e0c0dc8c490f52045c40d805b00c2022c12582431b42395c68046258016045c02d90f900c1126611f8da08737092c02e409181220e6c01d8459001632ac3128d9d004e10dc1e38b3b167e126471583df07e20fcc23b86c108d2164435286d71b3e447486f8c488933103c048447f8fca05e21cdcbcd0c4a3674048840f001632ac066802d025e367c1cd8c4909f238ac21b802707be11541e384310b26115421b83c708622cec59f860f202d0e6e0058cab004e10dc04784e7024e3e0c06d83f90f9e)) (q (ReplayFast.packedGroup 6 0x103420584051b7507be4ac85eb12f903160f78527091a03124d2cdc9026e2f6a4d1ca5722cd082621784210c5903160f7819d09e613c41d7901f076a0ecc21080c51a0a08e48b883ed04de149c2458208857b17c42f28ab284130af4210842f0c5a08242df859122ea268c2f885e5141a2a6404f89b4934726942f089d31346027c51a49a593aa28dc04f89a48be7178c2f785f314b145c6217842713771b4c368864e937300b402340c7885e10840308013043d03160ce89bb22ea07bc27984f1075e407c1d583b3033610bc213878b0ca61b4412a826f018a031c10f8fa1137145b68b88c5c93731e2c368819d09e613c41d7901f076a066c276842700a645cc7128edd137219c40058ac122da2b5a4dcc9b915c145ce217917b12ee45cc2cd517b885645e616c80411db545ce8b98526a2ef3ac471c51719b1637648b88be0a2e7122c1e040c5a2ea1e2c36884f309e20ebc80f84ef09da10bc2159173018a12aa8b9c42f084e194c13791750f161b4427984f1075e407c1da84ed094e3b748b9916f137145d621784270f06193a4ddc19d075e0ed427984f1203e26ea8b9cad715c219e4566516f8ce62c063388b1a938716842d18b0093730aac5638b4116ee04dc07f89b893771b4c1f6825522de015e27984ed00ae30fc33f8c6e80af023c4dd805701fe42745e1867f17ed015e6a4867f00ad26ee6bd867f1c0d26e64e189b9065626ea8b8c0ff213945be279917122de19c43398bbca2e319c43398c38a2df13b48b6867100ad45b604780ff213a45ae33886731ad5427684e91699c621cfa1f6cef91e0a0abc4bb41ef833a13cc27883af203e066c21784270a2e1c7c3c3877f0c9e0fb426b40c78856007400c8013018e07ba52bc5ef0be617a452b5167a2ce17ac2f88ab0a2cf29242f38a4487db1b4c27784ed085e10ac1f680c585b2031405f89770362087c029802287db12ac1f684dca2cb1b5427984ed0186059408682d507163c144bb4f5d89e213cc21382751eba043477c80131de53d760ce901f1eb9458e2fc84450ff545860928552a2bf00ec36b515d9072456e40d8270a2b3138422187fca2af12c41f851558aba149a296c03507d5149e29384210a593e0e07c8f82a2a71cf429f51518242091c02f514f8022016a8a6c03507d1452e27c81430aa5452604784e7228f3f74055832b0a254516383851284af139c12b5143847e4506302821ea27f2144289480d901a215289ec7d510a944ee1ea88510a1944e61fd8d9ea26f108c210831101e6007410f5135805e0fa27cbc0cd01f2023c05487bf1c6e38cc7cb4215801e005c2798117086203cc10a80608c6f0c44079462f8c5e108c31b46ef83ea17520f7c0231db607bc17246ed8dda1bbc218513386f61b2213cc279029201fa898c3fb08c544b61e38433086144ae21d811d0a493f563058fd4a03f0df47bb4f2d83220d641dd4d9d8076116403e4d098d7e1bc47bb82cd070a39ec15e437186e20e8218dc0e5063534162ff86329a071bac3a94ca989c23cb23f2c04d026e13a43f28066990f022402f4ba589da116c218453b88220fe4005853b1a822e946c982311cc602240428ca91796111c0168c479b3e21fe43f883a974b10441fc8027046239c42ac8e63195203dc08b8085188e3e0c5e5453b88220fe4005853b174a321c6a24cad878a3672643c027005e11043328d4b190e33bc33890ab1a9219ec3d38ebb047e3534412883b0ab2398c1f484631b3e12542ae855f192e351c0bf8d90990f08dc80f86711a912e9600586651a96182c3388d490cf608fc31987231a9914ee005841107f244ac1fc80270462398c0448085005e1104332912d1a12409c131860b003a06bc0d8821d0bae19c429d8ba521563aec329883b08b6118c6cf85671b4d2e965d28d031b3e194c41b845b1c6e42dc682453b888232c46568c871e4609fc328865307b642ac39d8e83084e116c3d38475195e20bc24a855f09c214ea684c4411a1236ac659912f9b3e3664855512d846206ac4cf8ed90cca19c46da512b8462398c0428089004e156407b800b1f82045c11886652256409c131860b035e08747478e2d0ca144ae6288cb31f062f52894c24300c1361e2c28d86a24f17dc37e8632a1eb043c87a4211804a0842892c42922473b242a8838f0ea144862768bcca23b10bc318511b822644662798524a22710bc292457b8af6186a888c0f70a21443e242848d2129440e6cc8462a1fb047485250fb89e603ca87cc0d301a20b9287ac1430335186e22d861a93c7278c3d350938c6e18c43769092a1ab11740a5807aa197050c0cf507d876a068a244c6030c02124424486a4a0ef0ed4151502593c620da420c7bd10813dc641b8e371f5504e604781389c47049c0334d9f8ada118a6cecfd90bf23c526ccc7b1108136566da8db71b5e36a43a2845b09da15426c8c7450aa9361e39185229a8716d412283e31a03420431843b1888e0ec2655c5ff04d6117c6fa90770c6131263d4882716752f3622e855296770fac43dc5e51c7d219627387fc8c4b023c81243b18882110c2228ca91b3235045e58d9502963ad214cc0871d6a09ac76583b1040a0a6224cc3c91c45023627c8162801702340058cab093210ec87c44998c4a126422c83c9011a002c65581071b3a03e4624887b09e610c404680f70022) (q (ReplayFast.packedGroup 6 0x1c7c35f86bd0d761acc05d8183087636dc4c38ddf12f233ac08e805b126e009469d82b712d2028449d4979887636dc08280cd12f21ea43e089da929711348a64937926e251c051894a830736dc4c38ddf0786291c3d487a71d761f043e6883b030629dc536851f023a0154028811719d6320c027808f0902029c71082b71a76135c0f084a3034a37ec017879694db10ec6db898d056e34ec01280610526360c5368ceb077a0e544c74a6d8876020c2c38c0d14da149253bc43b01ee03fc0828c8319d613cc0418525181a383c2ae840914e3111c2314183819a060c6758c0d0b0e44ac536c4ed09e6388464180ff14c3023c39f4a4783f225e452380cd19d6161c26e4a4787f2011c0168c0d0307033467580871c1e19fc6c140bb8e5a1ca438f86bd0d761acc0c180bb130e377a3d5c3f90f5502ee0648db712f21e9c71b80bb020a33ac0ca912b010613b42798c0d1c1e388464184470d5304dc7d540bb819225e475d883b0f5a3c6c3d38e37060236dc35483f914c2383c675843b01760214606802d088e019c85b8463024e38842ae8c8309da045c29240bb99d610ec0648d8301160e54523817d02ee147c2b3812501aa388405d912094c30654895808309da13cc6068e211112320a523c39502fa15742b3852509da3882354c0c912f23aec41d83010816383c52386a914c1291e75d883b0f4e38dc0448297010a33ac606802d088e019c231816f148d29867078db71b062984606808319d60ef41ca8aa10ace388406a84a509a52986064806302ca022c0c48193050a27e2523c9f9024e045c641497983f2102c02541838e521c7c06481f90e5a1afc35e86bb0d6625e41fc804b0f521f0421d80c91b6e276c07b80ff020a320c67584f300b644ac00881830e71276e6db89db056e34ec50ac02513bb08dc02e49db928e029c08b808f1905261e2198983804e0f8a4bcc9791bbe260621983dc92f3383c18080c903f210244b3897900963aec41d86a909a602ec06a80a5023a2522354c55d0af2118c2218e208d2725ec4c083d11305192e21d811d00bd146635486c68a2f145c5d385a11761145e2d285a317c10fb621d812100c10ce633c86751a990cb639082bd80520f8a139c339067a0cb454040c1818209bc4ec831f13b909be06083230652298a0eac2bd14921784523418b805a278c02340c193b6298419a8a6c81730adc57f405780ae29dc534831f14e1015e02b8a6d0656298a02bc325066e2982029c18b0e3e1c9c28b80b900a6015c27784f109e613b4217842701823ddc71682dd05be09cc32c89770b9e12ac20884d28183062c38f805300ae03040ea826f07da1b4c3258a150f250fb60c5871f0a36108478e87230172014c217917112ee0f0485043b3a022256a0c5c0b900a6015c06084f109e61084712818b0a32261c78e83b307da3b04063823f1d86064c02d80131df209bc103901f01a2131c76e86930b82268a80fc48d03153b0e02b879487db0ebc1f64e6b875e1e5250ac0d11db9261e06980c087db08ec1b640b98916062c51b805301821084391851b0e3e3c7401383e30b761a4c0d885910172261c279842f084e0fb44e1ce2d0cb102e621580b5817202d4011498781a645920c5c0570182149c0c5879480a7014c2108987004e44124c3c0530d1e0ab40ea827505ae009c8bd40538d1e0ab4157842f043e1a8480f805292b7102402242098476002a029c68f055a075413182d7018239ac02941ef888e01a2029c42f055a3e840294165888e00b4761806880a7082427682d909e60b5434782ad03aa09d40b28263142a103427684f300ae0abc21782ad043e1a3c0ea820904ea0954215903100563b6c0f780531386261c2f8895a83df1a3c16582ad023e07ba818c0c1055a1a3c0ea8263041213b4279827504aa03248b3804520621ea423b881b146e270c1eb5167962619cc5ac4a1596d22d3c5608b6515ae2c0c58d81fb026e16a450a40578d9e1b64060830509e610bc21380d10992015c4bb8a3722ca3c147168654a2cb09bc13982e4946f047c393852680af0aac1568057023e0ebc393836680af1b6415680c10992075413a826304aa0474293872322de015a4e1c9c31612169451b501f8b7208e42df42098e460822444ce331c6e11444444f5d8fa220f2760ce2d203e1e3a712c3b50f292a6672581ca94b30adc0fe81ca94af1b5436784d6946f45b40478c5c946b396c4e9cfd31cb9030608e80c083ab274c1f640c181823d74060823b03a928362e783f693ab19fc6e549d3885e109c36986d10cb1075613a84ef09e610bc213821b043a006415781b100fa07540c2810d0e4e0db429386c512ee3a0c367878e87671b1416043ab92ee1c7c246852683df0ebc39382c106cd03162468976818313b427980c5085e10ac0f785270e4e1c7c08691650756059416c82e3018202f44bb81b10046087c26b878700a6068a1d5c2df07160fb20f7c0c509e613b424681ef02ca0b7c1c5838707d907be062848d03de068c28b84ed09e63b0421582d905c6030405e89770362008c21784211e3a014c160821f06da04320f7c48d018a13cc276842b075e0eac8b2816505b20b8c06080bd12ee06c40118027084e13b427983ab02ca0b8c16c897713a60b840c283b50766083c0f749d38b9e38920f7c41109b645d42c881ef136b) (ReplayFast.packedGroup 6 0x20743ff4f29827e043c794805b002e107403d517f83ea09ea8bec749029a155a36fc6b50dbd45ee3de885ea2eb0d6c1de51739e3214428b7c23b07d945b609090bea2cf045c030463789e618da8afc72d0d493b9627981191dc9024e04980af01b5447601d80229ec703247b15119894e1744172510384aa3ce2354c4510d513cde1e48f36a17f009485f50d98d4a3d941e68ba4a17f09340304e3b820e38ea850c459007621f41f88125092a14f2787c45d02963c3a841c60b0cb13df622a8f7ca0c7128c4af5031862a086280fc26b010a36727ffc3091f413e1e7c38510928b08c44a24fe5885a008a4d4c231135104ae1e4915e806300c409580669d8b1ae476249e393c601127e4c3c112f93e7e01681b89d8700642de83f29d8316442e9404980923dfc0534ea980da0122723c219003a03ca712c0c90aba0682710c2b712e10376273812701b91fd601784050fe937ee08d824700b10aee17a82ba913708dc44d4da18476361e08d8058990716cc2d686a49543108488e4a93825a062a545c45f0076173c1f945df907220dc41d881b104a3aec2ef4a87862208724fcc44d13f129de11c8f9e94db00d471b8825210601a24d4c08504c229b402e800f002626a403e4a6d84c210742118fe521b129961188e63087a181402e8013148f086c10f825f1ffd28c621e825300bd28b627380fd01b5105e084856309c2105a4ffc40907a927f6270882f1c6e158c85b812d0056391a4fcc8251c6e00d48a68067092a45824f7c40b005a418a4f6c1ab0622087a1f5c02f07d5277e03d81a1006e00e476e49bd812e11d24d9c083135b052c43e49978792103c36b499581ee3c4a4c3c4ed093710e46c340b38166126a174c2e90d8d260601e90be92f310dc1ef44d3822e44621f4c2e1041d05a605d87290d7a1aec0b4867b130e372a0b4c089132e26544c0816901761ca466a8399020a03344bc817d02ee15a409283e9087e26cc2268e07135a13b42a943e98d661af43948169130226544cb8cd5020a033405d839912f205f435f86bb0e3e1cb41f484d705fa134a4bcc7e31d7606e401689b289a7134c26b810507320f3c2b48775151627fc15b851b1c0e34ac4bc83010822035422a80b70aa50fa61f489b3810a2fda1f4c495005a06e43d38e37104a42dc1f489ad9bce128c70349978cf602ea4cac0bb0e521cb433d8da093031aec35e872907f22604205840d1b95264615b822513b1257e27684550aa1253601684470bdb440c022451d805e0ffc02244b793f2276c4ef41db907a118a0c1c38102be0b441dd41698d7a1afc0c180bb0e521aec38f872d0d66161c0b441bf87923f220b4c51f0a3a260c0b441bd856e26320b4c169037e15740668991132a265c0de8d8b07a215e40058daf0886118c41d8ebb0bda012a0dec9950732263c1de82970bda262a0b4c4b70aba05a465881bd072e328c0428cd5173a1024016844708c620e441d881b1d760f54050895a837b2534050809f150e2a4c1de89db052e076c5328a31037a324a4a6c94d077a021466a8b9d081226b20b4c55d020a03344af83f9001605a44a683bd010a2f4c4d6c02d088e440c4ad4169873a05a46a4808517a625b601684471f561ecc4ad495f820a03344af894d073a05a46a4808500162f4c4d18409088e07e40c5494d935a02944d944b79b16041465f41838a3a147c05d87290d7a1aec38f872d0d6606540c1894d096e362c1cc84cd1b96257c082840d13f112de26686b30e5a1aec39480bb129a03242ae8579096e25b41cc800b1b5e268c204844303f2118c6cc804a92db032433d8da11c0e25b44de87df0fc638dc75d90b7008a2fdc1ff8de712d300ec4b449bd820a05f24b6c02b005a00bc5fb8de712d311641f8495f877a0a5c4d1494d832a06fe33d8cd4830713341ee40bb92be060c05d872d0e521c7c35f86bd0d7606fa49bc40f07b906fe28f8e0f0aba03244a68c0d037e161c67541bf9b6e059c0828937010a360c1de839513d227f44e581bf12d12536016844713da3aec41d89871bbe250e2048462926f24dc4a68947128606fc69d495f830602ec39687290e3e36dc35f86bd0d7626f449b8d3b056e255c4b681bd03f6257c1188d82937b03244de8ceb010644ac6068e0f09da13cc01684471c42320c09b8fab0f6e3aec4f6c98712b6377a4dec43b1b6e059c0828e0f05fa26f41ca8d83010a30344f7852509da13cc710815d190604a42b389be937b383c6db8105087627b40428c0d13de26f217ec2fd1d520eea4f7c11700a2320c4b78f830812377a4f6ce0f1b6e04140b3843b1b060ef44f68d3b03b6015429289fb09da159c71049ed856e07ec51649bd82ce149427684f31c4205746418129137925be21983e28307060c08e81830e5a1ca438f8db70d7a25bc07f8c8309e6161c895496f8e521c7c35f80bb0e5a36dc35d896f01761afc35d86b313da27bc2f689c883071cb4394871f1b6e33ac0c1810501761aec35980cd131626542f6899693b70a541de41838e521c7c0c1872d0d7e1af435d89db1a7633ac6db82b7130e377c52382251b06045c0428c831c1e30342048f82948f015406689a693b7060c05d86bf0d7625e602a81da830702ec39687290e3e36dc35f86bb0d66060c4b7c2b712d334ec49bc23703b5060e4ab896f0bda25b205dc72d0e52))))) (q (q (q (ReplayFast.packedGroup 6 0x18628a6c44d2299037607e80dc8be7160c8be41d58be60752029c58900a53cb61798f2c834f0a9c0d34d4d847a3532685c43d1a153ca60418f289bf702246fd452d889a14b24f6c23513d9283622b8a0c946f162451b4d09887645421a7c34f1a1109e622f8278a16313d485844978286125a7eec1011fb93bae22e8eeaa2db10ec8b64a778c0a29da4bcc02712f1260e21b8982a37310a431951b79c6203828dac7970f4e011a8d9c4f3037d46c675e83d6a35f199400551ab816e058a8d1c4f3022614a28d0c6050e5e18d28c1c4390e5e458e11e8632a1e71814319453d89c214f2321c6430a7d43be31e8068a02b1b0c2dc4fb384c60a7a36bc3c90dad3d8e1318a869ebb0aa415290149d333a64327414182820ea40cf4f5b89da15f42924ed18872460a75ac7c30fc500363e2800c9b6f10dc1084559804e15626d9c0cd014d36b627886fe9b4b00bc4ad4d9ba2ba367a1f5c44108060faa6c7c4ed21e5225608388949a9b1814187821c9a17094c02e4091806a024265ad0db1eba1202629c67f00152f5e22a8430926f0fec72b433981de109c03d41bb9b4a06ec65a8d0b17ae0ce40878c53011e3ad46d684e701ee00b402689371b1e11f41e189ff088e20643fd8e371c661e5c2fb80691fba069412a8f5a9a1706ec65a8d4d1b6e10f449b8d8f1d6a36b423e80831cd2342c005840913fe208c40e87b1107646546d989ad21aa366c0078e4121de017275ac1bb1f6536e6041823f0c9535360dd8d4d1f6636b26a6c9371b1e11f40dd8cb523422f5c0418ed1126e363c005840913fe208c40e87b1107635348ca8db3029643547b1819a9a9b002c49b8d8f13fe206471981bb196a46845eb83c3021e314c02784e704ae458c0928db91d6a19e46a651a1926e363c0058409037632d41e1804d088e0ce407b811d021e36b462984e704e211f440c881f0ff639643eb4ed1926e363c00581bb196a157419c80f7023a36b423e8ed0a32f00b47de45758fd2218c2ba51958886157c23150db88864682830c02d216d3cee27085109e6f0f2c79d4ea3881608048308e5a837706ec6d24e75805a102c0dc41bb926e363c20491951b5a10ec79b855d0ace36cc27681bb18a6045c292847713fe208c3d881b9005a00bc5eb8d9b08ba055475141bb819a24dc6c7808f01f206ec23b8e7513fd06ee49b8d8f081246546d6843b1e6e159c6d98f8317ae03e4047804f019a13b42ae83c30a4a465c0dc87a70f5a0ecc3cb87a90f8a436c05391a3037601740128d0aa1b724dc6c7840907861f0440d80a707ae1e640dd90daa32f00ac01781591b353cde49b8d8f1e6e250c41c883b1d76102406691970095120607c8480a32f206c49b8d8f0bd60f5a0acc3c908b213b42bc84a308623b242a88523167a056473e4f37a32a36b421d843f088611042228db31b363cdc6dc5195926e3b4c6c7512d84a218d288bc0851dcd3b4620489ff103e207472c883b1da13b4e2b6840908fa033408387c99da61ec43e481e2a1b708dc68550b9819a40be07c90b89f6732d408e91969d6f461c3d34cad886e0f1c7864937801624dc3388db6969300ec4cb4b4784aa436a536c405195924de536902f126e366c0178435008e42ac1008d0b0a763eca536c9371b3640bc01787a7104a29b47ec8db894db40bc49b8d9b001611043d3882507d6171475d883b0bfe2d1c6d684630abe36cc22d8a6d0ca62f5c1359194968f17fc49b8d9b005e40bc00584410f4e20941f585c5222e32d421a8b49168e3adc5eb845f225a13c427786ff0916260a75bce3723563adc62991ad89e6044c7e551ab89da15f422d89f8a22f3aec41d87a7105e38dc22084351b3e36b488b8db90bfe46ac62991ad1c462f5a8d6cd9f1b5a0f1c22f8ba5225a36cc26f8567025214fc39d864ea3570f1c2798e43225a36cc22f90b717ad46a611f8e62a05f24dc2028d9a926f24dc6d6800b205e10fc22a8db30abe469c817845917ae00b422b8db908aa36cc41b8e371fee42dc6a6904d196940be005840d205d43be1258d4ca05f009c49b8dad001643bc21a83c716922d1c20783df08ee42048d48431205e137c6d981db8a1a110c72c81daa35324dc6d680f7020e465a877c43516922d1c2af8db3081e265c00790eea34f103423151998c0a086a4fec45113f924de2458435126e10d45a48b470b6216ac4bb91990015412621a9048a33319948cc5105886644127b8c4471ee2367a8d2c819104638dc3d880690506011a7dcc8230f623ee28d1c59d01ee014408b8c53009e023c3cb80a7034a0acc0dd81e11a15134e21d84d2821b03ac08650dda1ba0f5a8cbccb50673002c8cb8db70672197c12c8db8a32f10f411f9196a343159c231514d87fe45328cfc027091625e226ac4a309a946762238d9e9d6f018c6d98eb7233711440335199a0ce36e28cbcc870016465633f8d4ca1d3045c7678738a1871eec12b489989c243a242ec4051fb1211e09690c28caf21747bb42e981620ba4423849c86ef115422d85d286170ddc373830b11321b22328c657085219428c9c0891cd1464625285528c93192432684309fab098c7ea470b8dca1c2a8c7c6ab05d13ade5eb81371b65224e44986c886e33adc1b8518d8e4e14a28c5c3810775462617c82bea30f113453642a184aa0a828c2c7250c65460e3978632a303) (ReplayFast.packedGroup 6 0x35b464e81df19ea395c2d48821103e21c472c84b71ad2263c115841702121c1c6b58623083217e42888d6f0ade21243a28d70931f002c7dc859f818e30e225bcd6d19ea395c40f87c50b5212dc6b5859f1872031c00585a78456033415b81050b4e39322cfce5723e6206225bc43b08ba12dc61c8155143112de6b68cf51cae207c3e284b701f703ec06682b71e9d12de72b881f0f8a002c06680f9011e02a423b91fa83bf056464e898f1ad6077c44a8d6883bf35ac8b6800b0876009464e81df187213cc52e811700c203340828223096e149423b83d50b3e208c00088698f6206e225bc00b193a161443484b683bf45b400580fb004a12043e78ebb0f8620741eb859d0356077a4c7c159193a43644398d6890d30e646b8459f87aa39cc91e44e39cce188a0acc15919aa167c2714397872e33622cfccd51e0248a22a3c129247505660ac85470b3d185e30b87a88fbb1ea43e684808f471e8c3ce459f9c0e167c3ee8d2a905b031c63747dd83f6033402587a90f821f343f6848118de031c0058225056e04140e185a7800e029a2cfc0cd112a380421d916d00160e5408284e5241231ba25bc585077a12dc266898e89cb04a47b7848089c7439c6464159a46a05645798aef0a5e018c8908cd104e211f4410881f10e239640498c17018e002c11487070216144c28a841909ca138c33b86230aee169c2cf882c812709c440f8e590f8a2064719847d0202023c27390731fba02a4286851301260dd4380813d0aee1f744345121a47e482c8908c16a47f48a46468e570b52089c0fd88210fe6072c15b860b04ea429c005523d820a02a291dc0fb02ed48c691883d6a46b151c0ac4fff8bee3ffa8edc5f908961fea89cc5f908961ff2873ce570b52089c0fd882321ba1ec4873512181ae47f20acccd502b23804439c0cd04e211f408388729f7309c459ece731449056666a8579019a2cf470690d91a5607ec02587a90f4e1f04412815918de055489084950946425c6f3415999aa033421d80f9011e3ee4054802f08ee05646f350d9a41647f259ec57908762dac5b48b3d03721ea43e08f011a5607ec7dc8c6f02aa045c2698739091a121400f90c69f73033407c808f009202a415b847723f6002a59ec02b005e2cf46f34a5187061d52174c40b05d11e7e40e883b12851c7e12a86508beb1c4c38f90d885d319c433f921d0cfe328c7808cfb08be0f3c7dc8d630076082c1e08ff103fe1694410882323621fcc3cf87b11af6012c02384a300060fdc52881c70b8a17d433d82e89f732ca4595844123b6436c89c89431af635d42ae8571087613b46c1861b0e8a48d429184b10f1517362e883f68a8f03347dc8e5a82b313b422c803b0792128c2bc81590b9a257c890852305c20b3c3bd80d50a8d2cf621d8b3ca473108c79a51d3835a166a59ec3c91679077e06691d300960acc0fc81dea46f127c30d5233807648ca91ac43b09da186c24f871301764362919c4a307ed48c62ce8edf804a08dc76f522f8bee3cd259ecb3d174948b604e8796a4571cdc3c6508388be1b443698275210548a63308cd6a44f199c7064625809e1892912c56d1ae5488e3e180a6a443157c286521f8cfe48763328d80a4370b6c0af5219816e0b9290bc1ab1cf207640ee860d2029485600e81d8a427484c4478381071e1e3a909c38d06fe1e3a8f1c45923c548463a28848944b03f4066808f1449402e07c900aa40f139c90350a78876048411d90a6a41f105c063800aa41b001c055520b8876482608b8f1ca40f03f42865205802e10ec08b873900de016a8f6d1ed0b0a1c4c38f8ea109a5480e05b80950e71480621d9166a3e738cc24041f7835647ca0a7c14f00e607da8fec4ed087615e422e8025035608dc8b68f1d00ba47f489085572322127c71680991f4210b48ffc21900e2008a8fec237035601cc79a82190c1e0c6a8fdc579087613b40908524a3f3025407a51f7887647d608b84f30a5547ce1888235043144de066848101f2023c3e54f2790e2188a063c23b0622045489b80c71e4e01828f8c10708fa400a8f7c4f301e147b621d811723d7161406251d7809e475a8f4c381076d1f860848563082e1f847af51b3887646ca396c0c50a4a1cb44bb40c58a52031429351e78ade055e1cc817a806f00dc0ab48a58792104445251e5884210bc31951e38da61b5401d83f6a0e709c47ba82568a9f181483945478a8e153c26b51e18abe15ac67351df8da60fda83fc43920fd477621c862d085e148a8dcc41d2371476e22091d9805e177a8d8d1b121b5475e27487faa3ab07e402551d3819a06e400080a6a3a3139c2708c6ca39f1814130821ca39b0ac415680f29c2f159c2b88e16a397181431651c983563d6282ec4fd20b93d6610f8f590435471e0f0834f0c69471600e80eca34310e48d051c38c0a18d28e0c421085e18d28dfc4a10d4946f622e814b00fd46ee00a802103b140d634486990b7d3b2e7659034a2fb20ec8ca40c38daa030c172515185f60832845c605043e29dc84550cf8d7616fa864c3d71d7b3af48ca47e588a21f9209cc44d027142ee07c90ba9fbf03f48644f55885e3d52549c0fd219d1aae0278fde85d31aac1744a659cd22992139c4511525085621d821484df09cc1375139888244e21d9c4090765085e22a8216967b115459e46198832)) (q (ReplayFast.packedGroup 6 0xf3420f842d0c66433c318525b8f9a216429f52598f8a1fc254cc4130b4a2a6292bc3b50b12068a92ac6651929494e0099064965b1cbc596515f800e072238dc71b22bd385e2b68e16a4a315bc6ff4e898d223a22927c427083a3f0c77e8528a49b1ed43db881b1d76492e7f783d6a49302340794205890a11d2101c20504060b92818c25f2061221e093888714593896138881f1cb21f1423e9073011e3cac0928e25015144c62209130a48f025c07952458e4616248ee4e478622391a6c8c02d1032208c40e8e370f6220ec6c852439f7e3d62920c2330c6548fe124862f0e56424a91ec705195113562c084d4a47704a45c35235885e14aa916c45113c548ae2ce854ea453049c516522784be3532911c4390a9d487e0fc89b89b2342a42238a7100ce03242ae8d90968f00b44dc8447168e01a2905c25503f20a6a8a9c45309d204dc8a952098e8a06ea8edc12d1ecd1c7e2e2871e84cf099c13482e48c6f046431b51d79c721904296513d8dfa0d12890c2631df144662bf861aa1cf1d1478b50d99f5605b45384f1784c63c5a811cfd519993ffe40d907a816f02dc06a46878d0e1a44368922a9fa3209489a4fb9855a0abc1104fb1810e09848de4faf82863f127d2c4510ff53e660d2822f1db13dd640f87c501593dbe81182708953260425483f69e7719c40054f29811e1e5a4f1c02d13c53c46116821e9e0b16747e84edd8d9e1b443c9474788ae1e543c886dd0e8e26041f8911907e53b1e4c086d69d43115c24684851eca195432987410b9e1a92733d05d01e936860928fc49b2304940ce42a183f20a826c3c48d1d412cb627981190a512bce1108f051f492bbe2b18f3a89d713ac805487b83d63b1a089c11323dd21e623e84e122891bde0f481a68caf48b402246198892475a29bc2010fe90ce61ce817c863715fc6c8420983ea17620efc819104620943d8818190f60faa0acc5dd0f4e20941f5414989ce21e20a2c0251b0d037e85180aa8073102c01c409386723ca201cc03902b2020c0ef80df01260514007833900f630e422f8148828b024c0ef815900723ca461c81450291024e0ac808301be21f40ef803902ce0f0c0318181001e009486a807900f610fc22f865704122cb40499073143209c429a8819104a475c2fc91351bd108260418587023a066c33080d301a22db45b78fae8303013c0ac808301be21f40ef80391de605140c08b2d09ce08246d0800b02061c1c3308d2d1cae207c72c847d0a2508261e18cf51ade357472b91db103106060a280d7009e056404181df0072059c0318d870016060427381030e0e06ac11b805d0dee108c04990731432082410f8f590a6e186482386f114f9060677986731ad105160ac808301be117c78840df83be05640418039027e037c61c8145001e198476a8c70828b04fc0a281498cc231c20a2c13f15ae2b640a281490106117c6fa90f90cee31cc13a860b1daa36842c58edd1b3a00640d1822103020c6a104c3c304e2042c7d8918081bf049483980df004a05640a5812503be020c01c8af30cae2bbc2c382088caf0f0c32b42098c96088c08e86611c1234b4274820895e7003c579815881bf056409281df00723bcc06f90731659195e6b58cf51ade113c32b4b2d9ad22bbe3308e0281bf077c0ac80391cce09d4779814b1bfe020c22f807d00323bcc274808f1e02368477c8d2700160c2472b80ff1eea037a0efc159010600e45b48b6b1ede003c19c8c6f15de049403c807b08be38345968e010b0e04740ef819a95df00e40ac8f6f067231bc041800f21aa381c27480251a5641cc700864b0b0e047411182098412023c07f82b701b62bbc3e780c924453dbe01c81591ede3e647dc4ff99ffe3f72596c08310fa379c86a8b2d1c0d3ee601c92271ad93e667948c6f1de6380413a808310fa379c8de807f1c0e117c7068b2d943241cc138853516593dbe01c81591de638047948c6f1ccf04948394b2f9032396a078c9ed0622044421780f0965b3fe484b49d38402274a01cc40700712126795913d04ad00e601c81588caf013c27485f9109100e604182791ede3ee401c800f004a0ce486a8b2d165e157c32f8c4119fa195c72b4b2f965e10642fc8c411aee33f43258587023a395c04782230476207c6a587c5056e03fc7cc8aee965f2cb4221865f0786310467e91d71032395a596c65f1af900e67dc8f6f04f2020c7948ef30072110c6d08b2d0cbe13842af8443078631046a5804f0e0e040c288884b109e1fec40e861307ad2cb66d083c31aee30ec2fc91d71032395c1eb8cf70b3a08dc0d58edf00ba078417a8423057e1a247ac40399f723dbc13c80830cbe2cb45978d7d08ba052c86a8037237a00e47d780d31cce19d46c24fb98cf23dbe13c921e9e9f157c50cc2710caf21447954339801e0044041813f021e0ce213cc08314322bcc01d80191e52020c6fa827908be09d432b4f2b89ce11f4080850c9ccf162c7954d87849a361a37bc08300ba10746d08f290296160486a801900ba10842118557043e1bdc7ac46579b423be471686569c9b1b54368855495e7020c76a4aef81fe023c0cd81a3024a0e4406d87d30f9e202c3e1834501561bf423b85269433003c76a498f810609d48de4849a302395a25bc70702061442174d15d2329077e06980d11f5d056620582e902b2) (q (ReplayFast.packedGroup 6 0x2b4e0448044959b02247374abd92ae018c541c027078e0b5c8bc4a6f855a0ac453749bf92ae00b422382ad14ee25ac541825500d21edc75d8acd0cfe2bfa4abcad312ae19fc55e495792fe011416b82cb05562ca44df8b09040e07ec0418e6f12ae046c15b8b40937f009c11b82d705960abc15589be95a726a45694ad596f615ac5ba4ad392d62b1a1b1c3ad06c52b460a180f4959b00b454ec40d1ca92a0e3028fb894df04440764a2d856e2882505c2af055a2cfa500c2af055a3be45bc47578eae1e2a4fdc81b07a910562b68d9b08fa105489d49f7855e0ab48a049eb847e00e24dfc20f03b126c602e84231f41023608a808c93570b5c16a82af055a086410f860b04f5263620181b892ff0abc156914292cb022c7d146af804e09444bf40458cfe011230ac6a10d1e0abc1558243004a36dc2dc81e0808b01143578965131a18524c4c3c7004e3b6a30ac6150ce22b1a320c255043118564c484470c2a00b471b82af055a0ac40338069024a095479280f48c2b185432089ab131238dc22382af055a00b403482550246091c10c49ab811a2b6c4d58ed315a526ae56d8ae10d3a1a3c15682ab1cde156412382950e6e2b44383810913ee27c418f8a0093131e9c4c4499d881a46724c4c02d081a06e2385ce6f048e048a320c61505aa0b6419a815b0c821e9c19a802d019a06e44ad83f9233e2b4a320c335088e38dc4128fab025a2b7c276802d00d215e47e28ad508060fac4fc864108b62b9230ac70b024e111c026898901f2023c4ce856d09ce3f7c51680050fa238cc20d884b0c292676223899d1c6e442a4cec7a7005a03347c18f9712b60fe423b897916a5185630a85109337111c0938fab0f6a3c64016804d0ada03f42738fdf0a22002430a87fc8e170b5416c80d702b61c2c4c4cf831f2e0fe4204847712f22d62385c9ab024e1c2c07c812705960b6406a82ad0556262402a89b1019a26744cc8327133526c615790270cbe2d124c4c0cd131126ae15782ad05563424090824706c60a4410c49a7855e0ab4890498d92d60112046c2d505b20ab415880ed011a47324bfc2af055616d40f049758f6226e24b9c7071c412596022896512d70abc1568233228125963388af892c31c1c4bf49398872419a385c2cb05b2035406689388d5f26a402240b984d6117c2ff8652808b1abc59280b90aba2ba415782b1019a01141fc840308122c5458983c9004e467c0118b21005600ec083812f157901163858b13078e033415782b1004e008c01580450f521e9c75d87cd1c6e20ec24090b7232a2b3455e920516411c2e221889512862c8441c87cd09022b3419ac11706691abe57486af16421c2c58a893f8882100c0178c468e171c2c01d8abd15d202e42ae893d819a24ee206894c8e172ba43578b211da6265c58946af8af202e20b9c6af0e1502e60b982d5059624fc1db8ae905b20ab405c897512e605d406a893c817305cc16a82cb127e0edc5868ae905b20aac05c896b12ca05d406a893a81730c9c05c831f046e258249fc17315d20b2c16c893f02420cd456680d501f242b249fcae9164215b40b98ae905960b6406a80cd127d05ce57482cb055e0b6415682b102e62c842b6808b01aa041c76980cd1626264c45d802700aa47fa194c2531d990c8e0478fde82e705cc5748323164a159c0908335159a03e4194433589e64732194cb2515d20b5416c8acd02be04a44df432382e62ba427686a10d1e04848b6843b0a52473478f8aff0e4e1cbc5668b1316662ca42e080f90ae216a4505417395d20b2c16c82ab161a0c8c2b8856d16662c84194817302ea0cd418f832101aa263402a89a6866b2c3415682ab066a26ac16582d901a90cd619b833505960b64156872301aa26c2194cae9064615b45908567164a13b42b88b33161a0b5416583b7055a0aac1948a81066a10e43918529153e0cfc4f5432995d20c8c2b38b250ada2c842b88b33161a0b5416583b705560ca44fd8b29020a27a402a811714c608ac57f91fd011527ee27682d505960edc15584390e4614a4546832f13eb0154531432995d20c8c2b68b210ae22ccc58682d505960edc15682ab06520c9c19583350e4628044f5c05500ad0cd63388b2886472c3416a82cb076e0ab415589fb055a0aac1918a83066a0ccc4fa805514dd0c8e155831f06460c84533805513d527ee5448a9d06520c9c4fd805514e911fe23f804a8a2b042428a47cb8f96095a2cbc5970ba949e670285631c1504661178118840b1284102527788621ca484a527588ee25e2938cf7507a9081604b8204a057196c3329271221a40ac66a4bcd89f205545e65273812e42c26a1c4351a85477639191dca21f1614391843923ba443c3164b2d88722cb2938d26324df19948868c8ca4db10d42a74dad89161614391849b23ba13bc6d6462f8e4618ba42ec02f10b9496e094848109d2496a935c60520f149a615b89eaa4cf1174875439b887a0e6a932c04f019a0adc0478049036e0036006926094db00bc2258a6ca4c707fc3fa4fe1805e3f82754c405005e07fc7548fd89c8f042c28ac7070a29169e72b881f0f8a16a42d3411989e6046472348978d7e0b0a1c9c393112d473e11991ce90bf1f5442f5085885210748425261820a0adc05341c9856e072292fc40707fa379a01bc45d006d49761309064a19f) (ReplayFast.packedGroup 6 0x365c01784030882311c1358d8b086e365c5a18b411b5236bc245855d0ace15c45e881bb1b1e44346da8d950763127c2fa426b8cca09aa150c4ed225509ae62990cd1962022420483cf1b6a0ec47f98d0705422f4c13585a51f910a866da83b10d2600b4223855d18a64334658808908122064411881b1c6e1ec47de82a1023a0ed46d38da88d2710248668cb118a636d41d88ff30826341a1d8cc53219a32c40448843189e10241e783b1107220dc40d8e3713fe0f5c23b859d21d21a4c1358bd3204a1aa40928bd11dfe46ba135c26b15a50ec68668cb118a609f4204894314e2110c1d88bd313662f42874d0cd1962210c62784090b0e28646d450cd98a6210c62790e9219a049c81250e99086313c629855d0ace15c42b690e89087314c20492311962210c2ae856d1b52134c23b80cd23360f546cb88230f623692421d27d246232c46298409108602145e9927b14e149f69188cb1081203dc08b84151b51210e9188cb1081249f453890db17a6210c5e8527da46232c4629840910763aec0dc919b005e365a93dc83b1d7610247cf523198a610241e180890126043c5e9886b009a111c0168d07246215742318839106e20ec40d8ebb13fe0f5c32bc047036e195a918c09317a600b4223810f18a602242048fbd103627fc23b84d308fa36a28d7c2711b514096223802d204a250a8cdc0cd1da636a427989a917a6111c4f1894d024a04b42ae8fc517a143a65e890e91b2e128c3328d94a1d30fec7c190cd93522f4a7f9c0251f2202246d4886b0ad603dc0dd810f076a38946274fd18a6a2f42756c0350e8a116c32a864f04aa17147564f3b8e8a186c22d8ff298a7314c6a44db18a6a3f426d7c00b005e46ba6a3c451009a38dc3fd8005216d3136240856701f203348664b5390722d4c41b4bd19b6231345e880851a8d369e2b581ba962706b42e78b12995f0de417781e501963992626cd47005a002c2238f3b1b5e36c41258089233632bc06681b91f06278c75d8c4d024a20ec6cf90e91b4d351e6298d46a44310ec08e8f1ca3fb021401c51d983f626e28d7c0cd0bd93b9e0fc881b246132ae773803b19553f8e75d881d1fc626e26d8cc531a8e47641cd801323fa46bc6d851ff81d2087a8fec24b1db1476600586711b5d47362b6894c80ff117c03f42a1888e00b403482a11371466e206800aa2f308fc302805d0862004c086821ea2af490c31a45ed8882100c2f651498d3e16ea0e2c22703893ede7158fb712b1450e3278e9914b545061ce81ba9dab121c1ef4a65a14a043c532407f9daa182c13a8019003610c403f810d1df1368e2298da2a25311047b1c3ff23b108be1178f62a24317e43f2511d86fe0e2c0d050e7871609ea856c107025d426609689e29c6304dc12b8e311ecd406601f85968c8f191c0fa8596a01b08ec2ac4fe781063e2a7dcc1170496009c0304f798e4642627b4c7231ed13d6e25084fe9e8716744c14879821621e27a0c9830ab218ac2954f25847e3412423c0cd108d388611f91e49b6f173c7eb4d098b22405a5ebc3c7001e40625bdc45b0ca52de627c83c917ad2dde12983ec96eb13e40a1810f01de2d66008906a96a71f3471b88868c1b181430685ba968b050c7c44b29932e003c8824b2588b6439a590c05d00263d6258ac4f509ee10bc22d87451a0a18c4327871d20192aae7bc8afe93e7094c3928d0493cf275c02a895c8b33045485f41f183e216642eb426f9fce188a060c0c104de27cc4f3832113d127ce199832713e52a9658a8aab154a1da455a4aab8ece1de45554b158eee1dd43b08aa8962718042cd446d898a455a071c0bd01c611b2584cfd308252bfe1e384331749151603e838b00f515062a28541086111c621c87231a090ce62b78338817f0224684409988e202fc04c4af9804a44a2574c1171f252b962c2918c95c300b48cd4ad587060df437d49578ce202721b2c03b08b20fca04ec957013a0d9433f8ad4958f0b5c165820f158d2b7e08d8f1295ab25ac5894365813a25ac1b24ad39b3a1042568c10f214928ce27c82ad05622b42350c45b1e810d96156809d12ae29dc16582d7040e0114350868f055a0aac33f867b0b7e2bfc59985a503fe28cc15b8b0d0e4a0ebc1298364958f0abc155802504a2076255ec11b1461280615782b1079244724dfc5ff08722e9204ec9bf165202744d48ac686c70ab4155824706c5027602289bf165202244ab8b59088e00b404e88191046207471b87b11076019c4ad8943024a03242ae81a103360ed408e8ad4813b00b422389bf1652011404486151612255c5ac840913fe0f5c23b809d00ce04945008ae1026e2ddc55e811d04e22dd255ec27116ea10ec7ad4a01855a0ac408780ec813b00b4026840907861edc75d895b137206dc04e879a937f255c5ac8409055e0aac13e8039158e111c0168a0100d21ed43db881b1d760f5c4dc859d03f207ec7a18b0892af26fc55e8b7512ae2b4c5948a01088e018c01382d705b200b403487b51e321f043e68989086e010420783df08ee2b7c07b810b00c208ec5a04adf808a0ab41588adf15ca2b8407691cd0286137c9108b7695cb011404784e704ae3f7405480ab0a26143409280c9065615742b58b41033a0ebc5bd4adf821e046c57091491681280612a825b14012b4e5699000957b2af456dc0272209)))) (q (q (ReplayFast.packedGroup 6 0x143229ec441088e110c6b38bc7025635fa1bbc85f0aea044c6ad8377010639ba1bbc53d1afe217c621810109ce013c6b885010e1e044c6ad83c716662cdc5e388431ace100c21b89791c56123c2438377140e17246c2845b1eca1f6c2184377878a0f1c5998b370b8a164480b8a8109ee17dc1bb84308a7b310c6b8853d178e38c44218d668a7b35c442f8c4302021c3c29e8d67080615d404189488a7b157c387857512d2125429e485f988635c4387857512c2359c4218bc7025625a46bf84950886157c29ec53d024a020c43e453d84ae217c29e48438e1e00b422390c30aea044c6ad8b33166e049409b8d7f0b021b5c7e28f7d001e210a4b0cc431ae21c3c2ba840312ea2f1c7188d7f0b0228542ba81131ab625e408d848f0376258483889e092c306ec2808d830e6a258250acc431ae22f1c7188d7f088200bc20183c5011e0404273870f0aea044c6ad805502fe25e408d84770376285424a894b104e3c643e087cd228d28566218ec917a525d62ba80831ae2100c38785750226356c4bc811b12ea123c0dd89e199fe0b0c15b89668e1f044c6ad843707f215d42078d711ace1c3c6bc86651b0a1f6c4f0845b1afe465441d8ebb215633fc22f8bc71c62310c0878f1c93c3044c6568d5a8fb735c43328d850226356c21b8575078e109c2178a150fb62f1c5a18cff20923c4c12885b5023618d437689e0968700bc75b8e548fb735c43328d850226356c21b857501062af403f470f8226356c6b8857516662cdc2c3848b023a260c7e18b430e1d15d63ed8574994f19946c247db9ae239740898d5b1cde009c65387db14ba048462181131ab610dc01383c709160f8c6268d7f15fe26fc6c786091ec11f6e6b887db1af139762ba81131ab639746bc84330116117c6b883c716662cdc013848b07c619c46c185ff0b5616c481d4e5d9ae21f6e65387db0ada044c6ad80cd081e359c4adc02f0bd91f6e6b88ca70ada041c0898d5b019a25e423b840d0f911c3e3388d828aeb36143328d7083cf3d9457f413b885e461a089cd710e1e2f1c09d8d790812079c621811307aa11dc269855d0b0e15e48128ca7025a35fa089c13b1af2079c621811709e61c3c5e3802d0812111c21d88191046207471b87b11076019c0dc895b14e2049465380c90aba044c7c4819d225614a4378834b00221234835873083cf1c3c5e3802d0812111c026813b07862cd4598808f1f0639744ff87db1032207406580cf1c6e1e5c41d86a900ce07bc538813503ce15d272ec4090e1e2f1c7c18ca7011e111c09d8d7908ee0a846bf81370d52278c3da80a10f9a1cfa3edc40907aa3f4c4ad470f8e1e329c09d8d791b7200e2387c13b1af20f0c5998b37019a10ec6b8803908121c3c621804f01f2023c6268d7f09da15e422e87db024206ec4018d67005e36941d987a90b3a49943e0879919fe36cc0d28251004a3d42401c3c920ce128c218860322451f6e22e8f3c83a30bd40e88e9e8f3f101c44a413b827635fc23e8d710886157c3cf89fe83c7042c0f1413b9ae2102409d479d881621ca09dc13b0202042c62181e3818e06ea09dc52f02763b4c653827110461ec440f87c508fa078c06485810f3a43d4621479d84e2207c72c87c5103238cc23e84e7011e41cc7ed851301560494195819b023606ea09dced3194e09c441187b1103e39643e288191c6638dc23e8b351662020c5e389b9005a42a422381ef00ce032c177837903ca1e743f488030fb604ec2738101011e3f6c28980ab06560e9271fc48d1b1d38f630291c89b6b007407a49759cd200e47d18d5a8e1f25d467f81ff0e1d25d620589751e2628524bac117021e35e44398ca68e1f102c6da870f12ea38f4411881d0f6220ec72e89b91ace2f1c1e480831ae2329c33290db1b0a42bc6bf4e3d88260f5467f8f13022e11f46bc49758816360c8fe8e5b178e25d44114db5887a28566c186711ae11c3e3878a1519fd1c3e205870f00be08ec11181bb15330adc54c470f81ee045c08a810f1af206ec653847d056e0334938470d8d82124c34f8e6c8d071c34341870e95033c541f543a586ea3a021d1c3a5058a0e8a197c33f065e2a02579c31915e52a16190833b06662a126d7d0b71c6e20dc1fc90da9083436c42090b69b5310f48bc4da7878a00bc20191b49b2b39a46ca8f129b2f009c11f906b1cc6365608e808a9b1707ec71f4c4d825231326a4c43d1f71341e21c8f7882e70cac0b94cb1878e433a30cc3c50c31314e2b691e0842b006c10a42a18afa0a82589c5ad16250d8e08d83628c2b39a430a4c4f887a27ca102c4fb04091bde0d58f108b1f163c37b4c47801e4812117c60b045d2bc60228af096d302745b44bd3820238f24dbc04f136d2d0e1e3905e8bbf102c2ef4573885e15ca135c26b00152d0637984309327033485648b9805a40ca45bc08f02024272349cf7d007e17d62c89043202e13dc24c426b8d2632c42fa826b1b160f1c5a18b41081e311c5e98459025625a41b28bd10886159c6278da909c210dc71589790b2211dc25984ad202e041c0669003132622dc45c884b02461fec27e90d0989f17d41358adb1b15311e206802d088e1a4c65885f504d6362c6278c471b51313e5948bd1019a4262569c40d2329210e21084f707be34241f045f58bea32c4349c26b1b1619fc8028d488beb) (ReplayFast.packedGroup 6 0x14ec64b80e31a7e39bc0878c33011e013c01b8bd11f16351427080f7161e2c2c221855f1b2225e423b850d0f92212c4278bb71c66209441787c31fb6095c85080a906ea04cc6a080cf078a00bc1f586190f3607a437487a281c7038c6a2800b081209c401b8bd101c6351400584091d79038e005803717a2038c5db84510a76325c3498ef1004a33bc08e84090b0e465c40d83d51cae11dc59a826a81c714ec64b869313d6192a01bc00b006e2edc223802d0a76325c2c080e31a7e0a0c2048d41166635144338125249a019a071c0e31a82265c01f840f1efa2c44586843712f238ac243848f0be9038e29d8c970b02002c3498403039e0c146a286651a9639bc0878d9112f202644bd80e30ad648242aa41cf83e60f1c005869316222c343328d4b08b6009c7318d91004625e47158595091e073c29e85ba860b14ec64b86931f1507ce007800b08060f1c3498b11161a10dc7318d9107be0f8424784871f6e19940ff8d4b19de116c7a640378a76325c2c086930a76325c4d68d41050634fc5888b0d1b2243548de81f308ba00dc0a589ad060a083c76590e3223a0e342ec8555097a0752182ce61060a200e0ea8e8f13450c1617f830503411f26273873f0abe402229dc8031a8214ec1418d3e8a77200c3e48d45086614ec3e4919f1a89200e3e48d4510062b6c69f4859881e25e2401c7c91a8a002c42c8bb7100600e242cc7c91a8a002c20480cd1892278c4a68f83024a04b42ae8c3303c62f423e4c00b0f923b4c69f47c98d2639bc07b856d019a10343e48d9124e9190e09684e1088e15b43da88590c8601aa6c2c107222932a63808ca88d27002c3498d3f08123a047364b3b8a92193a349ce5d167635145888b0d086e25e471586c100161a4c6a084030ce209ac2da8cef0cca42ac6a58ebb107646545e8848708b61c3a349c00b1cba25e423b840d0d262edc0418c971b0a2cec6a2919510723c6408390028d27002c2068b3b1a8a39744bc8477086e00b43498bd10abe13848ca883910763c6475d850d153a03dc74f46939cba38ac4bc86c1086e2c4458686d7090e1a4a74fcf1d19dd39761fc8b3b1a8a364469f800b1cba3a0659d8d4501062cce5db8447005a11f45994e6d9676351472ec873192d39462d281ff21b9364621b840f0a752cee6c88d3f004e2cec21d83e50a7636448cf8d3e9c4b13b408e8fca9b37009c7e04d91801610246cd8c9701062edc01685871b220a842698bd1186649343544d919b36325c2c38083176e00b4026811d05063504005840918920f0c5888b0d08ee27fc40c881d1b2238dc41d818503de019c4a1825510ce2f4429885650ff606ec31e8ea11a95366e1418d410016059c04591fd100711641e4840908762c44586880317a2436c41c881b13fe11dc65a8c3309e6045c10292770a5536160958bd0989311142208443088e352c6a08bd1176e0f244df8038967744146a04b35881200b44208c970872446c6198137204a2cd46244987824a2b82309c04d1c6e1fec03384df22c117b6096922c850717b4005844107fe3614231855d130e002c22083ff005e0f141418bd10aca06ec3098819104620943d88b3a8c270f541eb84770b3a134c9228c3304d600e430987e5176d3616894800a989315940dd4987801611046a283ff005e456c62445df805e177c8ca45ed992e002c22083ff005e366c0668d450bda0a0c2b38bd08507002c1ff802f0af20a0c1ea84770542134c64b8c33019a3e0c2f68bb70ae200e44c381ba850713b422083ff005e0f1440c8823103a1ec441d81b9192e3c3c5db89b913f2116c1414d838c0a08e453b81ab0c6218cc2d985ad24861bc479b86a509f610c26bfc43b0496459c6bcc013204d35c60968da29acf111c40c881d1c6e209441d8f67129614d42314d5b9d1a194267fc2631f3926c611b89b0995b1bcc3a74803887a11541e4857909da200c218849b0c021214246907e97af11544cb840f17ae00fc2cb8f7c994f457c0554c43856e072a5e3c1eb04f52d4e390832d0d4a1b140f04b4388be394259bc1011c492cd608e85890e46149a599c3c3081227fc40c8823103a1ec441d8047232a118c5e8856b03760a0c599867104d52cce3a2845b13fe206471b85ff0caa09540349033176d0a0e231855d104a38dc599804d00d2019c14181251a96475c31e8d410ff6137c7e24b33976e19b45ea4b318cca3562569c42322252a066428f13194528f6302821c942b1be47ac4a0783fe080467b49e189ce013c53649758d1228f2436c69f0d3213fa137cf1910da09ba4b0c3cf12c2324c2d28cbe92c316842d18c88840f0b6c166820690bf04dc0c54843805a3a8a387c3c71f8e434a313cfc71541163e2238b53233915d62b68f87233914f67e3862720f10dde2ff845b20f1044e3058afe8137026c6bc870f0226467c6ad41e389f23f1204dc70f0aea044c6ad8b35166235c429e837703c6359c1e28403005e210c6bf84e10abe25e40498477178e01344a68a71019e032c41c883710763c6471b88251d7614340348ae107d626e404d837903ca1e5c3fc90ab0b1d210e3878d710a7a0ddc38781131ab60f1c5998b37086e25e42478487218e329a0f1c70f1ae214f41bb857503c635fc3edc58109f23eba0f1cd710e1e14f41bb81131ab613842af897908ee2b4c41c8f1903c6)) (q (ReplayFast.packedGroup 6 0x3dd622d864e9ea3361c8584f4d93ee25da78ac66316b53c4622c84109e1f06fc2084f0b9caa10d41f04f0988fa102c89d472d86021cb2448c76f11213bfe0c98f2e849b09342ac47378de21cda77ec6b50b712cce5998ca29df319fc01b435986b20582549c78715252246281868282e722440b94a4d8a42170a1c3c0e5070e29321abc2f306ae0eda778c48b0a4d20ce4c083f6893b1adc54942c98d9a0b24419849c9dc7415c0404ecb814a02844574ea3803a3be2448c891110a463a750c2f306ae0ee232aceb923d107d632781f50ca93a7e21a8f8e955b290c2f28aac9d371e342608790950710d41ef464383e2175c1e680228c771384223804d0ada190c8ac863d0c7601ac8bd853e8cf3348461786791a651cb60f58a828e3716248c640c5818a1cb4242871a9d2718148c14e818daa1b4c1f74e6d8ce230fa730c67118b90b3616882cd02c516ee39785ba9cab3f1c1bb4ba1846e06ac80d4ab98cf62e82471c8e3172d28d672a863291c719fc5c888e3146a08cc6584a3580422e74813865f173d0dd672a825306e9238e11b88e315722e741e38b9307922e541e685b90d8646ec0fc8a3495732ae45d0867b172d2ae620f8abb15721c746828b9f0cca2e5a471c8e304a23982471ce6d173a08dc4714e6d844639845ce8671172d398620f842d0c61238e1e38b930b42238a38ec7110e3a3cda72ec76b11fd395638c872b1e6d142e27087010a15394e20490f084db06bc13691989ca3081c7844c178812305c822410d847e181422f82752332087400c80210102043460942bf847e10f43028635004a3c4c53b81ab1dbe0d5415f4d9183f62ada6a5c0831579351604784e708fa09c440c881f1c661f1472c91469a8311042018d9e9a7f0454123855899df18144f68544995b1bb477e4c9785b60b341074c49887601821a8c35123852d1e41187b1103238dc5a34c3388fa0f0c286884b109e1fec40e85f72072119a610cf190ffa449c2884c1f84963b324e1c1f11385307640c827083b7157c27081da907b396441e91948277116c40c813b169d211e2b18846983708cc8428e52844f089c01b4c1984861d8a60bc02d088e10248d24c15a48618ca609c605087a10c2372c7830ea10c36372830c982304dc35484e9236d2ede8b486a896fb2acc5b6c6a9026e13a48074b4f87f6206440e89f9107615748984b39843608740d88313202d2cd68108fdc966719fc66a42f59112212a15fc1e105ea1afc15f4b1b881200b47f187b703dd1516302843514ee06ac2da8029238d057e2a2815e961f40444dc4ab39566305a586c23f1445174601f85d107e52c2e12a8b01847e4662559cab30cfe304a55bc02d13721ecc59c4ab395662adc3328c169567305c2068c170cca304460b8c1f13522df40168b0118322c3460e85ff1caa1e9c75d867b1c6e20ec61081ef232a09545594b0196163054013843722022c0460f8c1700aa2c3460e84710cf63082586c671182d2c065808b0b982e2c2c5878b0d18212c3e60b89a916fa00b458d81ef04aa2c3a58dcc1713522df40168b1188124932587cb0f0496305c2049199034a3942587c24b087a305c204860513522df40168b0d18223f8c3db81ef04aa466451e854f0c66004c2ce910107ae2934411837d0f62487c14d4b0d8c0a092c21e8f1d14ee39ec12f8a4d0c652c2e3388c1c9603400460a4ab79faa307a55ac02f1d6e011a559c6a118352ac60268fa4955f0df43c4834b07752a4e17f8ea695070e2c90c4a4f89ee15421b0c3611d250be635c918885831ae417c82c0949b0d5486f4a3b995a3a743194a19810a0842244cf13087616d482484890a4244b24b9c4771e8525ae0908a3092af0044077483592ae2d3a122c62d048a16fa34ec08f152518562fc8453106912fe4ab8b6c855f0abc4f543638afe3b8a157c9a712ae2db44b5865b16d1086626284bf0f2902364ab89a91506009c15782ad055628041b1896b0462400410c8ac115e20a441478f0b160602340548ad6811b2da434e868f055a0aac19a808d0e6e286400540a99f0602a47cb43638d3a1a3c1558089209a0d8c738861516d21cdc5b0800b12e62c0a30ac0890c2927ae58089ea943308ac02b47738112398a3b6c09d16b91d8e0428e628ebf28ec3b1875f0eda1dcc55a4a0b92ae2b5a4f5c09d163526ae50589aa93af046c737470f8b621c3a4e8c02d07650c166508305193d0f6673983d8939f0f2c1e3841f0a52124a306c60d043926c637d8f368b7716ec768437f86fe0a441df49ad87061d4a462c3830f060efa424c46708fa3dd23e4ce370f7d1e8e01280588dd3041c74d45098ce235d2283c0391aad141628285090a0e140c4e74505949e295428289d68a1314244e84693826e212233cc3fd14310dd620f842d0c690c361ba830c8c97231401143058ac6157c64e41f3860a07ca30cc025136117d6085800a8a1329342848a548bdf107421085568bd309740d78fe50441173601f84570b9916ee21192348a7b1b3c368878a8a770f1c2dc40ed870203b40ad43058bba17a42f38ab285ef0bdc06a41cf8b3a179c0e742838cc619ec70441f383e6178c2f78ab683e72ac42f08aae81db492407641e9804208820e7c8db0bd6249a099c0e31ab2197c6a840e38cf219846e6407383d601cc87340a987f249d201bc00b0d26) (q (ReplayFast.packedGroup 6 0xeb407683c70042007c1e48e2d1d1a0e241318b4520ca1d8420888d68ee31dbc49147618ec21c1438183ff1bdd1d86204800a8ebb063c45146fb8df61dac0f946fb83e61b7c47f875d11b50d1e0f983470df51d760cc88a88e7710b421582df06fa26c237dc7610eba24ca1a3c73b03e61dc437d84c10eee0aac46e88ef099e028c45e42ab85560d1a46ec75d03e51dde3ae89148df71d743b3891e868f1b3c216842b0d723cdc37d834705f11dc636f890103e51b7e3bb892507921dc436f8e9111ba17944974771924a03b40f989290ee2132c48783d109822452495c91112560f4448b4b3d878e0f244da491b87a2246a052c8ed014a244a45acecb11d6027c45a49018eba24023adc6b30eb61d923b8c7710ef2247a56ac2c1217e0be24e9c23b1c5906560ca88a2915722ac0f94931879a0f1c80a434b804200541a581e08eef1ddc0f946b78d6e124a2e0c3cd078e1ad42e0453b879a14ea492c77103e5247621586b7139d22760108ed880c3107c00a805b052a0182076c1f301da0f1c47e41cf839e227247ec66f0cf6372a471c347043d229649685e7124903b60f980ed078e19f433d8d508ecb1b443758f368db70f1c1e48410848b1ad42df40ed84fa0abc20f81f3048a08cc65886db01da10946c146db878e3c521a5c6df03b109161a58425085a26ec20f83cd078e0f2443b875b0eca0b3c18186db0bae3cdc452864f0dd60912452c41f079a0f1c1e591bb0b7e424a3b2c42d083e3a2c75386b50c591d6e165868f1d4d1726486835f8be223521a5c3c901da09f41578425085a26ec1af85c906963de22e4c41f0a9d0d7e0f9842d083e18cc455829511490d2e216841f079a109482c86eb1d2d03b60f9842d078e109447180ed13762d6a076c3c707922d3436886cf05c61b4c2158425003e172449689310eb61d9439e892f11fa2d5c1d6834b06be3bbc81580ec91c709f41578a3491bf10b421582ff15aa0eea46dc8db123a1dac48f48db8ede1dd449948d7920e1dbc48748ab8eee397448047778eee1dc449948a591521dac455486993a60f5a1bacf2b205e05b412b434f8bc2179446d41f3869e07cc66c88a511ae026c1ba8055047606ec1de8395020a230a1bac3c903e637ac4348375114a47f45fd8035089a0d3c66c841f002a018446f83ed022a38141918c7291bf235c04d81f306ea383c1a78cd903760ef41ca822911bd235e0f9886906ea22948fe8bfb1c1e0f246f5842d004200542058231043609541478e390f6a206c72b83d71e0a34ba1bac1f311ae092c1ba8b7116e610b420f83cd0042109431886330d763ed47df873291af08fc04d81f316e22dcc1a78cd9083e10941ba81bb077a0e5446f82251fe50dd620f801500c207cc5b88b73069e33644348b77022a0dd47028c730b3a227e59e8466913b235c2f8892690d307cc1e38dce83e70d3c1e38015079219fc04d81f30736092c04288691b8a330c5f284031f0603346309201239a375a434c67f013600540f9839b010a092c1e4840b113a238c5f8802f113e21a441148e38cfe026c0f9824b002a0e6c042889d0816111c44f88191046207471b87b110763eac854816d1285227e33f809b03e6092c205842d083e411244ec40b069e107c471889d07ae167413f866519d922761a783c9199e10ac2128d67169e339a0f9c67f0136107c1e383c91f1a227444f8af903e637145f2840318f6045c7c18c6098f7100c5f28dd7181f3504601c83b13373aec7cf41f3933619fc04d889f048622747c681f30ce230320f9c3c9079a0f1c0108015180616740f081dd05f23aac20881f2980703344e8499b8cfe026c20f889f15f203dc44e8f8d078e45b42cc899b081610546018f8318f5227e33f809b113a3e3420f83c70042005444f824707da018407b81151336102c81384151c36197c70e499b9bbe2f946eb899b18c1227e33f809b078e008444f8ddf204e197c6f0489f913e19fc04d8fe30376227421680210436409c12a8d3b04562c6c606489f879219fc04d889f08163f8c44e8f8d085a008410d902704aa0a4446f8d3b181e30340b2816b02ea4092607c65f1cae37f48bb8c0e9a7734ec32f8d3c9fc719fc118809a913f19fc7f2489d883e005400d8425010a01f402e8211051a084c12388a3113e06ec192831f1156225c44e4f8d869e33ac1a7867f01360084813865f19d92ad620f801500ba0d6c02d434f956a102c804809b078e0f242088f8d069e082c7f181fd11a93e36804809b0cfe3e321a7c8a504a23c4c470810f023606340dd88f706420cec19988f3121e0d3c474500981122292801c00703853f1e7e38dea9fc719fc6974fc9805e41d27e3c67f01352ad61e38ab51f92026a55ac3c71b9e22940438be51f8e34641e483c71b8a100c21684250cca07fc55a8de09f8f0f1c6e786651faa3782452c3c71f8e373c7f188a4946b10b420f824914693fce6c18d2e9fcb026c20f801521fd3f8e1e383c90816100c6e24fdb878e0f244da88a49f9319fc6e74fc7878e102c4524ab784022ada6a2c0ff1a893f0675d8f949f7b1aec2dc4f4b88ba3d2a387c4350e1d3ee627989389b6b36d410f4f4782863d1a7afd0c11ebd3ede20490c89843308441c42b18562025c6414faf88fa22e27d2c67f1f0f19ec04d4f7983ea3a3c3274181881a06026f8c6651be1) (ReplayFast.packedGroup 6 0x7e28084928037006c47b8199120e3f6c21684250ef207cc00f879112220dcc0308289050a0a1c46a88e511c20294140821303a2193c47988e900e61b9c18182e7119a1b240b7837080c30664483801b11ee1de40f9801f0f221e4c359891106e63b741e683cb055e1c7438a86a50dc21bc447986e511d20184484809f07460c0c06c409f82ea3b1445940618d6614ea00fc01b0332241c47b877903e610b420f83cd0796007c487879500c2027c308862d048a1ad446a8e8305d623cc192839f102620c44488683120614040f4409f8036066448388f70ef207cc00f8795079a0f1c77e8909013e03662f588d4813f02942ee890a80c3007c030801b0332241c47b877903e61e5476e841f085a0f341e5827d05120a1446a88e5048a0e343168039178e1d0476b40618036066448388f70ef207cc3ca890f083e10b4157828911aa0914484862d0c3a2da200fc01f003623dc0cc89070ef207cc3bd81cf0ec9007e0cc8907003623dc3bc81f30ef6243415782890555006e0cc89071fb6008400a801b003e018404f824107061dfc0f98193055a0b2c15788f3077e0ee43408185031a29bc56b88cd01b2192a155c35f11a9090603089110332241c3b381f30f0e09042e44281879a0f2431c863f1c4e242a120c76703e61e1c1bf409f813e3f6a0c9c77f0eca07cc3598775121901867ed8061013f0a44120406185fe027c472890f00c21e0c48683c9079a38a42f0890a813f0c7c487806105fe1e0c48686a707061d647ed809f1dfe22cc178888110020a041db82cf05f6064c15542819fb610ac01080150036007c0c2818d119a192c077830d1c5a23ca0c9c3cd07960f2416882cf09561d142ed409f921e018417f8783121a1a9c0cc841f07061d64483842d063a0ebc0c988b305e2027c441863311c220c430f8b33050235b42b686828327243c03082ff0f060e0c0c9431f921e018417f878303320e0c18f819383261722120c2411fb50c7e48780610f06136a04fc021002a006c00f835706b623a404f864a83273f6c14b842d083e064c797808b22c600e217fc31f05fe2352190c64312150c7e487806103321e2c0528245069e242a181c31f064223a40e888e083330664181837f921a0d7e1e683c90bc23aac485430383320c0c1af890f0f0a3a2a1afc199014a242c37e8245069f1774484419991aa0d7c4868199121e01843c082ff8c861794485419986be24347ed842d00421e140f9875b12221da447b819905fe0dfc557822082e3008400a801b003e130c4598171069e192a0e7c3cd07921a3c35d86cf039d1b7e37586b320810e8e00586df07451b9618f885700161b7e13588110cbe224a1a7c3c70796148424941cf879a0f2c1a781cf0da6190c35d8e868c870f341e481f50ba50d3e1a788d90be224b2155c2ab069e23620fac42d002a006c212801f079207d4321864e8d9f3aac45285dd0bc2249a363c0391b951ae66a28c3887d30b441f442f185e21b1a35bc38514ed1a1e0f590e68cf335442d48d6c840f07ac103827a848b10b420f83cd078e091435a81d30c6616e21cfc36f064a0e7a122c3cd078e0912155c5f1055517a62179124882b0b6420a43bb8d5e0eea08fc11f0e35175e12991a08ba309248c244898d5e12222e0c43d22590cbe19d832e8663093c677430d86620c322a2c2390a8915ce2bc886680e70a3c03944e58d662a4a268c4570ba1133e4d389aa80c31bf403044c5802640f20a7cedd0e8d01be037814e89531134756449d88422c5220ac2d109510eee0148d42874f108c2b9438188663d021bec10708290d2e3678686868f03e4272432b866a47b214ac3c52271065608491e68323089452c40a5879a0f24755406183e61dac0c881f3068e01840ca8383014a0a541df82cf05f60aae1e683c9069e175c496429580c222a414a8191048310b40108240852b01840c88295052222a214ac061032207cc1a38195070602941df83c9079a38a449682fb069d090614a821a832b1dac49a4061832a13040c882ff0d9e02941a380ed00c2237c1dd82d507063cdc35a84cb125501860ca84cb032a13040c8834700c20aac48b88f1099e028c45f4061832a15740c882ff0d9e029407681f307920e0c462827d055e28d40308ab5022a048402a8f2d069617043378679081616944844195832212740f9819511ae02940c882ff068e1dc446286cf07060eec13e82af146a0cac2e0824106961ad41ac8060865703b40f9876f1236244a0cac4d1098a07cc0ca88770ede23b20cac1f30ede244c05188ba83231b7c0f9819511561b7c0c888e70dbe130447c84cf014622c20cbc1371565064643b88aa814b1b7c05281f3032206563b788fa83231b7c052875d014a1b7c37d84c1032a230c47c80a11161029637d80a5032213040cb8877065622bc46080a111d50cae45a88c7014622b2052c6fb068e10ac1e584250792029416e82d507060e041be873b074e248c47a88cf0aae1ae425588f112320cac7e841e9878e0f2c35b40a583d21bec17f83b9085a00842f4821f069210b401088e303e61bec48e80a48bd307a437d82ff07720d6c750891d03e602963b780a5119107a63b081f3068e1dc41d486fb05fe005400d801f03d21b943aa87770bd23a223bbc42b084a0a360a3919083d310b444e828d03d21d860f983470ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11457e89770cf60a14676432586e211c455c42cb81720a9c0d9828908060c9400a843b054e06b4144824b071a0dcc682827f0bfe26fc23887170b3a0b2c33d8cc2871b06b4125843b054e06cc1c68d0504fe1ca42df8595204d0e36153828906de0dc21c1c0f716d90d3e41c88371076206c75d83d70cae0f52190c0ff16d90b2e20183d7161e20640fc835d230e19344d6829a81730a9c0d682890882100c05c82cb19ba42ac93187a71d7633a4412883b0cf60fac89a8463232a33ac2e284950aba3cec67142cb804e10dc2208403008a092c60f87630596341413f85ff07060e34190846321561e9c412835d230e44d436886eb084e116c24a86ff18a6121c23a8c4f069d0e362018045157642ac72a8ebb22fa2e6a1c1c5ff04fe34142208403008a2bdc5cc90ab03fe395419087a70316336c6d8846286ff14d489a42cb84961d8c0138c1f086e0dc493182ca86ef10dc680898285970b2c2208403008a2bf485581ff0cf61e9c0c5818119da20940928463232a44d42ae8ce5092a155476487430c6217442d586ff202e42c41a7c097024502e615381b30512100c05c8325997e2584152c2a507ad02e615381b3035a0a242208403049610f41928d0504fe17fc35d85bf0b2202e41bb837f0642118c8ca856b13de0d3a1bfcb93161242aa1bbccbb13de2e62192c2a705120c941654373a4c627bc6604371a4c62e7a192c2a705120a94192434f997a12a46614321802a00bc20188371076461c1ae8ebb084e116c32486eb008e07e419043258512100c332827119810c8614d877f13590a9e19081ad1faa0a9a0c0c8371076209475d8180854f0d3c0d68321054e0eec3328afc86430a9c0d682890882100c1e2925506de2e3c192804d004e10dc5738045049609fc60f8e5501ee32441b88321191d0dc60138c1f01ee35245be436f935206b21b0c08f136d0d760178e37104a07bc38f83ea854f06b41ae82a686bf17741f5435d85120d66017840306b217942ee835ba022011a1acc02f08060fac413882b10361ec492542a7854e32221abc1690e610d3e332867119d10c963388c928643138418fd1950abe3082178c819104620943d88180854f19947ea8cc0835b06b415342ed89da15ea0d6c67f051206b41768aeb008a0bc464c867b1b5a026a186c83b06073aec54e42f19fc2329433d809b08e20bc4111859d05ff07fc72942f195d6011488742ed835a19fc64282510cca19ec6528471013506b60d682a685d73c044b242a78cfe19c465141ad8512100c15385ff035a0bac33f90ab0f4e3aec412883b0cf60fac8ca809b0b8a32843a28f7485d719fc64f41ad85d60a9c176867f0c220a242018045190a2bac5408e69209203dc045847703b606b465042ed8bfe323c1288e9e85d70a9c14482eb0cfe3f2464c42eb802a10f422080450cfe321464c8aeb1cd209447b1867b011644c404d8b43093a0c12165d26319bd0a9e332867f19490a967e990aa852f41cc5594289851200541658cb705d6331c14b8c8b03fe103415282a71a92092c4df8ab30ec633245ca844310bd0bae14482cb196e10dc14b8c8b03fe103415282a715da0114125827f0ec639545ca8cc913720b9e6cc919485970a941538297191627bc7f88b951046445c3d8802b15390ab616182ab844a28b214bc297054d0aa626e824109b50a9e33f8c9a835b00547898251209216d42448437005217fc1bb8f4b0b82127480b8361035a0782152c66519990a5e3329022851319c46654287854e0aa43cb41ed83da3a3a142c0151835091627e849884831b047cd42278476398a110c08313ad084e3388d7a83eb0adc90681c883e70ffc2048d5c83330a5c728417583aa397c4d14173802a296c5a0875282e3100c6c540eda38a0882039c22b044d005636d8014803f0484572401b818e2aca00acb3d00e605d41e683c70036007c0fa82450b7216fc1288014803707cc00d80ed02ea084c38e8765033205c200fc90702ea084c0f98f37003e240c00d80ed0856107c1e3890f21ae140c0b941f5803603b43c0817182e224220bac01b01da1b6403941718bba0c8200fc01b01da2cf400f86d90d8224342f3890880e724342f882aa803f09040f98f37078e0f2c00f8b3d003603b43ac83c70dc201cc260858b0b0a130c4868cbb1b8e22cc0b8890f0d4e0bc444188310ce21c220b8c01b01da1e240b888f680e7006c1e3807302e7371c00d83c703ea02c63328dd480e72cf44838285003603b43ac83cd07960f24389890f03ea05cc26484b10ba622cc482807312161b34058828712221e0c74188f711e60bb40ba82a506de0c941d088150b961fa2143c01b078e14cc31f8dda82e72cf4487842b139e006c0768759079a0f2c48687950f160d6474188e902e623ca142c24100360f1c1e48b4b1e6e36ec0fa86651b8507d600d80ed0e8207d2140c12d0c75090600d83c707922d34109840116a1084e00d842d078e109436986d11376242c488863f16b507ce00d83c7106907a6147887a802b10b420f8633002907460f58652839f031c0ae4199879a0f1c7de40a5814a324a0c9c10501fe2aca0c2c35d13b50366700887319a902967698d32813f0274581401b8db6006a039c42b084a1d0c2a840619e8a002a010c1150651005649883c700420054030401b967a006a030c1d90781) (ReplayFast.packedGroup 6 0xe6c55e8013083d01fe165807f0cfe0c7c7368441078a0f943b783b90172215c6cf43b988820f1411b887b1cc620e40418671232a19ec33283b91785215e43d8838863f19fc03f82cb063e151461a431f80fe39a41288f130cfe27ac22083c507ca215c824831f1072367c231867b0172157404d818d1d3e3b74840485780fe39a433f82cb07ca2204220808310ae2ee243dc7cd1ff218b22e0c11b04990c7e2738f190c5a17dc2e0407f8cfe01fc736867f00fe0b2c61a8acf13d6199462081810c3a465472a8c3c80ff19fc165831f07ca1dbc43d876700fe220649f80b880ff10dc041822100fe21fe338921c90f738c4332867b0773026c3388d7b0772360218fc67f10f6009c22083e5063e199467e893f0172205442b810d17450c7e013844102020f141f2887f01722054835903d010606340c78857047e181421e89eb0cf618cc30e82a7063e026c38885ab003a3b7437f8bc1202e42c243fc441225d21ee080808f009e19fc1658cf1087a0f9410584110cca07fc4e68d591b4e25642ff867b034a0154319809b0e4a490a433c56d017121960858225056e400c11282b71281215e1e280350f1120c601b88278236403240ac11b06511e26302823f17a51d96161848f0d86260a1aec2b706ba1ea22e0cf13209216d407b847711a61702324c0831f450eee21b8083044201fa1d9c3bb23290b2e1f282cb06be02e21aac67f177d0d461aa835086bf00bc4c680cd0f4e0ecc412835e859719c416581df0f1202241219193042231dc20e84210c9200bc0508b471c260f5c2c089f90ec91e260ef87610f120b2a400c43d0be11e26789811b087a1da612885f183560a9a165c2cb03be17c409d864993522ffa2f8c2cb087a092c0448abd0736004c15342cb83be0b2c01c88008597077c3b48649175a020c16585f08c9310f43248bbf0106352c3c446498c9239023b4c769102719fc67b40a1811e0f2c6b3813713fe02844b6431f89ce013c18f41df83be09c2408c41112b1200609d8bfe879700d41e541bb9a8a2cdc1da83ad037519263d4881b0c911fa611f8605098a455a3ddc43d0f1308fc30284c518291e1e0878f528f0b38dc0d28b0b1c711e0e3388be08f0308dc0d58f35074601dc21847798cfe42ac67847759856498c3ba477784c633fc71686508eeb31e46158add1caa07fc1398c748ee3049c0ff818a8edf19c46ab476b8bfe054c8c3845b18b504ee3328e191a6628446b3813b1c251da65088d670cca19fc5088d73027635da3b3c67117851d963d38fee8ec319fc284475d87ca0f3c20887550cfe19943adc10d1aed0ede1db85e70e651d560458e690416281c4ac475389ee10c23a3d2391e391c7601780cd0e3a263239dc43709b91c7e27c91188e3b3dfc817471b92e6145238ac0351a8220ec389cebb13191c2621e84371ba51bee17182df02b63bba376c45f09dd192e219864a8dcf311c88b46db986a31346aa464b89da13ba30dc43b09da15e48fd8d8f0c363d822ebc43b0c16130a1fdc64b0ace15c42ae802f07f61b6c21385d70f5206e22ebc7c1103627fc1eb84770b3a134c2eb91dd17a203ec63f46db80721b6a372c22b056e04144ec401f8876007a370c7230a7a443a36dc3fb005e06e406687a912b61f0440d855d0ace27fc602847723f6134c13580fb1715190e321809b073200da325c64b22611b663948e3e8da730c48158b7e8d9f3d9c71c812504aa3a8c07a46cb818e2f2231dc45b098218ea364c00703911a9e69f8115011639ba342c7071df50f9e36586cd07cd07d6115810503e91a0e22d91711dd919b606685ec8caf116c264863a8c9b10f412580851955192e01783fb10fd192630f83d68c870e548a0463f84ea086a31dc45b1376392421843a58d0a0e92316c04f10c9187e2ce861d847e2a8481f85ca8be334d43368cf68bd7101c20945e788b6130214ec29f053a06bc8a845e58e6e27c2189c313043d1786189821c8bb7116c2774015802a3d2a2e9c0151959172e00a8c12816b005405a45c9802a2d0a2cac0151b5115ee00a90ae8a830054933453b802a1502299c01520fd140e00a90ea89df005478644dd802a28a226dc0151db5132600a86ec898700545d244c1802a3f32255c015218d12a600a908e88e7005472141cd802a0732218c0150861008e00a8022885b005411e89f30bfe117c5a182751a9a3e748cc8313036207c4352865909ea05ca215cc5319c1109e00a89be87a744fc1e94425834a409a20fc605148d0f3692186890d323ff21e5d16920a90f263388b9c875747ac1d587131b0e14921e3c47d07863c6440d87fd0a26119c2fb90e0877f11f428643bb911220da1dcc60b09510ede2ff84a887170e2c757827a8747285410f43a18f763fa21cfce5513050e3623b81da86e7005421b8b4309de13c437f8d9a86df13842af851086bb1f043f68940857f00540128e7b14ee06ac15f807700e2304c01186f908e6320a192c84f0f8602b2165c275098a2c02153c605182902e633880b88513091c1f641ad8e8a0d7205cc2a7035a0a2405c82cb064a0dbc8559263173a1e9c6748231004e100c2ac920101ee2acc4448ce306e3116c276857913f10c9600a8027054e06b4144824b1a92307c3b18ab301ee0c941b889bf08e2023c5db867b19cd0dc614481ad054e366c2d885ab24c6)) (q (ReplayFast.packedGroup 6 0x8fc2dc45c7a1563aec33f883b232a2f022dcc67f1785056605d867102b10dce3328cfc82b30f94050888101262ec4826813b8cfe2e8a05dc3e5017602e40ac8715027619941af8dd482770f9405d867102b202e438a813b087a00d4050857b1082079e1af8dd0827704ec6e941df8cf6377a0acc67107ca02ec05c80a1004e05640f381df08f20dcc69f8c1f01ee00d48868f9f019a07fc6d587a9056e13ae3e087ed009202b400384771e86071a1b9c15903be199433f8d7683bf079c0ac8027086e19c41f280bb017200d405081df09d634fc1b9857b0496307c13f8bd101ee1674288c2b71f3e03340ff87a900921fb41d24373814219c40ac81df086e0dca275c43706e615ec33f8d7286e7137470941e782b210dc33883e5017602e40508d3303be34c42bd910d1a69077e1f280bb017200d48ed87130f6d05661f280bb181e02e205dc0a1021e02ec04490a51cde19c41e083e5082225f40ac8d3303be34520acc03502b22a7205dc6710175060618c86ce8177028408781810cfe19946c090070142043c33f80bb02862d6477b41818142079c013867f06e635d433d81810136465424b8d7a86e70284087906a83cf079c178c67f0a21079e050843d0af619fc05dc441017633dc67885df19f102ee4f78d531aaa06048ca40a18ce20284022843b07ca0bc405d81e7004a28647c88b8b017241441af8b8283cf02ec17880a1008a0f941b990fd0496079c05c86d30b72498c3b18b8c86e726a45c541e787ca13aa05dc0a1008a0f941b980b90176079c2dc9051221a32022dcc35f221a317a0f3c0bb07ca0dcc05c809d014201142dc8ae3019a0d7c2f68c5d18fa3ba40f345b981760f941b980b905e200bc050898d019a0d7c3d385ed0ed502ee1f2837301720bc401780a1008a02ec4c680cd06be44343d48c5f18621f043f680271b3607fc144859d18a2163e15b9261074b001c0e340bb86e60f9405c809d0142011421d83a5185e2b8c0ff835f04e6317463e81e7155619ec05d8d8e874b0f9417884eb00890dce1788fbb00890bc61f283a50172028433f858f17022b3c61f809d008a0bc488683731881163e33f80a1187e01141f283a5017203342f68c3d221a109c62043a58cfe02841d28c3e89d7181412590271da2120e0f8877688cb199462043eb8c0e361a08fc6651af90316029811e8167181c06240a18ce2011405080f9011e013c2808441078a00bc4c6871d189a0d7c3d487a70f821f3441282871b6644d41f586b10d9a11942e38483108a39fc3d280b309d515168868be286db19945e242f18cfe0bc41af8d5685e319fc022835f221a1b6c2138d58814319fc022843b07ca02e408e80a11e3a3f9c738836d05e220c21b6cd970ecd0bc607f808f1ce202741e582f119f62cac6bd926305422aac6c042f19fce39c46cb40a1808a0f9405c811d08220284044858f01fe2522050c0a1008a19fc17880370a8a0db46ab8d4b17710db608e84411ec619ec898809b0aba1c9c1d787910f2a0b041b389d306d9151633f80a1074a144667d89ef1aad0bc62a280a101fe023c1e585108143011408e867f0876009457c8f131de6355c5e180a11af60a8423b82f107a9163e05f90fd04d5151633f83a50a0f141c5e14511808a19fc1d28d7b19f6355c15082b708ee02ac73983d4874b011408e83a483cf366c21d8aab0bce079c24f861a874b01141cfc43b047e41ac00982cb8c0a3b4415340458ce219fc1f28091008a02e4165843700fe0e7c63b8c3b049644341d28c791712054c3ba827e873f19fc1f28091008a02e4165807f073e0e94288439f9aea2c8c626871d221a35cc23b839f1aed1446626871d1f0644345fe847717fe2b141cf8c0088f3443470c40918ce20242156c6651aed024616590050596009c03f809118ee20546258c3b004e1514302823f18563c8c1058a0705590c7e1618a2082e3020c73440918596009c21b807f011e0c7c6ba882704d6024407f817117fe19246994091811e0b2c013843700fe09ac07f8171079634cc70981ab046e0d740488e1886bb116c277860b07450c7e04782cb004e10dc03f88150a8a40f4835808301ee0c7c5df8bad02e22f3a18fca07011e013c4dc8da70f0a1e9a0b8c1fb02e208941ae42cb80fe0b2c62c83e5063e02e40178c4d1f0644344c68dd117ba37543d3845d104a0fac338867b0b8a374c74a8dd6863f19c4165807f1ba61c2418f80892326107e55e83cd8736004c1258605079a2c8218fc2cb00fe19fc6a9407f80fe0c7a1dcc30919fd0e96042870b0ec50c7e1f2888080ff0c7c802807e863f0c7c03f82cb07ca0ee405c86e91cc211046cf88390f9a3c642b683c509ce163c31692071eba144437186ad13522f8455f82571fba11e434285fb07490ee618f82cb1cc201fc18f82cb077202241088423028a090c01281ab1eb21a2434c85b917410ee6080808f09ce02241e283e50822252408d802f0cca08c41dc89631bba36341158d168773098c30589b6863f01fc16583e5063e0ee4826888087730f9449f80b90112464c55e8c25188a0adc208896703fe0aec4ac431f80fe092c21e8441078a0f9402784e7063e41342ac80b901ee0ee218fc07f07ca0c7c8c98880863f139c027807f049610f41658441078a0f9418f80b90dd20ee62b68c211b3d0c7e125843d0112) (ReplayFast.packedGroup 6 0xdd40458815001621945d583fb84a23e3a1bac027087a39a46858bab10ca002a1b0c271103e39643e288191c6611f444a837517ea15ec5c342bd8a1e10c2110c9a907f601147008d6d0d8e009c21b82011f2a1ea43e087ed044209ac4328f011a5505f624a810b019a0e5419c817702fa383c09285350636381a110c045005e1b1c21b845f078a088466a81070476182c13a80c709de31bc26f8360802b088466a80cd086e2da45b5859918de40bc12b848108ee049470382bd0636005424f8720885b428c12b4401840200da1cbc00b0c860e5c64e43fb821a0f94129838087a711f41fe913f04e10a9610081ff19e902360468045086a17fc13f8d050b3a16c42d587730ab2195c5cb80f717e62eac5fa80cd080a42ac0ff85630f5211fc3e087ed02522e1c69f858f00150a6602283e517b62eac4da82a481b3011406c81530ec62fda06cc04501b22fdc02283e523262fcc5ed89b510e62e5a06cc04507ca19340428b69136a372c5b58df5053203621c0c43d0b9217fc22f8275099e0434841863f085a2a1c00c81f10d1a1a2427f8fad0a9a19621bfcbf317b60d5c5de435f88fa0f4a16dc2db1d1e3a621accd5110e632721abc47d20650d4e3018d86849f093c7684331a02e1d2c527431793f21e9c7ca42f19f821eda130c331133d075e27384b6835b180c3a9413f887217fc13182330a9e466468284710d7607c40d8813e8303162c83e41598cfe33c209fc26319fe195c6ad4087811e03fc055407d9c6e20941bf8f6680f308cc04391cf24ba098400c829f00fa01e41d691b9027e426a069c233062e1832068c0d301a22132077c7110f1901b60369096817738dc03740a18c161a82037c4fd030101161ac81ad0ce2056405d806f008a10ec0eb80a1010a40ac02f824b1bb902860eb804500de02ec0d683e502b202e420080a101de15120ebc04500de02ec0d683e502b202e420080a101de1b9c6bf878281df13cc21d899b0f6e3d9c09280ef002244020e9cd79220106b60228117080202820acc06f1f26011205dc04500de009c21d84012212028203fc48b1e3e16141ab852a80df10040ac867f01420f94037807f012602e41af910d1ab101fe02280a100fe05641f281ac80ff19fc05d818500df0114050811709e60bc41f2804500fe3f9c05081170ab239bc0ac833508760d4c8b68d9b03ae074c760806e86a7056433f86711b02498c67d41598cfe02ec02280a1022e13cc21d844102b20d4c3088f130af617245d18bc117723da41fd809b172215942c384630a4a20e423b89fa86a7056405d867f030b19c4283406f9dd213cc2458f571e3e14ac2c284cd099606143988353060e1a4403791ee85e3122c1c04159808a028408b8e6f09e610ec0ac86ed0115056602291ad014102ee33f80450142045c0ac806307ca02ec17880b9011625ac01b8411020a2522178c1590142011433f811709e6079e6838f86835b045c21d823f035a045c279823f0b963b3c5a28460835b022c02f4159808a028408b843b1e3a19c405d82f080ff0114050811709e601fa05dc0450142045c279806300ff39bc7e5808a808b1004338804500fe02ec1f28159074a02e40d684791cd210f40f3808506be2f720f3c35f221a03346ea85ed0af6079a23cc35f1ba506b61f280bb080201140ac83a5017219c403f8c19035a2ffc0a9910d180106b605d81590802011469f899f006a0f9405d8401008a05641d280b90ce201fc23c81b9019a1e9c33d85ed1c3606b47094159880219c404e804500fe02ec01283e50b7210440ac8e691e260084087875d0eaa2d5415f45b9880219c4022807f01760f9421b85990b72171c05c82eb133e11e22e3c10f01263c4c5ff45b98802011405d80630807441c0878964874b0224087886a82b301fc3b0409186fa02e203fc3e500fe220405d808910d6043c201809080ff0f94440840302b219c405d807f0126043c78985b882b305641f289b50ce2056405d807f021e3c4c01a84410e8e3c7412a841d00d21ed43db8e37103620a441b82711296118c8ca84950aba452c6ec435584aa1d1a0acc0bb07ca100403f8159110102ee20080ba83371fcc0e54159821e441a09dc67117fd02ee0cd8159027602ec05089a907ca19c4855926303fe2ffc3d48c01087a092c3e087ed103609fc2ce835514222f721aacd3f0ee615645e780b901ee0adc1d28db28337066c1f280a1017604ec1aa8093017219fc1af8d528337009c050813b02b202ec1aa92630ec2008433f875a82b304ec05d80a1175a024c0ac902b1a6a19343388d3282b3204c09dc44107ca171c32485c70276056405d80a1021e429404480930bbe2f841388823103a1ec441d8da522624654064855d0ad6066a2efc0890142043c04985df126e208c40e86750f6220ec89891950aba066c064851c8337066c0d18143076a30222efc0a10126022408786cb0456042c4a245c78276056405d80a107ca2204049810f0bbe429440e8bb11076197c33a919517662ed424b8bae8277056405d813b014211041f285c7012602e46cf88391076206c75d8a110ef1171e338813b014216e433f843d06da15ec2e345df84e22e9a09dc0a107ca04ec049888082b305642ef844107ca028432486ad821e2b322efc15908820f942ef8649a25e02e22efc67101760284049810f0ab2))) (q (q (ReplayFast.packedGroup 6 0x22a060c5ff087a187406086bb1c89030617f843d20ce115c2ff89bb0c22027430e875d060609dc07b84f920ba164474c864f02e61414315877f06ea3b3402f800f011628341f982c309760fe40ce812501d603045e884010886062c5e485eb179d141621e8f2485ff1d7421e85ff0c22027430e859d060609dc04985050d7618cc11182ff0eaa19fc01b810919311416049803b0eba10f483384570bfe26ec308809d0c3a082c2ce830304ee03dc27c905d0b222a2c5068e990ca6193c25784bb096a129c0b984b921c60b0c183877f0c66088c17f81ff0a0a1d5665d81051b110c0e22b85ff137610f415e861c84ef115c2ff89bb087a419c27e84f90eba137c308809d047e18c48f2859d0d761bf474b820b20ba164474c86530c9e095436f877f04ee0c0c3aa82ff16362f3c1128bbe84ef00ec5458277141a12ec25382e505860c1a3aec611013a1d6c22b85ff137610f4125906723ca132431886bb0e6612743ae84410c22027422b854e8ebb10f48f286310d76184404e8f548eb710f40e943038bfe26ec308809d057a41742c8865304aa1d6c223802d00d20c0c3db475b97ba2f7c206883d06dd1d5620486fd06bd1d4e82e90668e971aa409b87b50f9a095a38ec97712711c5633f8d608e271b345f5413f8c22027409f470b88121c268ae89428ddb19ec69246eb8cf63462374c67f19f11b9e33d8be48dc708f421a8b392332004c1ef454f886a17fc4dd8f17046633fc2a782bd1c591b6e4cb840f001e3c2a369c10311111b3e33d8df285cf0b9c8ec46cd83fe26e2365c02d02bd1b1e09b855f20490d3e20483c3005a01341a7919482bf2a7420682e680f7057c03d46b9856e21220c8c19108cd1ac621e82530bfe06fc2318aa0880f101c8d845eb880e3af42f546a1859a462a32cc46710a20efa324c47d2051190e1198cff1d1a3c5a2f8c67f19e5177e33f8d5e8b93040c1d943a98886111c5f5426984d20ea414f4299957a0a6224ec5ff08b612742184313847a0c4a2e3c1030e7d16e60fe8545844a2a621f2c47d056e400c0554299887a08fc3dd810f00bd023614c827d055e0f9409f808c82af15a40ab43b9889a00d42a24299853202341a0c02504a20fb490088008533023402283e508720a6427985c906810ede21c82c30d8a1ca42954299853201141db859917790ede2ff84390532130c022823f08e216645fa83b9076d16662ff8275214e04321dbcb97170e2fec066839d068d0a66031804507ca0a641a0c20b054a045c1a0808b1cde0eda1a0c117054a082c27984390bfe161c89591ad165a123478789b500160b0c51789cd067a14420c8ce4b03210a6621c85ff09860114152820b00c60d040ae808b129e065c14c434187ca161c02282a5041617fc08e8599136a10444e685b9044631240098ed10446002c1a09243149516e61f28045054a082c03185108b331564778862b1b3514466cb823f136a104451144798322002a1dcc11d073d065e0968196876f26d440842f184aa2c040a9c01320d502360228153080a0bc46b485ff0c22023422683b71a4e07fc855818b0f4e461c22d8dff026e09cc6358ad119a10ede21e824b1a0a09fc35d8b610bfe464c2d68cd10cae03342f68dfe86b33234614824b024e03f41ac4299889a01146368d2919a610143b8415385e20a641578479076e413421a8153049609fc202804507722bd45598e311caa334a1dcc035089a01141918ad9019a39542f68c6c82a7054c21a80450af6009c1258d3f183e09fc00580f70b3a144420283b88a23011464690ab03fe0adc3d487ed084a071a1dcc035008a14444c98d28876f0bc414c8479006a113402283c5080a0edc64e9007021e1e2461c43b7886a02a40668c390bda15ec6b543a1826e0e821acc3b907410a661ac847907ca26d414c83b7099710f48c990a501120f4e08783cc876f00d4022843d049609fc68286fd0d760edc2cc84cb132a0f4a2ccccb9132637221e9c80707a6138466942998532163e08d90a4853310f401a844d008a0a642658cb91a1e0c8c0ff8c5704e615ec6e444cb808a09c441188070f6242ac6464299849200d422685ff008a10f40128f130042341426580f70dfa0a621acc2f1008a354423c89ef19ea0ff41ac80251e26205408786b90015151609383a0896f10d413f42f1808a12dc17883fb1a4e07f42ff8027047e3c8c23c827d0a8a002c1618225056e082c510454580c6009c26743fb886a17fc1fd44b785e217fc013823f1e4640f483584b708f200d4226806304fa01141e2820b054a133c045800b0586043c15587891851149638c8632899f20540458d0a85e312dc23c827d008a0f9420889b504160a94178800b047e1874511859d044a21a468744cb902a132c65c4299808a0a641e9845b23a10bc6031827d008a0a941f289b50822082c4ac808b102a004c580825505e238e2266c5a51669132e010832318ad12de1288e691e26009421e847900c609f4045881508ff043c2f844798c220232231d035088321b427f868d0b7d0dd6375877d0e650a668c38c1c844316940c840d98f821fb4432408d808a08845fb822106ea092c06c8153011903661ba843d0bfe092c318859d04420a641ba824b01b10dd6110837486ff21cc5d34375808a2ef45f9843d0bfe00bc100837f1f2a009c3d487c10fda) (ReplayFast.packedGroup 6 0x2c14308809f001610f4833817f1852040c11f810d1756023c5db8d290bce13d40ac8d0f0313102c6a2417f805604fc0608cf51a4e04345d5802d047e03ac0b9c3571a1d03060bf8027021a0304015800b027e0a94105843d20ce115c2ff82ff047e25fc1d1829920d63c8c25b8019036206340c482c302e60fe474089791e0611b42538241060e1be48b2860c82e7103c0b9417f827e25fc08680c1087a419c2ff823f07460dd400984c520d605fc0c7819d0bce10020b9ca2314720ccc51740c1827e043425a897f0056043421e906709f2030409f800b02e6043c27d84fd054a115c2ff823f20d6003c0098b0104aa071c1fc8e8107e6173c352861d0d7618ca0e3c1e7038e2f6a0f3c02d08a226e43d98068838f15145de4173887a17fc045823f098a47fc02f413f805610f4326813f1a4e2eac0b98c4f038e163c697857b191a0334614856f0d3905ce13e82af0c9a00ac09f8bab005a349c21e84570496341426485ff137609fc83381730eb634a422881e7088241341ac41e78a1e043c6878c8d0816225209fc27d055e193421e824b04fe341435d906708ae00ac2ff81e7038e163c2bd84830c7604fc2e7864f0a920fbc1fc89ef18ae3e0c65c41e784fa0abc21e845704963414264827f20ce05cc0f3854f0881079e13e82af0eb605cc015864d087a092c13f8d050d76115c2ff89bb20ce4174287810f0b9e194c32786df027e00b412a80c108a201a43db8ebb0d9a0fe41f9800f07360a3c0ea413f805610f45ed8bf3172e102c1b040c197ea27bc6e4409d989a3152015c09d011a00ac060840d0be243f43268d7f01722ea47c18c2681830234015809d027e109c06081e703fe103433f83a91ac230dc42f8bba83cf023404e802b084e030409f84f3022e07fc33f840d1ac22eec13981e701710dfe6268b84813b00ac2ff91830bfe184404e802b008e030421e906723660d7e278843d047e0e8c59080130116047483540c18b3200aa023c43d20ce115c21385ff049634144dd847120b2173c8a1402b811a00ac02380c1189e1bb2060c35f0056011c627840d1f4a10f483384df04a6184404e858f04fe34140e3835b0bbe167437e857b001e0ca407b80c1175a323c7c18c2a86bf011c627864d1f49011e046802b008e10340868ba9005a17c468e8611013a10f412581731a0a347c37e84e10abe4654420883901723c6488890a4808f043421e9067008e184404e81730bce15ec2ff849c82b31bfc25b4047887a115c0158611013a17fc2068159047e12dc2ac80f706be2c1c69882bd185604345d6802d11121e9c023854f140d0d7e0ac823f00561034086837f01d619fc1af437f8ab2115c25b843d0c2202742ff904d13760af4091435f806e33e45d185c9184507c623b885882b300ac0f88813005607c421e906709be0564374855f0cfe00dc0858f0883e3103421e906709be1934125875b04fe341407b859d08c61bf408780c11a2234c48d88c8e818303041af8c88818315d41bf402b8182313c7d2802b0c220274060825303e210f42ff845b0af602342c7864d04fe34141ad8f7901721cac32b89b5082214ec2c886530bd631947c18be88bd715b44bd828f1559177e21e85ff08b610c41298d050e56195c2e78b3b141900ae308809d018207c4015848384a60d6e21e85ff08b610c427a827f13761c3a015c1f10182313c7d2843d0bfe116c21884f50bce313c1298611013a193413f8d051376167439586a50b9e194c32782550a9228341f7802b07f207fc54e835b0f4e38dc0f786e683e30304627808d0bbe07c436742e7819a00b485641f18bbe0304129808d03e2009c1738381099d0dbe6b08cb5186d0b9e01388150172094c2ac80f7087a193468286fd081a0ea46cf883910763c6475d836f0e2507c62ef80c1189e094c21e808d0bfe26d420881f1041617ac0fd86cb1a961c5424182e717b11b2e2c68c53148507c6129843d0b1e193413f80b90b3a07c48d88bd9025a3dc2340c40f0c87478c2ff82750dc5177e0608c4f038e3e92241cf87182e18c42ce8fb70d0230220e3c457189e190a060c611013a071c0b9843d0bfe116c21884f50bce0434060808d090619fc308809d162e1bfc11f84b689073be410589b50822120c11f85df03f6089451145df93de353a241cbd9177616940fd82251ca505ce21e85ff08b610c42f3824b137605ca0e3c10d018202343aa81c70bbe082c21e8483004e1bc411f8e630ab20bfc0c787150abe1d743658bba8ebb07ec1128a268de3082c25a8483936a10442f581fb044a2c320e3c08d018204341d481c71bda2fa420681ff031609cc09b80b915a231920e3c0c1038e092c14dc4831db1071e21e824b04fe341404680c1021a071c3aa41f19da636fa0e3c59d075233fc1318ed903a61bc40d281f1021e3a5c32880b90efe15b414d875d03f20adc0e3475d8fe620fc8d347559b262f2c3658bd08bd7357c6a785eb1ac112d611f80ea84ef00ec1b284b507ed03063ae843d20ce184404e85ff0182043413b85e7093b08fc1ae8b2106ea004c835818f02fe1006726817286eb022c091805e860705343a6855482e712740b9427784ee030421e90670bfe08fc1d184570032479426484ff08de103c78142ff81163e1213bc0c1033b10f483384630c3905ce3188e9723c903ae7318559021e)) (q (ReplayFast.packedGroup 6 0x15a433d80790eb200ac2c681cf00160e641068291077a0c1c0848705247a2a9c21e884b10aa3a7441287e715522a9439e86b30e66132421f832717f211646f483ff226a14e40ab4327825a055a183ce030cd635a2148c20d030619ec0e7800b073201e43ac858d0ad200ac21e824b14760a44701873d155226a45f9812d0d42287a148c24b0eb200ac21e8a3b0786002c1cc856909c2042491e884b060e1cf4227892115521fec31e8a7f05222612183c1090056099613289a917f108360c1867b039e002c0158dc7041a042413289a917b5099609690612182055a0e7c0790eb216340c185690cf600ac0e7820d04ca1cf4227843d04a628ec490866b067635a2132c5690056380c27081070c3e1962106cd510cd637320e7c24900f21d642c681830ad219ec0158307087a28ec106873d089e24840e78085146203dc08a83271866496c63541cf8e7a1d642c68569039e031c12041cf839e287a106c27d055e00ac7018b6f09c2041c8f888950cb2212c1fc83ff0b3a38dc6f4923f20c212844b48bf8830701e433d802b0cc6335a03dc4591b3a21f403d826503060b4410682a28693022c4b540ef9cce0074077433b820e0cea193d1d109d231aa03cc3270eb200ac03c82fe867f1d6417f433b89c230ca193c67b060e0c9c331802b13de2fe2193c02b064e19ec3318d2c860f19ec0158306866f114c71b90ef15610cbe354917b22a50bfe7d282fe864f10f47898adf021e1da20f9c1f31aa10c7e0889246862716d493643078cc63732182c17f237e0fda17fc6630cfa35ba17dc6b7178d0bce2bf923684e7127c13942e581fa0ee2165c43905950b7e26e835c85ab161437042bf92fe0afa0b9c6a302e503be34d80ee812f013c04b427388ba09ca01ec03d1fe90ac622a8362853310bc1d1427788723da20f6c455082907a622c827683a3183c18941cd88721b620d4c02916a5068636d8bd682e71a547a8414786a23dda077c69115e5025e1e18f6e811b013430a4071875237942288be680a3160487c8147034100ae01583fb012e03bc0e88611011a1db428280710efe17fc22f8f7909ca01442088172812f00ac16a85ff053101c62ff802b05320144308808d01de1db428281d10e4a1c8c015862b0c5206a40f681e905be0ac47898e690bfe117c0418653012e01c40e640978b5a025c09142b19e260ac473441e981de06a40f6802b1cd20744282877b03d219420d4c5ff01de0744282802b004a18ac2da87250e460b5422f8f7908221b7c0d442d5805614140e880510e4a0b5216fcb170cfe2d7a16acf131cd218a431582b188fe022a0d4c803059e06a20b9c173134506a60d49088853310f4829427f8822200a139c14b1fd9093e05c8cc483a30144077808d1f8e19f40e8420f8da21bd4352846f08d613620e8cfa51ab903be01581d1047203bc2ff909083a300ac11c802b0b6603bc58981d105be0b5438e41d183a200ac2d980ef1f722c4c1078f4d127203ba107c6911eee29da0e8c02b01de17fc1274047808e0744107925119a509060cb923b172d011e023927919b103be028802b01de009482d84ce841f15a42b08cd083a315c4629856519b5071e1828567244906762058d508323260475982e481df00ac2ff8251087a419c78980ef021e06447d040ef805603bc2d9843d1e2639a458981c7158e022c8f1819c838f00ac07785b31e2610f458984570bfe09f415789bb033b1d4c09140ef887a00ac128827e812f025c158874101dd064637c91c8831f004490a4173992e0bec0b940998132008a0c6c40d0816373a0bfc6d523bd03be07788d10f1905ce1f4820f1c5e074204fc7450b061e4a02bc09f00ae0cbc5468327153d04360868173152e0ccc5534173867e0cec544410d94ce29ec19b8a74813f0e44542805680a33f5401540479c2e10aa015c5ff00a2460c015800b011a011c02884271bca346c0ff809f17ce03041398cc521fa357410582250a2103061fc919f1369027e2cc8051808e00ac0468de31a3617fc0ff805104a6031c1c08be7013e133c0098027136a063a04fc02b011a011c0168c4f1bd6094c5ae843d0b1e3314083856f019a04bc0218de50f5215ec1ad8f1918c63cac6dd4051805602340238d1b03fe378c2ff800b047e043404f8c6302060a6c6ae820b044a271c4aa82b70182014409f8dba813f0234023802b17ce08fc68d810b013e357407580c11b75027e023802b011a17fc21e84731bca00b40e9810f108e3312023c09f0bfe460c023415986d60da41798e84808f027c02385ff236610f4833835f0b32027a023c27d055e011a09fcf23063d03062d28190813f00ac09f82a5018205646938cf5013e2eac267802d004e05ca04fc02b189e34bc6938611013e10f483384df1a963234083856f019a3c2419c8d0f0fc61eac32141598182094c015813f054a17fc0ac817f099e004c013818d031f087c184818f13721ea43e689ef18ae3f746e3418f97e62f6c2668b86831b04fc060817f099e009c007815904a610f4833845707f23c0c23786d708c613fc26491c082ff030401d817f13121a020bfc159007603046278253005604fc152820b087a419c2ff863f04ea3eb400981b1147a049419486b1070e0d441a4854d0a96150c2df86b512d21d7c1fc8e051b9e41cc6394159818e030601580c11a4e) (q (ReplayFast.packedGroup 6 0xfc47618098841b1684324419d85e63d9203ecd611abe3d3c61b40678cca3592019cbbd026e30e2018c031002a083404d8d6d0066083c1068015013600c4033807d194500ce6b68067194601146b18d75033a103c0198979178611dc2708567020e3614286800510960a044fe84571b0106766b6879f1aad019e6b6819d00ce083e013804501db44146b14067833a35b415785071aae01146b1811d0876162459582a901da00dc0338321187d019e345869f008a358c1e1802d0876110c59584f309a6126423b8d8113fe206440e8e37066e20ec0338531128506766b68d75025e01146b18027086e157c270858b081e38ac4bc86c108ee0cec5e1802d041e00dc085850d033a212c08786d3187d083e2e0815f19f50676207855f081a2812097cd6d0abe110c3858d5680fb35b42b38507067a355a018c20d002a01f40ce8031013604bc04d8045004e44142c2848b233e02e426983f906dd04be64e8027220a1614245919f1aba134c1fc802f1872120471a81b8806319c40184033886e04ba018c0151ad201f464e8031033a10dc04d820d006604be207812f050500ce2b18d5d006630e40cdc12909023db471d4033805e00cc3d490c480673c649074031833a01f400a809b041a00c40198045004e44148cf8bbb017200b46d74033977a32742c2848b09a602a461c40318ce2067403e8015041a2c7458c8c9d1ad22ef4018800b033635745de845109c2158c207897908ee041c2868d85109600144fe803308ae35ba0f9c0c7006d0676106801500fa19c46a88039177a327483087b71d7606747cf417b825a10347b84033977a02343de87d5110e167a018c4510ac6138420b8031109617e46a34031825a138420b81091096215471b882f1a8e1f9c85b803100d614fc2fe817b006644cc1bd8392833704b402684490ac613847b387b50f723c6414a885b082e14fc005830b018e0b9461c414f90da1262076c3af0236162c0a7407d841a005404d867103e6209c01b807d1f1639bc7318d6901ee043c11184e11872023c02780ed081e35745368d6f04f208dc5de8cf5054a1cfc2d182b703361f4a076cc39011e1c1c2708e2b12f2167423b851310a6212c4388e330c46171c2fc8bbd04f235ba03ec58b086e2c7c1578083177a114403e848b023a0eac8d6919f130630e41fc85af026e0a940c5407d81062ef46b480ed07f2103c6ae807d1c62100c61c407d806e35a4383845119ea082c15290ab0b461e9c03e8a55147e294a076c0371ad21c1c2708083177a00b42288e2b12f2167423b848f0216144c429884b10e238dc369806700d230e4092825501d6043c11186230bee0d5467a82c301da0adc2f241f3841e0ebc08d858b055e07cc13d8d69029f053c51b427b841e354401c8bbd033a0d420f9cd5100722ef40f983511ad245b42d082a504f50d460168c1d1c6e41542cf420f841e10ec08e8f1d1aa200e41a88bbc841f354401c8bbd006e00b41078d6886ab38dc1aa806886a327bc67a420f8e0e13842288879041e212c2d48e370da633d40348c3904aa043c3a3433d825a4092193c40d13c50aee2029134855316141d5421993220aec4e3414f85521c9c21d8219029e3a6c56a832685b3065c03342d785b20b5c02084da802b0054339833d13a90d1e2068840867b19fc10680390ce62fdc1a3835100722fdc205833c86a3440c12d8e0c868f34ac01c89ef17ed075e62f81d71b190cfe43c885104e10cf6016845100d2079c77387b484f7082c1e084111489083e085864883fb01146f740158cfe00520e2c2cf04f506460fe85a3038904be207802907c20f7c2db833a802b19cc1068e0f032200546958cd5025e379c1078e010916161426990ab0fba31ba107cde7005e34ac0fd8027086e033402187a90f9a0364240882d04d504be013843716d22dac20791051c5625e4700848f025d005666a820f1bce335400a8e0122da122c2c2800b09a60e54637817d819a0d1a00accd5080a00bc22480cd221a06e48568e0d0f521e9c3d68bf70f821f344128f1b002a44d40be800a841f009c21b8b6916d6103c8828e2b12f238042db812f841e0334083812f17ed06463398e0f067a06446f384051a56498c8558e0d0f521e9c1dd87ed104a2fdc29688270bba11e20c8c20b16d22dac2078e2b12f23f5c2c885930cce075470686dd08ae134474c8190867b083433982371cc6156404180f7021e2fdc5b68c6e8677478c500820e864f411c1b34307856e349a154c5890e4e39aa148c68d229104be016812e841f116401d896906ca11b425684b30b22083c1544265825a1f82109c64707ed06f608281bc841b08341328212850738ac4bc83650b223f5a132c67f041909063649260841f1324256878b0de6083c218420d9cee35aa0e7c45700a7014c277418388a6442a03dc0fd077e43945124079805601e41414075847e045c279843900be3b3c045873900ea172a03cc07900560cfa03cc1cf0872060c2b4867b00f21d640158e9300160e6412582650e7a113c106902b010a28641cd805f001e045c03d925b18c5083621c802b049628ec005820d09e6045c57c8ecf076e1ce4166918b140629e419e8a8e841b002c015810504820574148820c84cb04141324291887228ec4e2851f21e50836120815d041a294450d420d8482057450f41cf8306) (ReplayFast.packedGroup 6 0x53e08b8af8813b0814170407f800a415200fc103003e01fc0a7809d0529059621d84c30bce15e43038d8709a5027621d860b03a6130c08b811d0172011404e8dbe829f00ac013867103fa39c414480b904d60114082814f18ce02a40b2414f804e0a24135843709e6045c52e9201029e2be414982c31a420adc0b4c1ff1391059673880b9008a009c4d482310c16480457f837f17d501fe00f802b0206407c03f867117c2374c223840d1f7632fc06689e30bda04946ec880f03bd053e24881690a5501fe1578adb005601fa058c027086e115c207835b1c563a04148407f886e115c0748fd5029d007e4d48103003e01fc058804517b102c614a8045016237044da90fd0172033402281651f06095462a8117053902c6022865f1b8501fe1b78e71008a08541ba8d9b00fe39c405c80450cca02c203fc0270512122c21b8d4909e6045c52e852b00fe2be434c90ec842b02e4022837b008a467c1fc848b005a210432f8df70af2134c058c0a918d1007e08182af0736007c058866517c6377422390fd19820e34066832681630e6c058401f873602c421d8fbb0cbe33045ad86751bc2161410a84f3022e0814195801f15f2376c3458d8d1a2e159c161810524d108566608c5f05c231346ed4205822e13cc102843b08aa128c2bc8b79042a3bb423d83a685c310ec22a84a309da1bec2b9838708623ae41c7883302b60b842cb439b804e44143388163004e4414802866519be38640d080cd1c2a10342f64393808a19c45f6438d824a04b42b98dda870f15e4831438185c2486a1bdc65f17dd0dd63328bee86df01146f840bd9dca18dc12f80bc86d7199470c41638cca300205ec0bd02c50da60cb8ae08093023c07f82b700910a06014832d0e4212bc1f0417b808a0d9a081c17b02060114140802b06cf19c46b143578cd2026a081c10302f60d5c1b1c02b0edd0d5e0bd8b31020705ec0818357169200ac33d803086af0d5c22c803b081e009c04c435786ae21fa15ec2bd1c550d5e15791e308b208f6013906b047e18142e58f231ea9047e11e862724d5040e0bd810300561d9c08f802b0ce20d5c651411f855e00fc015811f02bf19d4018411f855e047c01f8d7a823f1034016815f19f6170401b840f02160e344bc410382f6040c43f808b2351040e0bd836d02f621fc01382af102a00dc25a84650206047c0bfc23f02fd040e081840d076506d622381b485231c842db8244807f0a4401f4361861219021afc605248105ee332817a857b10d42d882bc82ff009c3028f23086e115483c84c109ea0a6400c81b102fe1a921aec1b104350d6e2078ed4807f103c22a8997094616047be8e81001e00fc82185d507c21a642108fc50aa205343a88ec721f23b820d0c435081e06821acc2430ee50af684a82bc810b0214825417b935205ea1a3c437099229340dfca3f130505ee0df817a866310846d041a188aa3a040d0429188b60a442078e808523103c26884570b02128c7be83030b9e43e419884d4837f40140df414f88ae10dc2078e2b12f23a0414886c11fae0cdc0a741bf855e06fc33884370202023c1a380b9067a2edc1ac8ce915fa0684672435980562bec19b8ce2868f02a41a38c4d127e00ac6028bed15920cda1aac40f132e38ac7be803f20850d1e0228bef0ada0334207897908ee481c872902e866f103c4bc8e2b086e3df42f38d08837f0abc33881bf15660d5c0edcb8d00562e2a0dfc1bf0172219c49f80cd12760d520dfcd3f086e0cdc1ab81bf03b6042c6748afd068d0d5e2b6893c86ab2fbc0158bec868f06842078ce512f210341c641db9a7e10dc015826b15f6042c2078e2b12f211dc3608487081a076c2558ce2866f0cdc19ecb9d00562e7a19bc107004e10dc206833718162b2c0d0840f180e0e345414337886e00ac564840f1c5625e423b86c1090e076c2558c0481d308c467f81d301d213ba0dfccb30462182c67f81d301d206fa192c107064a1452186c43d079905ee332817a861713e42e5429d8496494c76641d789c2351a0bdc17b0366075c044829d0ce2377417ac58f087a0f4c852429d82f6075c04481b30462409c131829c83af05ec4d4867105ea33045f1802d061a0cda0bdc9a902f60c2c0eb82f5805632fc01582f517c10c2e4d4817b03ae0cf43088fd519120bd62068c030615075e6608be3066e1034601417b82f626a40eb8fd5164a1baa0ebc0891a2e2f8c12183a504221e8c223802d18be108c07b84e7011e226a0bdc9a903ae0bd40bd802b17c2376465f802d068d0bd61aa802b1a2a0e945f08dd905ea3174135810316d90d5668b91931bb9075e4d481d702f60d5c19e802d068e0d521abcfd51a2505ee6ed8cc102f62f8a1aacfd519110cf67ea8ba683af26a40eb833d06a3043c12c433d84623f5467f8259174e344c612830901ee111c01683a085eb02240a28ba71a261d2c61241d78112345c6ed8be3028a21ac1d2855f03ae03dc17a8c5e867708cc51e4337933a2f8a185c671081a46745f042e58e0e16a47b582e51042106479342e5a27e3daa154c1090ac604b47af8d7080af1e3c823805683971254092831a836b11145e240ab87a2072a032c08f009e02ac06d81b500ca1e8214ac0451b790a06022806684f7181411e906884f32e346a28bd4841f353c6af8c371a8a2cdc1d780368133))))) (q (q (q (ReplayFast.packedGroup 6 0x27c43f801f813e007c01b816d008a027c00f807b005601f40458e6906da27bc1b9407d8e4610e408e858923460e7a022c045006e058a022c01f013e00dc03d8091008a0abc03e8d610172101c2ce82d480fb1c8c0158157055e478c22c803b015e11dc4ff881d1076250c2ae807c815f1c8c21c84090c3a16741eb881d1076250c2ae8e210a4502466dc807a80fb11b4242848d242614cc34c8756806f00ac022807b013e007c20482af012201f4045896b1cd200dc04e81cd01722eec67982c31f06041415b8c37022e251a048c4ed00560474683819c80fb150403dc07d013e007c03d8509081219c41be8ca280f7027c0a7807d013e007c03d81c7081200ac0ab870880f701f400f840901221154185807d013e007c03d808b087a10240488455035a00ac251843d047e181481e84c523322c8410f800f061e45fc1fb407b8812024421e807b02aa2de422e803b0946084c447407b881201ec1be8ab280f702bc273886700f602e2057c23f04da1174015803b09460fdc821861c80fb027c03e850900fa027c0a7407d815e027c03e815f003e0f3c0978d7a80fb02bc0b3809f003e10241e1802b02ae01f40c2804d005a06d413888191046207471b82870f6220ec7d581ef215226e48ca81e506f2033c0658b271cc906d6016815708121b1c6be8271012e206431e8874830b0ba45e0407d808a020c0498d4b00fa11642ca887c815f027c00f8045036a21fc1b38581008a14bc20483c3055e128c2e68303030a0134223802d03b6026c2b58683128625348128839106e20ec057881b1c6e0a1c75d83d503de26e423b81e506f20bbc05182c921f2135c43b8a9483b700b4223831b024a2c447d54185879e06120dac045013e007c20483cf005610f40ed81b50cca359422a87db188209c423e8d450202025c40f80370bee396412984a883b700ac0228083012626cc10783571ac9067617f809a82c7027c04d8163003d05b604d8163879e01e20abc445088635f20a7c02b0559027e4d4809e82071c8c31785850c66479429e85230b260d4a052c10502ad027e04f801f029e040c0b1816d08760294915840682db43f430886650679058e118801f013e053c081816302da033401284090356067420390db0b3a20ec0ee8ebb23a906763388c0482db058c0b68407079e145a0b6c43b081230145d785a70cbe2f44603812103a5058e11881630791040e0a7809f003e05b408180cd0c3e2742081d0fd049610240ce84f3022e031c1428ecf0e720b348c592231ffe040a0ced0fd079e2acc04790fd156610ec03c835f073e1c8c07b8bb719cd05b60a7809f003e05b4118802d081221040ce802524023e0c3388c7c833b00b42048841019a3e7c7c1894d0f52157440d83d508ee134c63e8205185905b6118809f029e10ec0b1816d004a2be490080f71566023c5db867119c505b600f809f02c619c44f78c9282c710ec08e8c86829f027c1578fbb029e058c01580450cca06720b1c14f055e027c7dd84ed0876058c022816d09de067604e8bee82db116c22a8bee82c73eec31c809d0725053e157801f013e3eec21d814f0056027405c80cd245627420a7c01f013e058c15784ed0876176c0228fbb0876102404e80b91bf208147c18d23029e31a20b1c2af0ce218e47dd840902c6111c3d487b5107242a47d58a7102da027405c41638c7201147dd840910360f5423b809d0af202e42698f8318cd04ee21d811d1d7e0a8435e857d09da116c2618eed033a174a052c02b0cca301a04fc9a9014901461da809f069641dc134829f0dba07ac0288266814b058c0158639003e102409d80a50ce23b4c138833d103a022441d91950cf6301460681bb092e076a052c13b02c600ac00f867103be27bc7ea80a483bf00ac20481df052227bc1748d3683bf02242048215008a077c4f78d2083bf10244f787db185e19ec0dd413b82c6007c0ef802b0275077e0158409005a078c11e8447008a00ac204867119ba37bc0668f83129a278c63b855d03bd078e015808903c619c470989ef1a660e940fe886a83c702240168447008a00ac3388def0b0227bc58881e31a6508f6338823c840b111c20485a91cae274440c881d1c6e20ec86c416382c6007c10284090cca19c4605827906fa2e7a13cd0a50b1e043c13c4293821e432a102c163003e102410282930cca3b4c1748ce48527007c0b18205081219c4332829304960df421e802d088e102405c845513de2c44251847d04e232547d5881f1e26049433d8e5901ee33b4254857f1d910a4e204837d19d109ae22a84a30c2508162048089040a19c4148866504d6387c1a78d3885230224204821584860852102c089081219c4332820504d7092c10acb4704e10816044802d088e01146fc89ef1622160469c81e39f560cc4108416382c6078c00f8409005a08143328214847b33744208e12842b337c4208e1483fb0e0c63b41e3803e08140fe8163008a37c401684090cca337c5888fab2216049463c81e3019a15744a6420581120f3c338836b23260bd20fec447088a30020efc12503c5040e01687a90f6a26e490581ee81db0afc734406788aa3cf408e809c803f007c0338363003e2cc4033c01f0206019c0158045004e19c40764067808a2b6c033417f88aa08f40bf4103803e040c0ef802b0a11077e00f81030559) (ReplayFast.packedGroup 6 0x27e47b38e390a3a26e4037861309be04d409881e5019e023c08085fb00ca1fe40d3903683930bb420480b305e504ee6a28b37075a002a037cf671c7242a465789b8806f01bc09d8037074e1304044840b06a20cf4221810103761c041064037908604ec03782af006e0eec205833f052e07ca01bc02d1cb6102c40f8e59039211f419f82970a16002c117832b0112046c123858b006d07261a881c8852f04dc83941c987860cc404784e90c16098c118825901ee26da09dc06f02760e843ce83a6827701bc421840b02760464336829706cd04ee336836d06ce0cfc254406f908601ba02dc43b00c6016c52e805d024204640ae9175072e254a037c06f055e07241b783b305de10ec22b84b50b0e04ec224802513de0b62224c4cd089112d61b684b1881619b20e4c1c91f760e8420584b483933eec228840b0cda07221f5c6171f3d01be1ff82af08760fac1b783b30cda0db408e8f1d05b212c41ff8e57103238dc08e8587087604ec06380310eb201bc92743eb87fe0fac25a8fbb074112d621d8f831f3e0cf43d4811710362be472b82de87d70ffc226866d1f76072621d860b1faa098c85381d30592002c08b85a90456072209dc4b509a618241f540b38b0210ec08e813b0166130a271cb2511fa0e0a26ec3a709020cc215ac04d09ce049c15a44db8cde00c21e5c08f01f20f2a209c3c3009a0afc1798331006a0ff4209808f084b20642128796832f19bc1b541198232065a0c3c819030d13661ba800b040a0ab226ac42113f113461a88352898710ec26144cf8cee00c2266c321061d12c618782d909621aa2264c7030e0e0ea2260c38d10860dba25bc5a10b460b820f6cfd505d5056e276845b1dda257c2a9874d0c8a07b40ad44b589e610c216dcf7905b6340a258ceb11cad09be78c87070e3609ba256c185001512ae054833c895308bc00544a79faa0f22109ca771cf606ac10980b8893b19841e841f383e60c3a22fc0c7061d0466093845e817b02f408c449784921492248c65b0735120e931832688ff031c005446f8c5a1ed471142398f9202b209fc0270c0a08fc152820b027d02e6302823914ee39ec0d59069070a02e2236c3c308de02343de846c88f716a47b5822b09c50056752801488f3031c1b143e58c0a08fc2628f58829f1814260814f08f10a0636a8280866b042c1f2430d9cd20c32172c22b05c9059619a8164848b1a6c1224479847238f200ac27d002905ce34d8172835f06bc84f431f887a472a16ec4fb063d09ce27a827283db0b740f6447389f626f2122c691048907760ee904f03c111be1e18453009a17e423744718cce0f32237d1811ed511b67fb82d8832f065c1d04465819a1192235c0c7037b045c00584630379119601681fb20dd118e21d82c30d7e1b148fa445f825a0cf2227c40b156d029e093808f014d11268b7800a888f02a41a9444583f641b2120c22b048100ce0fd82c8803f007c0194307803e0c1a152c01f05490e5e00f83968887007c8e84441803e19e2030c01f00c110fe00f85f48873007c4d24435803e3832215c01f15b1109e00f8b6a882b007c5b1400b803e002a206c01f16c9102600f8b5c880f007c66b4403803e2dba200c01f16cd0fee00f8af487e7007c56143f1803e15da1f7c01f1a550fa600f8de687c3007c70343d3803e383a1e8c01f19a90f3600f8d6c8793007c6a843bf803e35ba1ddc01f1ad10ee600f8b1c876f007c58c43b3803e2c7a1d7c01f1c010eae00f8b608753007c70243a7803e37fa1d1c01f1c150e8600f8cd28737007c6e54393803e36ea1c7c01f1b8d0e3600f8dc88707007c6e7437f803e32e21bec01f17b50dee00f8b5086f3007c6e64377803e38221bac01f1c050dce00f8e1086df007c6b5436d803e32721b5c01f19b10d9e00f8cd086c7007c62b4357803e2e1a1a9c01f18dd0d3e00f8c708697007c614433d803e31b2198c01f18d50cae00f8c72864f007c631430f803e30e2185c01f1bd10bee00f8de485eb007c68d42f3803e378a177c01f1ab90bb600f8b5e85d3007c6f542e1803e343a16fc01f1a510b6600f8cf485ab007c69742c9803e323215fc01f1a4d0ab600f8d2c854f007c58142a1803e2c1214fc01f17f10a7600f8b96852b007c5fa4291803e2eaa142c01f17e509e600f8ac084d3007c5f34267803e2fda11ec01f17f508ce00f8bbc844f11542768430842b08cc1534213869a0bec0ec41038872040a01bc3b5006d083e21e860520d62de409141ef8e6e3e820bbc43b02ed072655980ff011e222439f87eb0fa207243dc800305b105de27981ee814f05dc75a80a6840b08ac23e810b05c907f61da82311f6507be08b852883d710ec10841e3a04e270c67f41c58bde07120efc1ab046e0b7a0edc45d023d034e12f80d2839b16f484f9042838b155c2aa84f50389071e3ac8030830b209c0c241c589ee0a020dac6bf0e6d067627a82f2830b022c113417b9f02012a0b6c11b217d058e21b845b0b8206ac11b84ef09ba0a620afc2510b6a0dda0abc08321a9053e27c8430825f12c41fa40cba4b2070a05cc1c5211102be08b84f312ae297204fc43d0fd1007e33f801e81231bf41af407d879e01ee8528045821e464c1864037a0ee060476e829f0e5a067a00fc09f1f4a027c00f8759006201ec01b82ed013e007c251817a806f)) (q (ReplayFast.packedGroup 6 0x2ec21b85e708b600ac0a08163054a082c074800b00e610fc383816503ce279a0b2c559068e28aa0b1c135006e058c030414180c2160422d803707560eec01f82f3080a05947ca842f1d6d04d605d813481d30184413803680a710dc013858709160474882896f1f862b4c293805305b502ee0309005006d019619883a7004e37ec0324071806e1cec03840b38b1606040a090f880e300dc03091ad0056018c03883af086e1ab408783cd030a3c74005876507de042c15b81fb203901c609a80610d5a00da030c0e90056078c0158071006e065c03080bb0166103c7be89791b6e38aa059c0a9064d01860cb806301d2022c01580b30a0201c422d8037089a018473783f90176082c152819d00160d1c4ae870706a6049c0c5419d80c6061205dc03701d20baa030c035089a02ec0308323141502ee191842a80c300ac2268035006e02ec4bc848f090e11dc03884370bce38ac22d90171eca16442188b7b09be095403040bb86460d4a030c035089a01a43da8f190a0202ec11d800b00c2451205dc3c5089a013401a80690f6a1ff478c855901ee1f5a059c0e900e2116c01b80b307f62bc41b3836d066e15e42768165049d02ce0cb80bb075602ca0cbc0710e7600da074c03700e209f4157845b033a0fec19b824f078a113401a80e91566072c1b38197048e182c5e941cb886e179c013802b04fa0abc2458d8f12de0a2430d83b11ec106760ce81ca83cf170c0df41cb806e00ac13e82af00e2111c01b81e707f2103c0e541e788b600dc0f38e81066d079e01b80a9064e10140e5cf9f1f061e9c1938e37104a11343378f670576072c195419d80e200dc074c43708b603a205dc07108b6192c01b40b3806e02cc0548330816700ac038845b006e10cc2bc84ed0916363c77684c323f6260c2f386071ec21aec0ce86a480e302cc01b806300e202ec1d0836703ce1d2c55941ed82022eda0f3c437004e0d6c2078979091e115c7408af109320d9c01583d10d4e02c4122905d00160b243b285c30b9e1c1c15b8a910bc62a6a05dc037017612ac1b487b50f9a0b9c26e40bb806e01c42078979091e10dc01580630d4e002c05d82e702120f842068707016209143b282df0b86079611582b702dd02ee01b840f12f211dc1d583a7019a04140589061060e08e2038c071049e0e841b380bb1c622aca05dc367006e018c35384e103da0d9c005810b00560f44383803705921d9411582b702de06fc23b85c30a2602ec425416f94d225c402a89f080e300dc03884ab05ce0792038c02b006e018c353800b03ce0b9c1f0916b00560f8438380cd05f6042401b802700c60b5c038843703e611dc7ea82df04560adc19280ad0f8e1efc4058e37068a05bc7b341f380560f840668401005a00dc1ef83e307f216740dc87a90f4e1f043f68e37104a19bc03491350a5a0e8c12a84950b8a11cc3288741065a090416f41e785e60e9c202866c83cb0bcc1d383cb0661078e1b6867307a104d601584da816700dc56d8037086600ac03180270392057408c80b30116277409a40b3806e009c14480b283bf0c841d041c98916009c6cd92010d4e134c8fb8a5d0d7616140458731048625d20ddc02b073501c6031844d00e101ce005807304520b620d3c9ef0695065e30582630462078a09ac20b054a253a098c3c31fd502ce118829a806f00ac01b839b026a00dc059813082db05b40ef41318ce60f22059c037106a04c41bd80b3071e00b4044835106c6023c27381010c163f541318231078212dc45389b682cb101418b4135826a04c401b802d06fe0f2406685d7071e041c10080430f521e9c3d687cd1c6e209478d90bb06720d8c1c184f90e8a1c7c1588495072626d44a54135826200dc2714131806e0e3401b8131099e0f22098c131006e018c05f8089071e0d441b184390202095c719884b195207f41c14131806e00b41c6837f019a41843db8ebb008607fc10084a705c102fe57480bf06c60196190800a806f00dc032840b16d2109c09a83d101660ebc23e88b9079a02241a88130826b109c4038f83075e05941a9413182760d4a032c03707c20194205845102620f3410089b903ce062c3d48255026e1fb41a980c71e72002c11083ee8263102c7dd83af052e1342032c3e109620f4201bc0370262019425185cd026a1f6c2058843032e0c3c273810120e6083409287010636026a0cbc2af0a0219bc0cb80890375065e2c0830308b610ac195808921f21d141da8181149e046c79f41358946102c40381351566139c0809073041a0494380831b06d5019601b8131136a065c2c0806510860bbc0448351064e19bc0dd4065900e116c032419784e220644128807078600b4026824f229a210c24a836d026a2acc0478d450f2e3e6400541358e3e065a098c3c3005a013409881350fb6069c19888431cb6023c21283ba834f160422d84ed1dda210c15780b2826b069c2058134834f018c0adc45b0af213b477684a3098605940ad4131936a04c40e4858108b6069c4218e5b077620640448825229a12548a5841309aa08420d3c58108b613b44fc8b2e826326d422d802d165e38dc719813509da15e40988eed049e42ec0b28326826b0fac1b34131936a0dc2067c16700cb0ffc1388819104a453424a844d07ce208c3d8881f0f8a00b402683c3050e38cc71b847d0a5e) (q (ReplayFast.packedGroup 6 0x49cc029803f080e031c005810901b21c1c20184bf0c22140401e8edf1e42167415986c302c2057c7b983790dee11f44248737154628240b580e5143900f602984bf080606ac11b903102c649cc012803f080e13e41018151012a02d401e91f906160c64402803702ff10dc1964163835608dc01280c700a6100c25f80d90c2214040bf81dd0d82058a0bfc05300de03620b1c70d02bf10dc0b18f73022101ce029803f080e031c00580d90e0e184428082ad0456136415b80371c5625e43b2859d08ee01cc1188a3f14d101ce156800b056e08ac0848707077e01cc1ca8419068a203428941118b5e04420a9c65b01b1038e1158a6881bb3dcc1ae86a481b7033487b8db281b30364011805301b60d541cd40db807e008c53983d081b3008c1f48053004610d401f910d07a1010602984710869008e01f8053087a036c2298023047e181406e800b005a01045bc80d9035e054c0d88b0104aa01a43db88290bb2166c2ce85ab136a053c7ec815e81b300b411f845300c6022c07584c51602095403487b71d7605fc07180d9100a119417740e387920334071417f8592093c1b68e4106fd057e08482f50726033435c4153887a00fc06e80410c0a2de41af861d0d7613e411f897f029e16fc0b181530e221a9406682a11d520bb20a9c02d0016114c2808e970632087c10e801d04aa03d403481250f723c6c0ca910d05d1010601f80dd0a02018c020414f83160b22091c48306950106091823f087a3b3402f80130081051e44587b50c66202489e40dd818e08fc229843d007e013401680dd1566139c0808147098a398c580837f04aa0f1c8094147807e031c559808f0202139c1fd8605047e25fc21e8053009a018c04581af244e17440a78255028e01a430e835f092e15743da8e7d0f9a0f1c12b837f024a1bfc24f8554829f181411f8b01136e00640d883c50351051e0638ab30202139c21e825500d20d7c3da86fd22e5037601680c708a600fc03180dd0116181411f81af005a114c02980cd06460d2c0a3806904aa2c0400c81b1042e05368868326828f1edc0a1cebb216503760638605047e10f42628e6300be2c040e8821f04aa0e141848069028e1ed42ce87cd1036037423383628047014c031802301cf09447348f13004a181479a8a7704260d341478f20808308540454023807e014c28080631e26048c1288e69004a181479a8a770356084c107825d051e039c844802305a2010206dc43d007e014c031823f0c0a050c06d80251cd23cd413081ab029e022c12e828f03b2115417c827e8287101c063834f01523e5c23e837881b7014c01f8407001604240168605087a033406d8379100a11f41858f9716f20d3a06dc00b055a0adc20184bf02fe065c1858043080a13ac3d440d98592201417a40a9880e02a41a740cf936e036c12a8fce807f00fc1e181530276114c0a1802d019e2dd40fb40cf82a6050c01f8581079a053406c830f0fb6043c17780cf083a3c7206cc15302860f3401f804d027617e41e1845301b1053609d815302860f342fc803f08a60f3c1e1804d05b211040a680d9061d053616c85f908fa031c039414382be014c2c08143011200fc0a982af079e05340c4830d06a5062609d815f00a616040a18189076a197419541898b020224029814302be00fc0a982af029a002c102834b04221074210828d0846090c2158e7904be080c151414d80a616040a1842b0112046c1d6824700be067c0d18423029a06bc87c415f807e160423e80c90312002a064c101011e022408d83ad033e068c09280c90f9504ee01f81530b02014c1df808902be0c2c1ff814302760d3a0a1c0890286043c0f18f4703da0e242f7415f80a6054c1df803f0fb60d3c044840b0275054e7d7803e81b3139c85e87fe807f0674802803f0cb60362039c00b00e61c1c08582b70c4621bc3e187ef194d0366029806f8ce60efa01fc0530a5e00fc25f8403086a054c013904d102a002c037815f055901be1df8201004e10dc85580d90f5100fe229802d02ce14bc33382af007e07cc82682ef076e0ee41e2885d080a20ac3d887bd03ee035c03741f78f120c3a0f9d0050799067601b819d087a12420f1c089076a0a4a0cec1e3079206743da87cd03ee08fc0fc8363011e07cc7ee41f9821e3b3c3c341f7806e19841cd41f3861207cc53b82e083e700b401b804d1b220fe411f8605043e069400c87990dae0f141c941e3811208440f6841f03c507b6087914f0f0d078e24880368353085c127418f83f2095490b4111845a06ac37b8319035103c608880f103ee0c4411a89ed0d0e0b742178f7301e60ae40c741a7834e0d8a0e5c30f04aa07dc16c419d806e3fdc1e4419783fe0ab20c5d263049d0606330830e82db014c0b2c65b06e9058e243927282a70c2c1bb84bf007d00de01b837882833df436b9019044d03be3448699063203ba05dc43d082a1814076823f057e08940fd804b0f521ebc3f687f701760a2c0d28b0a826b19cc21a40e9847e048c0a9829881c70b841c981fb005e010a05dc1fb1c9d01c6071839a80c312742034053805602ec01b806100a62da401f83e900c6009c21b8e25075e101403883ef200a07fc1e689b90f5203642564071806e10dc030816d00a701c401580bb06a6023c1f08061006e014c0f683ae817700dc03081351c4a) (ReplayFast.packedGroup 6 0xb24096803d05b235c43da87b90f9a3c6c16484810696045c27980d704ee002c05282d4807b0b7c164812d00a60ab400282bf054e018c125810320c20b543dc8569065e3c6c1a580a5017a002a011c44f0a6e343200fc4f70de610c2002c023003e00140448abd00fa0172011c05d00fe001400f80d908fa0f84011803d06a603242ae8692807b031c011c07f01b20f8402e847d084e008c00f8005011209f4157803d00a6140400582b7021608c40308353021e321c02c84210846004407981af208e02cc1e987350e7a1c145074061826e10b4043405d803e0014044805d157a299202ec07f000a007c802839a804701fc002801f004601741ac9193073501761f7904d05c1008e1e1801f000a01fc0118089007a114c02e919304860e9410880d9087e110c1a9842307c204dc047802d019d01761e7801f000a01fc011808900f60fba011c0890b1e05141f7400580a60174002806106fe008c1e28355049d008e002801f004600b401e805d01b217e4559808f09ce114c026862d011a1ffc3cd87b50faa06940348fdd04620d82030c03d00ba001406c85f900462acc2738453009a0f0c3fd8186800b017401e8061000a0362030c06100ba008c01e814d00a60d52030c02314e60d8a02ec023023200f4229805d1566228412b405d8046046401e82e7067a01bc12b402380c2007c0118027086e031c005805d021209f4157803d0a02034c04885f90e0e0394200910d05f6103c1ad89791c56123c7b981110eca0b7c51f81e481a7007c029806301860b9c20040c3804e08c43028f230ab2400421b827d055e3d542e58461081e0d6c4bc8e2b0dfe073418c833b043e0a3c0ba8019025d008e03f80d900ba1e74011409185ce0f82030c1530079017601e8153007a007c02e837f00c20f4403fc65b00790186013843707f609f4157805300c6092c60f860506263c8c0d7814f1eaa103c1ad8e2b0dfe073406983191b6a087c166801901860fd202ec0c70016042c00f803d08a6013423e80610742138402e83d1087a01fc048851280ff213c40e902c80bb13841e185f900b9018623e80c70016042c06c82e50592007c12180250c2200f422980611032208c71b87b100fe00b41e78069031e26e203fc47d01b2031c0058061103e3964723855d103200b401e85f90786114c1ff826b049d018672d80d880470b9c1c6400993de0b22002c023000a114c004802389ce17e4229846f011a00043ea9228803f01fc00f836d0046184406c82e706dd008e011800b003e01841e6803d0bf20db4072815306dd039620b81d71095018601e80530cc2018415480d907c10256789843d047e18144c8803f912e423431a401f80fe007c011800b007a114c0268063079a00fc085802d087a0dbc27084cd021e0bc403487b5047e03ac1e383c8803f008c005803d08a6018c30885f90e0e025401f810b005a0dbc00f810f01de38dc4c380e481df0dbc0858611109648f401840e587660abc01e84530a02013471b889900d20f0c465825501de0f243a381e6812b198401e405da23e21e200fc4e1061e007c31286ab07860f1442583c905de07c4289402380ba00f4011825b012a031c0728ab301b222dc1d040e5818e017401e802304b603941a9803f116e0f82072c11b018e008c21e825315be156401f80e5088600f4229804d067a0e347fb8101078e1ed2072c03d04b622dc0d34095818e025206bc115011628c204ac05d01b2059c01e80230232368c3da87cd00ba03640b381190886402c173833c80ff199c01e405d807a1984011400980123f7a011c03d0046017408a811b061e0db4047922900df1f443dc818280bb0b6401e8453009a3c4c12683cd079217e41e1805d06da00fc1b7802d02621f943de81cb00d1017616c824d07920f0c01e8f13079a17e422982b508bd008e037802300ba0dbc08d82e706d901be0d9803d00c60f340638185061e0f24273847d08d90176129855913de0f2201ec05300ba0d3c063805300fe0ab40378435001600f4203805d069e043c85283bf03f6042c11f8073844a086201ec053007a0b9c1bb406f80a600f41bb807300a601fc02e834f018e1404037900509b20de201ec05300ba00f41a7407f80a601741a7807f007a0dda03fc07f00a601741a780d7012a0e940838406812b014c02e834f080612fc03183bf012a101c078843e81af01fc06b805300ba0d3c1d2807281af1844029805d069e100c25f850100c60efc04a8407021e03c411b81ab1e3a002c211870704523e8483489e5036a3c8204ac05300ba0d3c132847e80ff014c02e834f01b210d41bb8f13021e01ce173840680bb014c039837700ba095445b405d80a6023c080807306ee1cfc3e887b908a20174273804d245e01fc20d40738276014c203812709ce402c3e787c301ae02a4512837880bb014c0478101055a01745db837680bb014c27380d702760364203812720161f3c40e8621015200da01ec053007e101c06c8501018e002c3838109007a0ab4039805d08ee131c172803707b6123c16180cd0b460adc4d7405d8016014c156822b0c22136415b80370eca06fc0b7403d80a600fc20380c70016042406c8707080612fc308850100c6009411b81ab02c649cc01e83bf072a08a404a90690846022c02e40959dbe3c8436181611ee607bc77a403d82c6)))) (q (q (ReplayFast.packedGroup 6 0x176333837880b704cc1cd405980b2199c09a4059879a196c1df405385fe00ac026c67d0cde0f3201fc0050b3a16a4715837c806f0014337823c805b00ac1df82d924c60bba00fc55d0191005e27c815508ba00ac5e6855b0afe0e2407a8017087a3bac0d68750803700ec22c840f01310046002847d06f900261428005800a19cc0084005805a014c1df8037000a10ec004805300c60abc1bb857909da115404e822709460e1c0a080890036007c2f440378012014c1bb80050022014c3088063061600dc1bc8e25039202a201bc01100a60ff42d083d710461ec47cf8fbb080d0016029800506ea00b632d80108037047492b84c7225500561158c4280130014004816d0021002601f8037002a014c00484b1080d00260168011006e0f0c21d80150a5e014c2fc804d00120dac39e801b0016016c381811715f20b2423182b7045611ec23b823123ee3a74535401b802217e43f2801a8013013400885f9006e00542c28059001645b40044059806e10ec00a801100b6045c02c8af90591016e1e184510a5e046455981930c490166269817708ee1bf423d404d896200da01fc0150a5e004430880630116016c012801500a600b401f83bf080e0ab4066844520c100fe0168011006e0f0c2fc87e50302009400a8063011614bc05782cd016e00fc1b682d9019a11aa01bc0150a5e0044031804d0116016402e8661006d01760088611004e016e0e3805a809b10ec00a852f00220134336906107f21ed48cf87cd09020d8c08b8af905c208c4063800b08c61b92026c0110c22018c1bf80270512002c0e481df1565005602f804d002a016473880be80b314bc0088053077e197402e401580be00b400a801100a60f0c02c83bf22420c3a02ccfbb009b001402f83bb002a14bc0268065071d01360168015000a0cc404784e9026e004402983750bf2017c1dd8451009a0f0c312808d046203dc3ea87a1190e03840d284231e910056297801100a6184402c8067002a0182033c0590a5e00440298611000a2ba41d2837507520afc39e806900ce1a2411880c70e9e002c39a822b14f901a65748011099211fa033c005057e00443088231018e002c39a82c3060e038a030c09b0022014c32e83be80bf14bc00880530c22005202ec0110c2200c202cc52f0eb200440298611000a00c45748164807f19840084035820a0adc4fa89e8804700fc510401d9d26002a008c0230022007400280590f6e3aec01a8367005a42d202cc005003a00d41b3805306ea114c885906106620e9c27c85cb08aa010688682f2806b08fc01a858f0ee6132a01ac23f00a6001400e83750366018c1dd825b03f600d408d800b007a0c1c1128a5f040e288201ac053000a0dd41dd8559089e0e3a00ec43d00a606cc031801d006a08fc02f808b00820e7c2798d0705fe0dca020c605047e41ac009821b00c6095421e805f011615647678453073e13cc7c481f91a0e049403582a50f6e01e475d818d137100d60d98121007a25fc302823f006a002c08b811d01ee007421e805300c60adc02c834f08560c3c11283950082051c08c8067064d0166090800b056e06cc01e823f006a045c08e801d00c6049c02080590116254202cc3b312fe014c031838b02ba2c0403381a502720bba020c225072a285c32a8a62807b423444b831e806b04840058117023a03dc00e843d00a6018c2038af107f60db455982b704b60894047909d074213b4033824f11161ed43e0823f0c0a021c0a3847709360e5a00ed0fd003a00f408b8ab30242002c1fd8053080e09f415781b300c600d40ef403d803a43f4125827d055e040c1b583fb00a6101c0d980630ab201e401ac067029d0076125827d055e43f400e81031d26014c0668373006a06cc00582b7020a0e64053834f08c606f417e89e8806b014c07b8121022e002c1a782b70732029a00ec01d006a1edc01680cd028500760908117087a014c031801c806b114c1258c1f1d9e004c832825500d6421c165401d842a00740d8835f04fa0abc87e87290e2e146c28f85210b9600d435282e305a6035452b403582e611d42508460802300441188040802300141d78053086a114c5b480230366018c01a8353022e4804063855900220e6c87d8739062a04940168fab0f6e3aec01e83d1019a06f40dc91ab013a497a01ec053000a0ebc5748787002a0f3201ac005075e014c21a8023006a003c013839b007a0f447dd83cd1b220fe492f86d7002900f604780f91f062edc1fc925f0dae0f8201ac005075e023c029843508a6008c8b78c49001603dc08e82b707a2442c3e48db2804700140118053007a0ebc21a802500b20f4411b920106a6060c011803d000a0ebc11b802524020d4c047843b1e3a03dc0d5805907a22da402980630f6a1edc3e087cd1d7629841f0809d07d200d406d4059804600f40029221075d00f60298063007a039c005403d868239a4012805300c60c7401e8089017100f673d825500a600141ba8453005a01a43db8ebb04c20e3c73a8366804700f4002806300a60ab415383ef05420afc03382f524de0a9c150805300c6001415f8067055a43f4712802305b100f60028053055a0fbc16f82bf007a161c87e811d05b201641a591ad089e0b8202cc43b0642023c0058c110e5e094c184852902b2470201ec005057e0b7c02982ad00c6) (ReplayFast.packedGroup 6 0xec22c836507ee07a41fc84b900ae0e44025801906da16e4164404b80420074022809300260d9c1dd80cd0175011e15280070116102c2088019060e28ba020c02b008a03b48f1804a805b008400e80450126004c18e858d008e0ef401e810c804326a4022401d808a26a4022809300e9006e0138045087a00ac00e835b08b2478c2078a01057a006a00ec02b008a0214009831d003a0efc1008261047e00f410582ab05590076013903d008a020c00e805500560114042843d0096008435785b51a024122010c045010a022c009831d0eca082c1528021056e2884112802c803b00ac022808500260c74789876504160a9400e80cd020a262c4e48f7b056e272c1ca82d88043443417a4013808a10f40098085004e002c1298d4b07da342c194802101ee00ac00d8041130618c43018601009627dc80b404b85da0ecc29b8402808300ac00d85b5003a01040158403069e0dd425f80a903b60dda020c5b5054a00ac00d812313ee01cc214845d00ee1784020848707be03341fc804b0f521f3424087f505f501ce2da82a5011e0104348807308ee0232047c695090e02361ef80cd07f2012c3d487cd0902443408f82fa80e701cc0669137011e0bec202817a80831bfc88682ec803b053c2034013803a004c005843d0e32180c12986350b3a00ac02280730d12010422c84310df2422a039c45d035901060228d4b018e01ca009c01d0016094c1f6801303a1007600e8605008102060038019049e11f4225802f07fe3fec04b8495002e2aca020c041001501ce003881700e60d9c17984dd019a1f3c75d851c80e7001c00c84431566093c1d08101029211f401783ff0cb214d47fd4041808a352c03980c7008a10f4020845912d204ac7ad8430808310f40158087008a020450c808b00320102045c36d0a6e093a040c081010f0dd400c84068103053c00c82bf24c60bca039c0c7008a10448f1803b087a3c442188d4b005601cc27a923309461a5c043888d1cbe410c2c88081059e1a942a180b70d6a135a043c43d04a618c2039c03b09fe21b434686a3060a1bbc2ea838101010116008802b00f1004632d8063008a004411f808b087a398c0364011808a196c0318639002201a40128f1304a2084a008c65b00c608fc022805f03f606cc038801100f6043c063800b021601ca008c65b00c6011402f81fb00e218e4043800b102a046c009802700fa0044080808f0c0a09ec10f89c706122cd47ee81c101bd021e32d8063008a017c0fd81b300e210f431c831d044a0adc302813f004600448348087034a032a022c65b00c610f4125808d0112321c826858f00890236037865b00c618e4038843d00ce0234036910d00ca068403580a9018601ea038c65b00c610f4046800900e243f40368027091201a4931910500c901c6004865b00c610f4033808d0c72017c6ca806903f601c40068587012a2cb426981770c0a002c242848d0e2e089415b823f01ba081c01140958cb6018c038807b1d26017c6ca8069001603fc04a400d811601bc737800c80e3196c031843d023a365c036401f80fa16a4008820509ce227c080800b00de007c32c406d801a01ba02ec3ff00da1472006c00d020a03e400580c700f500360038019001201740d980cd001a045c063800b037a118c15b920301aa0c040b4400d800e0064004805d036601ec00687cf0f8642e407d8477001647ec09085a500d6057409489c1078204841a482490b75003602e848100d6003400585a523f611dc1ec90b8801b1204035808f009e033403383c301f61f1440f809900ca0ffc01783d7001a06dc024405d80d2033403383c300e211dc8b6802500ba002c03d8193009e023c04d8d8f01321bf403283ff005e14743d487c11012206c3cc8db3034a0acc052809d0612186479082371e660a3c045409d8686088c04e40a5856600941ca805f0486027683d81e0813701ec047800b03260334035815d090204a43e78e330f861f7c6d98547072a0ccc02f82430136266204cc15b013901c6034807100ba01ec85c91370f8a01ac40f815b07aa0ffc032407180d20334033805d00f642e489b87c500d61eb404e851d00c90176012920114ba090c0454043844a0cd200cc79d000f01f4052805d000e0b84780807c800f01f44d4800700ba0f22003c00706fe010c305807d04ea06ec1e4823b018e429c7d48f9d06c60e3c0d2801906123eb40928fe90fa61fcc0c840438c1601f413a80c7214e0d8c07e838e800f01f4052837f000e11dc0058003856e041411281fb019a000405681c30f8a000c3d68042800f0dfc06680990016029c1e480b300e20b840fd82b70002070c001800700863dfc9304001819a1fc43f987c50f5e4984000804280e30f241bd807d1e0203b403840b387920dec03e8229044a0e6c07682e081330264057c0a7079102661bf8099071a11e40668481025203e40be80a91c660e741c787df07060484393915502f102a62b1819a814f26a403e409980fa0264052c9a90791026e01281ab016a0bdc06a83011e61026602e80990706484403e40998cee19ac0dd8378812318442674005800a3e9a046c00507e501fe002813c80fb00141be407b800a0d5a03cc005053d01be002829c80d7001414a4069800a0a42033c00504f10196002826880c700141334061800a08f202fc0050465)) (q (ReplayFast.packedGroup 5 0x964007401d8122017a009c00f005619bc03140118056018c1158fd500d1003e0088078800b003c02280630026003c0228063079e000c007801100f20d4403d801d09ce003c03e8089002201e4022806300ce140400f810100d2090c0a2805100160014106401d801e002403885d700f1003e4c78fb1001e0efc000865b0799003e4c78667001e0dcc0008ea4801f003c157898f0cce12fa007c00f005a0072007cfb1003a128c00785830eb2052c0b3852f0042008c152820b082226d45248a13148629041f8886310c222143ec8519058a0b1c03f4023886e003c7d88021003a128c0a585831c9a263c22e80290976008a014c20b07ba3b040ea40219f62007425284a304e6003c0a585831c9a263c22e84b90dba12f4152820b005226d401985f3084213dc01083dc8067117442640299342290405182c1145d00760a585831c9a117400e802280431bfc02c401d8296160c2aa874908ba3934068400f804200a400782af106a09f401c400f803a003c016c4b30296160c726845d004500a6014801d001e00842348541092500a60a585831c9a117400e800f09661a3c011c08313bd008600e848b003a003c4c784af20e2123c25184690296160c726845d004607143a1874905021c84352842323a608242ec82cf1dc50076007814b0b0639344c7845d003a412413984a30042008c0e2874302fd008e51984bf14160eac20489e116d1008600e814b0b0609cc01490491c9a1174783896f0e861c84157867316d100764c78fb102e200e402d400f82ae160c0a5845d0aa61084007808313b9006e177830f078a3ca200bc40f21560192009c07d200a000e339805e8003000400d8013063a011411f89a9003a00f40018167003200840168023002d00b63028013063a011421e845d0a0603a42184023872a008c1a5817d05bd008e1ca81fb044a059c18e82b7006a0664510402185b20c3c1dd854101f60dbc8f987be803b1814009831d008a10f43c08e6880070114000801b00260c740018083002f027c81a83e48007004c18e8045135208fc302843d06da0b2401982b7044a082c01140018036004c0228093000e00740108017005a1bf4000836d07f60d9c1d084e108fa042c2898853109e1fcc3e180ed0076010c1644001803601140498019003a004c01083bb072a105400d80450126001c076804b00760afc18380010006089405540178056007400d80450126001c21e845d002e13e424a84a30862021c2fb808106ce0bcc066805c805b08fc016403b80660064503403380660db2016c01b003a00ac0228093010e00840038013063a09b418f8041005a00f41059043008e) (q (ReplayFast.packedGroup 4 0x8e004803080430024029401f9692000a00ec003001200e200cc0090799005e00483be802b00241dd401380120dba008c00906d9003e004830e801b09d4001400b85de00264d48003803e003c0158063006e0044034801300560034005806f03fe000c004843b00da0334013910503920194060807b005e0122006c003001210ec090800d00da009c14440138006002421d80c50056018c03485a303fe002c00987f30029004e0018009087600ac03187af1042396c03e8e7100be3e540e7806480231d640158031000600248b6802503d6090c0449201013601ba001c003001e004408d825900220014007802b003a018a008c011003201ba008c06f00061a9c03d80a900d6000c0098061001e2c940c24003801e00847ea80690042008c03e8003200a01ba001c00f00160084008802300fa000c07b802b00c6007c0358563082e09bc429884f0f521fcc3e18017007e25e423b81f4803f007c0104023804601bc002806b09c2000c07b800f0056018c00587070419008e00180f7001e00ac031800b0e0e004c03080290041007e0098061164a003a001c00f0056018c001802300fa002c00f806f0212003c01580630e0e004c03080299cb6207c72c8aef164a01aa011c00f004210dc0e94021801e00ac0018062803f003c01580630006) (ReplayFast.packedGroup 3 0xc339800b000200241e9800d000200240028007086a007c00783e8800f0074003400d801a0282007c5370005002e3ac80208007000c000801c8007000c00880050013000400d4003815e005c009801f001600bc0118015080a06e43d487a70f9a0064007804f1fba002418481a50005006639d80138056008c00a82af002602a400780190016103c05880248033004c0178023002a02a4007856309c200ac00c840503721ea478c868508fd005e00080170cb60062011c0010036044c00b910d1652002a00dc02700450026004801a804f00240264003967e000a012c2830005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34130 : (runProg 6 (evenMask 217) (s34130,get4 s34130 0) p34130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h38 h52 h56 h68 h70 h74 h85 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u6 := (R u70 Z247 70)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34130 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 (R u4 Z1008 4) 52),Z5146,(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,⟨(R u52 Z1824 52),Z7161,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2732 101),(R Z7805 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3858,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u56 Z1205 56),Z5587,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u10 Z2137 10),Z7395,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u10 Z678 10),Z4548,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1428 91),Z6362,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,(R Z7514 u104 104),Z2329,Z2329⟩,Z3172⟩,⟨⟨Z806,(R Z4869 u8 8),Z806,Z806⟩,⟨(R u91 Z1585 91),Z7056,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2468 108),Z7685,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5314,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z7306,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,Z7847,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z472 10),(R Z4007 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1252 u120 120),Z5710,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2198 108),Z7429,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z717 70),Z4669,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1502,Z6470,Z1502,Z1502⟩,⟨Z2374,Z7536,Z2374,Z2374⟩,Z3197⟩,⟨⟨Z828,Z4942,Z828,Z828⟩,⟨Z1629,Z7081,Z1629,Z1629⟩,⟨(R u52 Z2553 52),(R Z7709 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3327⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3696,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1132,Z5373,Z1132,Z1132⟩,⟨(R u37 Z1959 37),Z7341,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2813 56)⟩,⟨⟨(R u91 Z555 91),Z4140,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1357 u74 74),(R Z6138 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2261 108),Z7451,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z753,(R Z4751 u8 8),Z753,Z753⟩,⟨Z1520,Z6522,Z1520,Z1520⟩,⟨Z2411,Z7634,Z2411,Z2411⟩,Z3239⟩,⟨⟨Z901,Z5067,Z901,Z901⟩,⟨Z1658,Z7113,Z1658,Z1658⟩,⟨Z2592,Z7738,Z2592,Z2592⟩,Z3413⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3758,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u85 Z1177 85),Z5431,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2009 u104 104),Z7361,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u56 Z2863 56)⟩,⟨⟨Z644,Z4332,Z644,Z644⟩,⟨(R u91 Z1390 91),Z6282,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z7478,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨Z774,(R Z4802 u8 8),Z774,Z774⟩,⟨Z1545,(R Z6606 u104 104),Z1545,Z1545⟩,⟨Z2438,Z7655,Z2438,Z2438⟩,(R u56 Z3269 56)⟩,⟨⟨Z934,Z5093,Z934,Z934⟩,⟨Z1761,Z7134,Z1761,Z1761⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7768,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3599,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1037 u116 116),Z5163,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u4 Z1831 4),Z7166,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u101 Z2740 101),(R Z7810 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z393 70),Z3866,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u56 Z1219 56),Z5601,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2148,Z7401,Z2148,Z2148⟩,(R u121 Z2931 121)⟩,⟨⟨Z687,Z4568,Z687,Z687⟩,⟨Z1447,Z6390,Z1447,Z1447⟩,⟨Z2348,Z7520,Z2348,Z2348⟩,Z3179⟩,⟨⟨Z814,Z4904,Z814,Z814⟩,⟨(R u91 Z1592 91),Z7062,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2477,Z7691,Z2477,Z2477⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5321,Z1110,Z1110⟩,⟨(R u101 Z1896 101),(R Z7312 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2796⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4040 u8 8),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5737,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2214,Z7435,Z2214,Z2214⟩,(R u57 Z2949 57)⟩,⟨⟨Z728,Z4688,Z728,Z728⟩,⟨Z1506,Z6482,Z1506,Z1506⟩,⟨Z2379,(R Z7541 u104 104),Z2379,Z2379⟩,Z3201⟩,⟨⟨(R u65 Z859 65),Z4955,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,Z7086,Z1640,Z1640⟩,⟨Z2560,Z7720,Z2560,Z2560⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3722,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨Z1136,Z5379,Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R Z7345 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2847⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨(R u27 Z1377 27),Z6160,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),Z7456,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z758,(R Z4758 u8 8),Z758,Z758⟩,⟨Z1529,Z6532,Z1529,Z1529⟩,⟨Z2420,Z7640,Z2420,Z2420⟩,Z3247⟩,⟨⟨(R Z908 u2 2),Z5075,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7118,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2600 52),(R Z7743 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3420⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3764,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1183,Z5441,Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z7368,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2867 56)⟩,⟨⟨Z654,Z4432,Z654,Z654⟩,⟨(R u27 Z1398 27),Z6302,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z7486,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z780,(R Z4829 u8 8),Z780,Z780⟩,⟨Z1550,(R Z6618 u104 104),Z1550,Z1550⟩,⟨Z2445,(R Z7661 u104 104),Z2445,Z2445⟩,(R u56 Z3273 56)⟩,⟨⟨(R u27 Z951 27),Z5116,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1787,Z7139,Z1787,Z1787⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z7774 u104 104),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u68 68) u116 116),Z5193,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7293,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2753,(R Z7817 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3876,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1235,Z5615,Z1235,Z1235⟩,⟨Z2160,Z7406,Z2160,Z2160⟩,(R u121 Z2935 121)⟩,⟨⟨Z700,Z4588,Z700,Z700⟩,⟨(R u85 Z1481 85),Z6452,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),Z7525,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3186⟩,⟨⟨Z819,Z4912,Z819,Z819⟩,⟨Z1606,Z7070,Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R Z7697 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u70 Z1124 70) 85),Z5343,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7318,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2802 u120 120)⟩,⟨⟨(R u27 Z522 27),Z4080,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5776,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),Z7441,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z735,Z4708,Z735,Z735⟩,⟨Z1510,Z6489,Z1510,Z1510⟩,⟨Z2386,Z7552,Z2386,Z2386⟩,Z3206⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5000,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1649,Z7092,Z1649,Z1649⟩,⟨Z2584,Z7725,Z2584,Z2584⟩,Z3359⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3746,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u70 Z1140 70),Z5391,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u37 Z1973 37),Z7351,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u108 Z598 108),Z4255,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1381 91),Z6250,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),(R Z7462 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z763,(R Z4771 u8 8),Z763,Z763⟩,⟨Z1534,(R Z6540 u104 104),Z1534,Z1534⟩,⟨Z2429,(R Z7644 u104 104),Z2429,Z2429⟩,Z3259⟩,⟨⟨Z920,Z5081,Z920,Z920⟩,⟨Z1726,Z7123,Z1726,Z1726⟩,⟨Z2639,Z7754,Z2639,Z2639⟩,Z3446⟩⟩,⟨⟨⟨Z332,Z3816,Z332,Z332⟩,⟨(R u85 Z1188 85),Z5452,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),(R Z7375 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R Z668 u69 69),Z4468,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1404 27),(R Z6318 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z7502,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z789,(R Z4836 u8 8),Z789,Z789⟩,⟨(R u27 Z1559 27),(R Z6626 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2455,(R Z7666 u104 104),Z2455,Z2455⟩,(R u56 Z3279 56)⟩,⟨⟨(R u91 Z977 91),Z5125,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z7144,Z1813,Z1813⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7785,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5211,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z7301,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2760,Z7840,Z2760,Z2760⟩⟩,⟨⟨(R Z455 u74 74),Z3886,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1248,Z5644,Z1248,Z1248⟩,⟨Z2188,Z7424,Z2188,Z2188⟩,(R u121 Z2939 121)⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨(R u85 Z1493 85),(R Z6461 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2362,Z7530,Z2362,Z2362⟩,Z3193⟩,⟨⟨Z823,Z4922,Z823,Z823⟩,⟨Z1622,Z7076,Z1622,Z1622⟩,⟨(R u121 Z2529 121),Z7703,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1128 85),Z5363,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1939 101),(R Z7335 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2806⟩,⟨⟨(R u91 Z546 91),Z4095,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1351,Z6110,Z1351,Z1351⟩,⟨(R u108 Z2257 108),(R Z7445 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z742,(R Z4734 u8 8),Z742,Z742⟩,⟨Z1514,(R Z6501 u104 104),Z1514,Z1514⟩,⟨Z2401,Z7564,Z2401,Z2401⟩,Z3210⟩,⟨⟨Z888,Z5060,Z888,Z888⟩,⟨Z1654,Z7108,Z1654,Z1654⟩,⟨(R Z2588 u116 116),Z7732,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u70 (R Z294 u69 69) 70),Z3752,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨Z1156,Z5409,Z1156,Z1156⟩,⟨(R u101 Z1997 101),Z7356,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2858⟩,⟨⟨Z621,Z4296,Z621,Z621⟩,⟨(R u91 Z1385 91),(R Z6264 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),(R Z7467 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z770,(R Z4789 u8 8),Z770,Z770⟩,⟨Z1538,Z6558,Z1538,Z1538⟩,⟨Z2433,Z7650,Z2433,Z2433⟩,Z3264⟩,⟨⟨Z930,Z5089,Z930,Z930⟩,⟨(R (R Z1737 u2 2) u38 38),Z7128,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R Z2645 u116 116),Z7760,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3460⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3835,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1194,Z5463,Z1194,Z1194⟩,⟨(R u10 Z2124 10),Z7386,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u56 Z2875 56)⟩,⟨⟨(R u10 Z672 10),Z4520,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1424 91),Z6338,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z7507,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z799 u8 8),(R Z4859 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),Z6702,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2462 108),Z7677,(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u56 Z3284 56)⟩,⟨⟨Z989,Z5138,Z989,Z989⟩,⟨Z1818,(R Z7150 u104 104),Z1818,Z1818⟩,⟨(R u37 Z2703 37),Z7794,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,Z5147,Z1016,Z1016⟩,⟨(R u4 Z1825 4),Z7162,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u101 Z2734 101),(R Z7806 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u70 Z381 70),Z3859,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u56 Z1208 56),Z5591,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2138 u44 44),Z7396,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2915 57)⟩,⟨⟨Z681,Z4556,Z681,Z681⟩,⟨(R u91 Z1429 91),(R Z6370 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,Z7516,Z2341,Z2341⟩,Z3173⟩,⟨⟨Z810,(R Z4883 u8 8),Z810,Z810⟩,⟨(R u91 Z1586 91),Z7058,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2471,Z7686,Z2471,Z2471⟩,Z3297⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1095,Z5317,Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z7308,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u10 Z475 10),(R Z4008 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1253 u120 120),Z5723,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2201 108),Z7431,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z720 u74 74),Z4672,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1503,Z6472,Z1503,Z1503⟩,⟨Z2376,Z7537,Z2376,Z2376⟩,Z3198⟩,⟨⟨Z829,Z4947,Z829,Z829⟩,⟨Z1630,Z7083,Z1630,Z1630⟩,⟨(R u52 Z2554 52),(R Z7710 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3331⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u2 2) 4) u8 8),Z3706,(R (R u4 (R Z162 u2 2) 4) u8 8),(R (R u4 (R Z162 u2 2) 4) u8 8)⟩,⟨(R u70 Z1133 70),Z5375,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u37 Z1960 37),Z7342,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2815 56)⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1358 u74 74),(R Z6140 u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2262 108),Z7452,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z754,(R Z4752 u8 8),Z754,Z754⟩,⟨Z1524,Z6524,Z1524,Z1524⟩,⟨Z2412,(R Z7635 u104 104),Z2412,Z2412⟩,Z3240⟩,⟨⟨(R Z904 u2 2),Z5071,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7115,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u116 116),Z7739,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3415⟩⟩,⟨⟨⟨Z300,Z3760,Z300,Z300⟩,⟨(R u85 Z1178 85),Z5432,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7362 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u56 (R u52 Z2864 52) 56)⟩,⟨⟨Z645,Z4348,Z645,Z645⟩,⟨(R u91 Z1392 91),Z6284,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2281 37),Z7480,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3110 57)⟩,⟨⟨Z775,(R Z4803 u8 8),Z775,Z775⟩,⟨Z1547,(R Z6608 u104 104),Z1547,Z1547⟩,⟨Z2439,Z7657,Z2439,Z2439⟩,Z3270⟩,⟨⟨Z935,Z5096,Z935,Z935⟩,⟨Z1763,Z7135,Z1763,Z1763⟩,⟨(R u56 (R u52 Z2653 52) 56),(R Z7770 u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3603,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z5172,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z7170,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7811 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3868,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R Z1222 u8 8),Z5605,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2154 108),Z7402,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 Z690 10),Z4572,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1469 u21 21),Z6449,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2350 u38 38),Z7521,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3181⟩,⟨⟨Z815,Z4905,Z815,Z815⟩,⟨(R u91 Z1596 91),Z7065,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2480 108),Z7694,(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z1113,Z5325,Z1113,Z1113⟩,⟨(R u101 Z1898 101),Z7314,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2797⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z4044 u8 8),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5751,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,(R Z7436 u104 104),Z2222,Z2222⟩,(R u57 Z2950 57)⟩,⟨⟨Z729,Z4692,Z729,Z729⟩,⟨Z1507,Z6484,Z1507,Z1507⟩,⟨Z2380,(R Z7543 u104 104),Z2380,Z2380⟩,Z3202⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4979,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1642,(R Z7087 u104 104),Z1642,Z1642⟩,⟨Z2573,Z7721,Z2573,Z2573⟩,Z3353⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z3742,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨(R u70 Z1137 70),Z5380,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u37 Z1970 37),Z7347,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2850⟩,⟨⟨(R u10 (R u4 Z567 4) 10),Z4183,(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,⟨(R u91 Z1378 91),Z6164,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),Z7458,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z759,(R Z4759 u8 8),Z759,Z759⟩,⟨Z1530,Z6534,Z1530,Z1530⟩,⟨Z2421,Z7641,Z2421,Z2421⟩,Z3251⟩,⟨⟨(R Z909 u2 2),Z5077,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7119,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2604 52),(R Z7745 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3441⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3799,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1184,Z5442,Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R Z7371 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 Z2868 56)⟩,⟨⟨Z660,Z4436,Z660,Z660⟩,⟨(R u27 Z1399 27),Z6304,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z7487,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z783,(R Z4831 u8 8),Z783,Z783⟩,⟨Z1551,(R Z6620 u104 104),Z1551,Z1551⟩,⟨Z2449,(R Z7662 u104 104),Z2449,Z2449⟩,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z967 91),Z5120,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1788,Z7140,Z1788,Z1788⟩,⟨(R u56 (R u52 Z2660 52) 56),(R Z7775 u104 104),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1070 85),Z5198,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1878 37),Z7295,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 Z2754 56),Z7834,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1239,Z5619,Z1239,Z1239⟩,⟨(R Z2168 u74 74),Z7408,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2936 121)⟩,⟨⟨Z701,Z4596,Z701,Z701⟩,⟨(R u85 Z1482 85),Z6454,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),Z7526,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3187⟩,⟨⟨Z820,Z4914,Z820,Z820⟩,⟨Z1618,Z7072,Z1618,Z1618⟩,⟨(R u121 Z2519 121),Z7699,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1125 85),Z5346,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1936 101),Z7332,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2803 u120 120)⟩,⟨⟨(R u27 Z531 27),Z4084,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5780,Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z7442,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z737,Z4724,Z737,Z737⟩,⟨Z1511,Z6490,Z1511,Z1511⟩,⟨Z2388,Z7554,Z2388,Z2388⟩,Z3207⟩,⟨⟨Z883,Z5003,Z883,Z883⟩,⟨Z1651,Z7093,Z1651,Z1651⟩,⟨Z2585,Z7726,Z2585,Z2585⟩,Z3382⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3747,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u70 Z1141 70),Z5397,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u37 Z1974 37),Z7352,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u108 Z610 108),Z4271,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1382 91),Z6254,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),(R Z7463 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z764,(R Z4773 u8 8),Z764,Z764⟩,⟨Z1535,Z6546,Z1535,Z1535⟩,⟨Z2430,Z7646,Z2430,Z2430⟩,Z3260⟩,⟨⟨Z922,Z5083,Z922,Z922⟩,⟨(R Z1733 u38 38),Z7125,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2641 u116 116),Z7756,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3447⟩⟩,⟨⟨⟨Z334,Z3823,Z334,Z334⟩,⟨(R u85 Z1189 85),Z5454,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2109 121),(R Z7376 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R Z669 u69 69),Z4476,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),(R Z6319 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z7503,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z793,(R Z4838 u8 8),Z793,Z793⟩,⟨(R u27 Z1560 27),(R Z6628 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2456 u44 44),Z7673,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3280⟩,⟨⟨(R u91 Z979 91),Z5127,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,(R Z7146 u104 104),Z1814,Z1814⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7786,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5261,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7302,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2762,Z7841,Z2762,Z2762⟩⟩,⟨⟨(R u10 Z460 10),(R Z3987 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1249 u120 120),Z5645,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2193 u44 44),Z7425,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u70 Z711 70),Z4652,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1496,(R Z6462 u104 104),Z1496,Z1496⟩,⟨Z2365,(R Z7531 u104 104),Z2365,Z2365⟩,Z3194⟩,⟨⟨Z825,Z4924,Z825,Z825⟩,⟨Z1623,Z7077,Z1623,Z1623⟩,⟨Z2537,Z7704,Z2537,Z2537⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u70 Z1129 70) 85),Z5366,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u101 (R u70 Z1940 70) 101),Z7337,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1354 u74 74),Z6112,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2258 108),Z7447,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z747,(R Z4738 u8 8),Z747,Z747⟩,⟨Z1515,(R Z6502 u104 104),Z1515,Z1515⟩,⟨Z2403,Z7565,Z2403,Z2403⟩,Z3211⟩,⟨⟨Z892,Z5061,Z892,Z892⟩,⟨Z1655,Z7109,Z1655,Z1655⟩,⟨(R Z2589 u116 116),(R Z7733 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3388⟩⟩,⟨⟨⟨(R u70 (R Z295 u69 69) 70),Z3754,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1158,Z5415,Z1158,Z1158⟩,⟨(R u101 Z1998 101),Z7357,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z640,Z4304,Z640,Z640⟩,⟨(R u91 Z1387 91),Z6270,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),Z7474,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z771,(R Z4793 u8 8),Z771,Z771⟩,⟨Z1540,Z6564,Z1540,Z1540⟩,⟨Z2434,Z7651,Z2434,Z2434⟩,Z3265⟩,⟨⟨Z931,Z5090,Z931,Z931⟩,⟨Z1752,(R Z7129 u104 104),Z1752,Z1752⟩,⟨Z2646,Z7761,Z2646,Z2646⟩,Z3463⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3840,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1199,Z5492,Z1199,Z1199⟩,⟨(R u10 Z2126 10),Z7387,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u56 (R u52 Z2876 52) 56)⟩,⟨⟨Z674,Z4528,Z674,Z674⟩,⟨(R u91 Z1425 91),Z6340,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z7509,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3155⟩,⟨⟨(R Z801 u8 8),(R Z4861 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z6706,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,Z7679,Z2464,Z2464⟩,Z3291⟩,⟨⟨(R u4 Z1001 4),Z5141,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1819,(R Z7151 u104 104),Z1819,Z1819⟩,⟨(R u37 Z2706 37),Z7795,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,Z5150,Z1026,Z1026⟩,⟨(R u52 (R u4 Z1828 4) 52),Z7164,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7807 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u70 Z382 70),Z3860,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u56 Z1210 56),Z5596,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2144 108),Z7399,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u10 Z683 10),Z4560,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1430 91),(R Z6372 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z7517,Z2342,Z2342⟩,Z3174⟩,⟨⟨Z811,(R Z4888 u8 8),Z811,Z811⟩,⟨(R u91 Z1590 91),Z7059,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z7687,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3642,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1106,Z5318,Z1106,Z1106⟩,⟨(R u101 Z1894 101),Z7310,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2784⟩,⟨⟨(R u10 Z478 10),(R Z4012 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5735,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2203 108),Z7432,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨Z1504,Z6474,Z1504,Z1504⟩,⟨Z2377,Z7538,Z2377,Z2377⟩,Z3199⟩,⟨⟨Z830,Z4949,Z830,Z830⟩,⟨Z1632,Z7084,Z1632,Z1632⟩,⟨(R u52 Z2557 52),(R Z7711 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3341⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u2 2) 4) u8 8),Z3707,(R (R u4 (R Z163 u2 2) 4) u8 8),(R (R u4 (R Z163 u2 2) 4) u8 8)⟩,⟨Z1134,Z5376,Z1134,Z1134⟩,⟨(R u37 Z1961 37),Z7343,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2843⟩,⟨⟨(R u91 Z558 91),Z4152,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),Z6148,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2263 108),(R Z7453 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z755,(R Z4753 u8 8),Z755,Z755⟩,⟨Z1526,Z6526,Z1526,Z1526⟩,⟨Z2416,Z7637,Z2416,Z2416⟩,Z3245⟩,⟨⟨(R Z906 u2 2),Z5072,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7116,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z7740,Z2594,Z2594⟩,Z3417⟩⟩,⟨⟨⟨Z317,Z3762,Z317,Z317⟩,⟨Z1180,Z5434,Z1180,Z1180⟩,⟨(R u57 Z2067 57),Z7364,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z647,Z4384,Z647,Z647⟩,⟨(R u91 Z1393 91),Z6286,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),Z7481,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z776,(R Z4827 u8 8),Z776,Z776⟩,⟨Z1548,(R Z6610 u104 104),Z1548,Z1548⟩,⟨Z2443,Z7658,Z2443,Z2443⟩,Z3271⟩,⟨⟨(R u27 Z941 27),Z5100,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z7136,Z1765,Z1765⟩,⟨(R u56 (R u52 Z2654 52) 56),(R Z7771 u104 104),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3604,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z1039 u68 68) u116 116),Z5184,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z7171,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7815 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1229,Z5606,Z1229,Z1229⟩,⟨(R u108 Z2155 108),(R Z7403 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z695 u6 6),Z4580,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1470,Z6450,Z1470,Z1470⟩,⟨(R Z2351 u38 38),Z7522,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3182⟩,⟨⟨Z817,Z4908,Z817,Z817⟩,⟨(R u91 Z1597 91),Z7066,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2485 u104 104),Z7695,(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3661,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u85 Z1122 85),Z5341,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1899 101),Z7315,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4052,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5769,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z7438,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z733,Z4700,Z733,Z733⟩,⟨Z1508,Z6486,Z1508,Z1508⟩,⟨Z2381,(R Z7544 u104 104),Z2381,Z2381⟩,Z3203⟩,⟨⟨(R u65 Z866 65),Z4980,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1646,Z7089,Z1646,Z1646⟩,⟨Z2574,Z7722,Z2574,Z2574⟩,Z3355⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u70 Z1138 70),Z5383,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u37 Z1971 37),Z7348,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2852⟩,⟨⟨(R u10 (R u4 Z576 4) 10),Z4216,(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,⟨(R u91 Z1379 91),Z6246,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z7459,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z760,(R Z4762 u8 8),Z760,Z760⟩,⟨Z1532,Z6536,Z1532,Z1532⟩,⟨Z2424,Z7642,Z2424,Z2424⟩,Z3257⟩,⟨⟨Z913,Z5078,Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7120 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2606,(R Z7746 u104 104),Z2606,Z2606⟩,Z3443⟩⟩,⟨⟨⟨Z326,Z3811,Z326,Z326⟩,⟨(R u85 Z1186 85),Z5443,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2100 121),(R Z7372 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u56 Z2869 56)⟩,⟨⟨(R Z665 u69 69),Z4444,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),Z6316,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z7488,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z784,(R Z4832 u8 8),Z784,Z784⟩,⟨Z1552,(R Z6622 u104 104),Z1552,Z1552⟩,⟨Z2450,(R Z7664 u104 104),Z2450,Z2450⟩,Z3277⟩,⟨⟨(R u91 Z971 91),Z5121,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,Z7142,Z1799,Z1799⟩,⟨(R u52 Z2662 52),Z7782,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1077 85),Z5202,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1879 37),Z7297,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2755 56),Z7835,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,Z5625,Z1241,Z1241⟩,⟨Z2170,Z7409,Z2170,Z2170⟩,(R u121 Z2937 121)⟩,⟨⟨(R u70 Z705 70),Z4616,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u85 Z1487 85),Z6458,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2355 u38 38),Z7528,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3188⟩,⟨⟨Z821,Z4915,Z821,Z821⟩,⟨Z1620,Z7073,Z1620,Z1620⟩,⟨(R u121 Z2523 121),Z7700,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1126 85),Z5347,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1937 101),Z7333,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2804⟩,⟨⟨(R u91 Z541 91),Z4088,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u10 Z1321 10),Z5851,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2254 108),Z7443,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z738,Z4728,Z738,Z738⟩,⟨Z1512,Z6491,Z1512,Z1512⟩,⟨Z2389,Z7555,Z2389,Z2389⟩,Z3208⟩,⟨⟨Z885,Z5048,Z885,Z885⟩,⟨Z1652,Z7094,Z1652,Z1652⟩,⟨Z2586,Z7730,Z2586,Z2586⟩,Z3384⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3749,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1148,Z5401,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z7353,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2856 u120 120)⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4276,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1383 91),Z6258,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),(R Z7465 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z765,(R Z4784 u8 8),Z765,Z765⟩,⟨Z1536,Z6548,Z1536,Z1536⟩,⟨Z2431,Z7647,Z2431,Z2431⟩,Z3262⟩,⟨⟨Z925,Z5085,Z925,Z925⟩,⟨(R (R Z1734 u2 2) u38 38),Z7126,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R Z2642 u116 116),Z7757,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3449⟩⟩,⟨⟨⟨Z335,Z3830,Z335,Z335⟩,⟨(R u85 Z1190 85),Z5457,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,Z7383,Z2112,Z2112⟩,(R u56 Z2873 56)⟩,⟨⟨(R Z670 u69 69),Z4512,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),(R Z6320 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R Z7504 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z796,(R Z4842 u8 8),Z796,Z796⟩,⟨(R u27 Z1565 27),Z6662,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2458 u44 44),Z7675,(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u91 Z980 91),Z5131,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,(R Z7147 u104 104),Z1815,Z1815⟩,⟨(R u52 Z2671 52),Z7788,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5283,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z7304,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2764 56),Z7842,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4000 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1250 u120 120),Z5656,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2195 u44 44),(R Z7426 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u70 Z712 70),Z4664,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1500,(R Z6463 u104 104),Z1500,Z1500⟩,⟨Z2369,Z7533,Z2369,Z2369⟩,Z3195⟩,⟨⟨Z826,Z4925,Z826,Z826⟩,⟨Z1626,Z7079,Z1626,Z1626⟩,⟨Z2541,(R Z7706 u104 104),Z2541,Z2541⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1130 85),Z5370,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z7338,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u56 Z2810 56)⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,Z6122,Z1355,Z1355⟩,⟨(R u108 Z2259 108),Z7448,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z749,(R Z4739 u8 8),Z749,Z749⟩,⟨Z1517,(R Z6503 u104 104),Z1517,Z1517⟩,⟨Z2404,Z7566,Z2404,Z2404⟩,Z3219⟩,⟨⟨Z896,Z5062,Z896,Z896⟩,⟨Z1656,(R Z7110 u104 104),Z1656,Z1656⟩,⟨(R Z2590 u116 116),Z7735,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3390⟩⟩,⟨⟨⟨(R u70 (R Z296 u69 69) 70),Z3756,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u85 Z1175 85),Z5417,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),Z7359,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 Z2861 56)⟩,⟨⟨Z642,Z4308,Z642,Z642⟩,⟨(R u91 Z1388 91),Z6272,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),Z7476,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z772,(R Z4797 u8 8),Z772,Z772⟩,⟨Z1541,(R Z6570 u104 104),Z1541,Z1541⟩,⟨Z2435,(R Z7652 u104 104),Z2435,Z2435⟩,(R u56 Z3266 56)⟩,⟨⟨Z932,Z5091,Z932,Z932⟩,⟨Z1759,Z7131,Z1759,Z1759⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7766,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3467⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3841,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R u10 Z2135 10),Z7389,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨Z675,Z4536,Z675,Z675⟩,⟨(R u91 Z1426 91),Z6344,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z7510,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3158⟩,⟨⟨(R Z803 u8 8),(R Z4862 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),Z7053,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z7680,Z2465,Z2465⟩,Z3293⟩,⟨⟨(R u52 Z1002 52),Z5142,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1821 52),Z7158,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2708 37),Z7796,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3598,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1036 u68 68),Z5152,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u52 Z1830 52),Z7165,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2738 101),(R Z7809 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R u56 Z1216 56),Z5599,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2145 108),Z7400,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u10 Z684 10),Z4564,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1446,Z6380,Z1446,Z1446⟩,⟨Z2345,Z7519,Z2345,Z2345⟩,Z3178⟩,⟨⟨Z812,(R Z4891 u8 8),Z812,Z812⟩,⟨(R u91 Z1591 91),(R Z7060 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2474 108),(R Z7689 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3303⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3644,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1108,Z5320,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z7311,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2786⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z4027 u8 8),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5736,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2205 108),Z7433,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z726,Z4684,Z726,Z726⟩,⟨Z1505,Z6475,Z1505,Z1505⟩,⟨Z2378,(R Z7540 u104 104),Z2378,Z2378⟩,Z3200⟩,⟨⟨(R Z852 u21 21),Z4953,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1635,Z7085,Z1635,Z1635⟩,⟨Z2558,Z7718,Z2558,Z2558⟩,Z3351⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u2 2) 4) u8 8),Z3716,(R (R u4 (R Z164 u2 2) 4) u8 8),(R (R u4 (R Z164 u2 2) 4) u8 8)⟩,⟨(R u70 Z1135 70),Z5377,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u37 Z1962 37),Z7344,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2845⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,⟨(R u27 Z1365 27),Z6158,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2264 108),Z7455,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z757,(R Z4755 u8 8),Z757,Z757⟩,⟨Z1527,Z6530,Z1527,Z1527⟩,⟨Z2418,Z7638,Z2418,Z2418⟩,Z3246⟩,⟨⟨(R Z907 u2 2),Z5073,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7117,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2597 52),(R Z7742 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3418⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3763,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨Z2086,Z7367,Z2086,Z2086⟩,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z650,Z4428,Z650,Z650⟩,⟨(R u27 Z1395 27),Z6296,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z7482,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z777,(R Z4828 u8 8),Z777,Z777⟩,⟨Z1549,(R Z6612 u104 104),Z1549,Z1549⟩,⟨Z2444,Z7659,Z2444,Z2444⟩,(R u56 Z3272 56)⟩,⟨⟨(R u27 Z947 27),Z5115,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1786,(R Z7137 u104 104),Z1786,Z1786⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z7773 u104 104),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1040 u68 68) u116 116),Z5192,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u108 Z1846 108),Z7172,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7816 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3875,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1233,Z5607,Z1233,Z1233⟩,⟨(R u108 Z2157 108),Z7405,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u70 Z699 70),Z4584,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u85 Z1475 85),Z6451,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2352,(R Z7523 u104 104),Z2352,Z2352⟩,Z3184⟩,⟨⟨Z818,Z4910,Z818,Z818⟩,⟨(R u91 Z1598 91),Z7068,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2503 57),Z7696,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3313⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3663,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u85 Z1123 85),Z5342,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1901 101),Z7317,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2801 u120 120)⟩,⟨⟨(R u27 Z518 27),Z4072,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5774,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),Z7439,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z734,Z4704,Z734,Z734⟩,⟨Z1509,Z6488,Z1509,Z1509⟩,⟨Z2382,(R Z7545 u104 104),Z2382,Z2382⟩,Z3204⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4985,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1648,Z7090,Z1648,Z1648⟩,⟨Z2577,Z7724,Z2577,Z2577⟩,Z3357⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3745,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1139,Z5388,Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z7350,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u10 (R u4 Z579 4) 10),Z4252,(R u10 (R u4 Z579 4) 10),(R u10 (R u4 Z579 4) 10)⟩,⟨(R u91 Z1380 91),Z6248,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z7460,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z761,(R Z4768 u8 8),Z761,Z761⟩,⟨Z1533,(R Z6538 u104 104),Z1533,Z1533⟩,⟨Z2427,Z7643,Z2427,Z2427⟩,Z3258⟩,⟨⟨Z916,Z5079,Z916,Z916⟩,⟨Z1712,Z7122,Z1712,Z1712⟩,⟨Z2632,(R Z7747 u104 104),Z2632,Z2632⟩,Z3445⟩⟩,⟨⟨⟨Z331,Z3813,Z331,Z331⟩,⟨(R u85 Z1187 85),Z5447,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2102 121),(R Z7374 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨(R Z666 u69 69),Z4464,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),(R Z6317 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z7501,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z787,(R Z4835 u8 8),Z787,Z787⟩,⟨(R u27 Z1554 27),(R Z6624 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,(R Z7665 u104 104),Z2451,Z2451⟩,(R u56 Z3278 56)⟩,⟨⟨(R u91 Z973 91),Z5124,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1812,Z7143,Z1812,Z1812⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7784,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1083 85),Z5209,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1881 37),(R Z7299 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2758,Z7836,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1244,Z5636,Z1244,Z1244⟩,⟨Z2181,Z7423,Z2181,Z2181⟩,(R u121 Z2938 121)⟩,⟨⟨(R u70 Z706 70),Z4620,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u85 Z1488 85),Z6460,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2361,Z7529,Z2361,Z2361⟩,Z3192⟩,⟨⟨Z822,Z4918,Z822,Z822⟩,⟨Z1621,(R Z7074 u104 104),Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z7702,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u70 Z1127 70) 85),Z5349,(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7334,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u91 Z544 91),Z4093,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1324 10),Z5854,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2256 108),Z7444,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z739,(R Z4733 u8 8),Z739,Z739⟩,⟨Z1513,Z6492,Z1513,Z1513⟩,⟨Z2392,Z7558,Z2392,Z2392⟩,Z3209⟩,⟨⟨Z887,Z5058,Z887,Z887⟩,⟨Z1653,Z7107,Z1653,Z1653⟩,⟨Z2587,Z7731,Z2587,Z2587⟩,Z3385⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3750,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1154,Z5405,Z1154,Z1154⟩,⟨(R u101 Z1996 101),(R Z7354 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2857 u120 120)⟩,⟨⟨Z618,Z4292,Z618,Z618⟩,⟨(R u91 Z1384 91),(R Z6262 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),(R Z7466 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z768,(R Z4786 u8 8),Z768,Z768⟩,⟨Z1537,Z6552,Z1537,Z1537⟩,⟨Z2432,Z7649,Z2432,Z2432⟩,Z3263⟩,⟨⟨Z927,Z5086,Z927,Z927⟩,⟨(R (R Z1735 u2 2) u38 38),Z7127,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R Z2644 u116 116),Z7758,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3454⟩⟩,⟨⟨⟨Z336,Z3833,Z336,Z336⟩,⟨Z1193,Z5462,Z1193,Z1193⟩,⟨Z2117,Z7385,Z2117,Z2117⟩,(R u56 Z2874 56)⟩,⟨⟨Z671,Z4516,Z671,Z671⟩,⟨(R u91 Z1423 91),Z6328,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z7506,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z798 u8 8),(R Z4857 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),Z6678,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2460 u44 44),Z7676,(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R u56 Z3282 56)⟩,⟨⟨Z985,Z5136,Z985,Z985⟩,⟨Z1817,(R Z7149 u104 104),Z1817,Z1817⟩,⟨Z2700,Z7789,Z2700,Z2700⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5297,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z7305,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2768 56),Z7846,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4004 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1251 u120 120),Z5661,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2197 108),Z7428,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z713,Z4668,Z713,Z713⟩,⟨Z1501,(R Z6464 u104 104),Z1501,Z1501⟩,⟨Z2371,Z7534,Z2371,Z2371⟩,Z3196⟩,⟨⟨Z827,Z4937,Z827,Z827⟩,⟨Z1628,Z7080,Z1628,Z1628⟩,⟨Z2547,(R Z7707 u104 104),Z2547,Z2547⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z5372,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨Z1958,Z7340,Z1958,Z1958⟩,(R u56 Z2811 56)⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),Z6131,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2260 108),Z7450,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z752,(R Z4744 u8 8),Z752,Z752⟩,⟨Z1518,(R Z6504 u104 104),Z1518,Z1518⟩,⟨Z2406,Z7633,Z2406,Z2406⟩,Z3233⟩,⟨⟨Z898,Z5066,Z898,Z898⟩,⟨Z1657,Z7112,Z1657,Z1657⟩,⟨(R Z2591 u116 116),Z7736,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3412⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z3757,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u85 Z1176 85),Z5418,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2000 101),Z7360,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 Z2862 56)⟩,⟨⟨Z643,Z4328,Z643,Z643⟩,⟨(R u91 Z1389 91),Z6274,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z7477,Z2276,Z2276⟩,(R Z3100 u116 116)⟩,⟨⟨Z773,(R Z4800 u8 8),Z773,Z773⟩,⟨Z1542,(R Z6572 u104 104),Z1542,Z1542⟩,⟨Z2437,Z7654,Z2437,Z2437⟩,Z3268⟩,⟨⟨Z933,Z5092,Z933,Z933⟩,⟨Z1760,Z7132,Z1760,Z1760⟩,⟨(R u52 Z2651 52),Z7767,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3469⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3854,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1203,Z5571,Z1203,Z1203⟩,⟨(R u10 Z2136 10),Z7391,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u10 Z677 10),Z4544,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1427 91),Z6354,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,Z7511,Z2325,Z2325⟩,Z3166⟩,⟨⟨Z805,(R Z4866 u8 8),Z805,Z805⟩,⟨(R u91 Z1584 91),Z7054,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),Z7681,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3294⟩,⟨⟨(R u52 (R u4 Z1005 4) 52),Z5145,(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨(R u4 Z1822 4),Z7160,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u101 Z2729 101),(R Z7803 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34130 ok34130)
