import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 139648178307096) (lf 7315365933) (lf 7315365933)) (node (lf 56630687899719) (lf 135798813097992) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 11811553312) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900812294652502150) (lf 3195245) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1080969475564863656) (lf 125357211287616) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1712209) (lf 1466400) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 129755526299716) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 878297595049787416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 9298113862040845713436) (lf 16711622825) (lf 16711622825)) (node (lf 16711950537) (lf 1153051258992459884) (lf 16711950537) (lf 16711950537)) (lf 8389500989)) (node (node (lf 11611218083) (lf 1008911876090257472) (lf 11611218083) (lf 11611218083)) (node (lf 8523358271) (lf 9372080992216517935150) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219142) (lf 891790796242812942) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 141303956119745))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 4228243471) (lf 138548935098396) (lf 4228243471) (lf 4228243471)) (node (lf 44535120453641) (lf 1153019920025387016) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762365821102) (lf 1062958370958917664) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113261375897743) (lf 3252619) (lf 113261375897743) (lf 113261375897743)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898670284) (lf 1153018270220443696) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980582645) (lf 140751448047696) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550660253) (lf 1144021518205829148) (lf 12550660253) (lf 12550660253)) (node (lf 33539064504365) (lf 6641611585233067819048) (lf 33539064504365) (lf 33539064504365)) (node (lf 191321466372124) (lf 8781316786604770230280) (lf 191321466372124) (lf 191321466372124)) (lf 8658083951)) (node (node (lf 1026919682631073954) (lf 1144024269602144328) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 7674737325460087685134) (lf 893035) (lf 893035)) (lf 3383707))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 1071961176664227982) (lf 95669054717996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 181426532761666) (lf 135799618404372) (lf 181426532761666) (lf 181426532761666)) (node (lf 141303419363565) (lf 107763951239216) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 7084252369413516525592) (lf 1564857) (lf 1564857)) (node (lf 12544308434414017740820) (lf 1153057307447263300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089207)) (node (node (lf 270365) (lf 878304193461829676) (lf 270365) (lf 270365)) (node (lf 95509714830349899919622172) (lf 6862999537914772619308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 794657) (lf 7305757404690416893960) (lf 794657) (lf 794657)) (lf 70927023808609)) (node (node (lf 15503515811) (lf 1035951072684589152) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744817) (lf 9150621005030519259220) (lf 141300197744817) (lf 141300197744817)) (node (lf 68727060930605) (lf 1062930883167911956) (lf 68727060930605) (lf 68727060930605)) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333661736) (lf 136351119769646) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5436465223) (lf 1071955127537877012) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 8781532987974186729532) (lf 958563) (lf 958563))) (node (node (lf 7822230220957683957892) (lf 13087801408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 9371720694350722990108) (lf 3825639449) (lf 3825639449)) (node (lf 15101255893) (lf 1062963873282097232) (lf 15101255893) (lf 15101255893)) (lf 8523833403)) (node (node (lf 35736342749209) (lf 878307492533633076) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 9298167914032467279916) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 9445669789237164769288) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 11879653513) (lf 1135039060579942512) (lf 11879653513) (lf 11879653513)) (node (lf 1614019) (lf 9372081023002843512934) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 9445615752638705991700) (lf 139104127590573) (lf 139104127590573)) (lf 3424553)))) (node (node (node (node (lf 286727) (lf 3359035) (lf 286727) (lf 286727)) (node (lf 7315267629) (lf 95667980976156) (lf 7315267629) (lf 7315267629)) (node (lf 98531217785703672605851654) (lf 846775145363636232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 891816085010481184) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 17985536028) (lf 3211631) (lf 17985536028) (lf 17985536028)) (node (lf 417827) (lf 139650862661696) (lf 417827) (lf 417827)) (node (lf 1513262256791076936) (lf 135805524607008) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056518695862450) (lf 9445804930211334963268) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598996) (lf 1008913529116033048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228358203) (lf 9371954881531346681884) (lf 4228358203) (lf 4228358203)) (node (lf 1117015867253227720) (lf 78074452492296) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221)) (node (node (lf 15369347235) (lf 1080971125838446656) (lf 15369347235) (lf 15369347235)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526567) (lf 1152999578522615822) (lf 131407143526567) (lf 131407143526567)) (lf 9482770506747171569856))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 105563719991326) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614661) (lf 882803942785318926) (lf 114912455614661) (lf 114912455614661)) (node (lf 70926084202605) (lf 1062963868517138464) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 138553498501216) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933395) (lf 12617441340) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 140753327095916) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698143891) (lf 1080971123556745246) (lf 14698143891) (lf 14698143891)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523620439) (lf 882780298318970888) (lf 8523620439) (lf 8523620439)) (lf 140204578824383)) (node (node (lf 1026919682631073924) (lf 1035944475614822484) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 70922862567457) (lf 9371954901322555981888) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 114358739402766) (lf 16040960235) (lf 16040960235)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688749) (lf 109962706092076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925325) (lf 891811142442729492) (lf 1925325) (lf 1925325)) (node (lf 141303419363505) (lf 108863462883376) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 9150593950447406153752) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 1112503470458011718) (lf 16443416773) (lf 16443416773)) (lf 1693423836756623476)) (node (node (lf 499741) (lf 1116999921515298860) (lf 499741) (lf 499741)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838161) (lf 7674728314962298044424) (lf 8657838161) (lf 8657838161)) (lf 70927023611969)) (node (node (lf 8486285992611741450374) (lf 1144037459110920259) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 9298276022413756923988) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314407980) (lf 7674638249566820237332) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227925))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783081) (lf 109963242962996) (lf 106114751783081) (lf 106114751783081)) (node (lf 647239) (lf 96765009592352) (lf 647239) (lf 647239)) (node (lf 1007699) (lf 129754989428796) (lf 1007699) (lf 1007699))) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 7084387479601361141788) (lf 8120705081) (lf 8120705081)) (node (lf 15101255881) (lf 1153035862406725683) (lf 15101255881) (lf 15101255881)) (lf 16980598971)) (node (node (lf 53328528777241) (lf 1026927929504596020) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971869) (lf 7084360467899201519662) (lf 139100905971869) (lf 139100905971869)) (node (lf 1603340847750594628) (lf 8781713103371979554824) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 141304358969537)) (node (node (lf 3959808045) (lf 1144052856904466556) (lf 3959808045) (lf 3959808045)) (node (lf 1613893) (lf 9372081032898448162936) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167084) (lf 8781541973183208931348) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195179)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309885) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812916909) (lf 109961632350236) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489772093634) (lf 936823494652878856) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203907735783) (lf 891820483057057824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1216014783430647814) (lf 3457393) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (node (lf 132506252353743) (lf 140754065293344) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121131093) (lf 9445669823322025230406) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1135014318682636312) (lf 10268893333) (lf 10268893333)) (node (lf 138001528627387) (lf 9298239962830412316700) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867118911640) (lf 666607513789169672) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139104664527037)) (node (node (lf 15369347241) (lf 954873085252239432) (lf 15369347241) (lf 15369347241)) (node (lf 17114341567) (lf 9150539925943575281722) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846502) (lf 7231970431693979353102) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162371))) (node (node (node (lf 172037) (lf 3490121) (lf 172037) (lf 172037)) (node (lf 131403519221903) (lf 95668786282536) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 936847138313863182) (lf 114912455614601) (lf 114912455614601)) (node (lf 70926084202545) (lf 15972810784) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 516153) (lf 138553901154406) (lf 516153) (lf 516153)) (node (lf 14430134419) (lf 891820490371940420) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 119857371906194) (lf 900827139132686376) (lf 119857371906194) (lf 119857371906194)) (node (lf 35738221912093) (lf 8486457129393218813992) (lf 35738221912093) (lf 35738221912093)) (node (lf 1576329145255379022) (lf 1062924286098145288) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 1153061708850118846)) (node (node (lf 6912548903) (lf 1144030866671910996) (lf 6912548903) (lf 6912548903)) (node (lf 96716463925156082222497824) (lf 9372026958916594040896) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846282987) (lf 130851414065166) (lf 16846282987) (lf 16846282987)) (lf 3195149))) (node (node (node (lf 79187223900077411688054791) (lf 3408215) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 35737416605737) (lf 136350985551916) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794243) (lf 1112503467102568468) (lf 1794243) (lf 1794243)) (node (lf 132507057660081) (lf 8781587024572645507120) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525703317) (lf 13087522846) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564823) (lf 9297915703657241051164) (lf 1564823) (lf 1564823)) (node (lf 1098995421161226388) (lf 16577511494) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249018101)) (node (node (lf 2214846479) (lf 954870335063883822) (lf 2214846479) (lf 2214846479)) (node (lf 139100906021045) (lf 8265006130714777223212) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821457) (lf 9445615746041636225032) (lf 17248821457) (lf 17248821457)) (lf 70926889525345)) (node (node (lf 1333096279248805926) (lf 1117018065000661092) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1153027620231151792) (lf 9298240000213807661152) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127639781) (lf 7231970434992514236436) (lf 139104127639781) (lf 139104127639781)) (lf 3408153))) (node (node (node (lf 9740205152083657170950) (lf 3424613) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030833321) (lf 138550545711156) (lf 132503030833321) (lf 132503030833321)) (node (lf 647183) (lf 107764152565792) (lf 647183) (lf 647183)) (node (lf 2023669) (lf 108864805060676) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 16107044931) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 16577822828) (lf 14430052505) (lf 14430052505)) (lf 16846250171)) (node (node (lf 10625756950164884652056) (lf 1144021519816441908) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 9150422825756193669166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676963) (lf 7231790287708884205582) (lf 15906676963) (lf 15906676963)) (lf 141304224751857)) (node (node (lf 1342130966965370924) (lf 98966247473176) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 11953940565910645915652) (lf 135803645329459) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007367613317292) (lf 8781587009179482718228) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440943)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 3288719375) (lf 125354795368476) (lf 3288719375) (lf 3288719375)) (node (lf 8486466157489704943750) (lf 16577003528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452463) (lf 1071964470836232224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113811198828687) (lf 3424627) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716799950966136882) (lf 123159530176596) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 132506252353737) (lf 11811577904) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 8781713137456840015942) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 963877533110681628) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 6510256157) (lf 7305577260705321746440) (lf 6510256157) (lf 6510256157)) (lf 1153060609606910140)) (node (node (lf 15369412781) (lf 1035937878545055816) (lf 15369412781) (lf 15369412781)) (node (lf 12819226783) (lf 9298276008120105762874) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 107761669537806) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 1122437) (lf 3260747) (lf 1122437) (lf 1122437)) (node (lf 1071961176731410598) (lf 131952670539816) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13490495625) (lf 16577052686) (lf 13490495625) (lf 13490495625)) (node (lf 62129722499121) (lf 7231970450385677025328) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 417815) (lf 139654083887216) (lf 417815) (lf 417815)) (node (lf 5704933397) (lf 16577495108) (lf 5704933397) (lf 5704933397)) (lf 1040503)) (node (node (lf 1286173) (lf 1116999921246863400) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 9372080988917983051816) (lf 68723570810925) (lf 68723570810925)) (node (lf 1576329144584224798) (lf 7305703361494888349704) (lf 1576329144584224798) (lf 1576329144584224798)) (lf 70927023841393)) (node (node (lf 11745435815) (lf 1117010368419266646) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 8412724213885960978504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68726792478821) (lf 846758097832902676) (lf 68726792478821) (lf 68726792478821)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 11215908654132681343016) (lf 105564793733166) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027432133) (lf 16577101844) (lf 14027432133) (lf 14027432133)) (node (lf 1085498367919390896) (lf 8781713125362212110384) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6641530511650192507012) (lf 11677491246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023575) (lf 6862963500321660567580) (lf 2023575) (lf 2023575)) (node (lf 14430134423) (lf 13959299123) (lf 14430134423) (lf 14430134423)) (lf 2056315)) (node (node (lf 104464276177038) (lf 1080971124630487086) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115557138605) (lf 8486457131592242069548) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 9445624753240890982408) (lf 15504023779) (lf 15504023779)) (lf 70926621089857)) (node (node (lf 11879653543) (lf 1117019164512288870) (lf 11879653543) (lf 11879653543)) (node (lf 565315) (lf 9372081019704308629600) (lf 565315) (lf 565315)) (node (lf 139104396091597) (lf 7674728321559367811092) (lf 139104396091597) (lf 139104396091597)) (lf 3211553))) (node (node (node (lf 756688309476966532) (lf 3408231) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8855301943827497320616) (lf 123157785346106) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14027448463) (lf 114354578415648) (lf 14027448463) (lf 14027448463)) (node (lf 2056439) (lf 114362363281476) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 9298023790048298139676) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 17180917811) (lf 15101239449) (lf 15101239449)) (lf 8658067565)) (node (node (lf 319523) (lf 1080971125435793466) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9150539919346505515054) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 8781316789903305113614) (lf 15906676933) (lf 15906676933)) (lf 141304224686273)) (node (node (lf 4094042157) (lf 123155503644696) (lf 4094042157) (lf 4094042157)) (node (lf 8412634141899923931268) (lf 806222407751811080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929839) (lf 140747421515796) (lf 62129856929839) (lf 62129856929839)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 892973) (lf 86871887822876) (lf 892973) (lf 892973)) (node (lf 47833655336967) (lf 792708304630841352) (lf 47833655336967) (lf 47833655336967)) (node (lf 69826438324271) (lf 1062946276330831904) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900812294652502148) (lf 3260781) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 974880) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 130855037943876) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 878300893584719896) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8412724189696705167388) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 639585916024897544) (lf 15101141145) (lf 15101141145)) (lf 114852675792889672658419772)) (node (node (lf 12148088995) (lf 1008913531800387648) (lf 12148088995) (lf 12148088995)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 936826793187606542) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141303419248833))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 139648446742556) (lf 7449468943) (lf 7449468943)) (node (lf 44535120437257) (lf 806225706689396750) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762097385646) (lf 1071965570347876384) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 927837191354310790) (lf 3375481) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622741) (lf 126458870415456) (lf 12416622741) (lf 12416622741)) (node (lf 1080987069898670280) (lf 891816092325429308) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712114405) (lf 8781713142954398154832) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698143901) (lf 900827138461597726) (lf 14698143901) (lf 14698143901)) (node (lf 33539064504349) (lf 7822203205952626606120) (lf 33539064504349) (lf 33539064504349)) (node (lf 191323345518620) (lf 9445399573259522048008) (lf 191323345518620) (lf 191323345518620)) (lf 115457138711704186634747966)) (node (node (lf 1026915284316078212) (lf 963886881576763476) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 35738356162593) (lf 8855446067257749012544) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449960547) (lf 108861181181966) (lf 7449960547) (lf 7449960547)) (lf 3424519))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 1695949) (lf 792714901700608020) (lf 1695949) (lf 1695949)) (node (lf 132507192107217) (lf 8707746005082144538672) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515687) (lf 8264843990133075312664) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 936857579513495603) (lf 14295916741) (lf 14295916741)) (lf 2023655)) (node (node (lf 4093911069) (lf 900827139401121836) (lf 4093911069) (lf 4093911069)) (node (lf 95509714816837451367415836) (lf 7084360466799689891884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657838161) (lf 103363220307976) (lf 8657838161) (lf 8657838161)) (lf 70927023808577)) (node (node (lf 11745419399) (lf 1080987068958376032) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 9150666041026793046100) (lf 106115557171377) (lf 106115557171377)) (node (lf 68726792429613) (lf 1071938082556870676) (lf 68726792429613) (lf 68726792429613)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3211615) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 138550143057966) (lf 97318524526761) (lf 97318524526761)) (node (lf 663631) (lf 1112519959777230868) (lf 663631) (lf 663631)) (node (lf 958547) (lf 108864268189756) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639541) (lf 9150368772665060474908) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 1071971067906097203) (lf 14430150857) (lf 14430150857)) (lf 17114833147)) (node (node (lf 53328528793625) (lf 900827139937992756) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 9371954890327439704108) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520133) (lf 129751499767816) (lf 59930162520133) (lf 59930162520133)) (lf 141304359002305)) (node (node (lf 12416524425) (lf 1144046259834699888) (lf 12416524425) (lf 12416524425)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 130307497500845) (lf 7674737328758622568468) (lf 130307497500845) (lf 130307497500845)) (lf 3457321)))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 7315365933) (lf 98966515908636) (lf 7315365933) (lf 7315365933)) (node (lf 98531217821732469624815622) (lf 882803942382665736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332567638062) (lf 12616957984) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 147337511141380) (lf 3285391) (lf 147337511141380) (lf 147337511141380)) (node (lf 417811) (lf 123158724870216) (lf 417811) (lf 417811)) (node (lf 1513271052884099144) (lf 130853897093152) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007157) (lf 114362497499206) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 1026927927625547800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8254890043) (lf 9150620974244193681436) (lf 8254890043) (lf 8254890043)) (node (lf 1008923978503880856) (lf 8707502788712033533960) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224719085)) (node (node (lf 15369412771) (lf 1116999922857476160) (lf 15369412771) (lf 15369412771)) (node (lf 12953575611) (lf 8265042167208377647162) (lf 12953575611) (lf 12953575611)) (node (lf 127008828350631) (lf 7231916388498450808846) (lf 127008828350631) (lf 127008828350631)) (lf 9482770506746634698944))) (node (node (node (lf 73733) (lf 3211591) (lf 73733) (lf 73733)) (node (lf 131403519221927) (lf 109961766567966) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490512069) (lf 891811142040076302) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946257) (lf 1071971067906097184) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220755) (lf 3473785) (lf 1220755) (lf 1220755)) (node (lf 16443154581) (lf 139653010145376) (lf 16443154581) (lf 16443154581)) (node (lf 14430150867) (lf 16577429564) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 140753461313646) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698373279) (lf 1116999920575774750) (lf 14698373279) (lf 14698373279)) (node (lf 35738221977645) (lf 7822257249148155150376) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510272543) (lf 891787497707929608) (lf 6510272543) (lf 6510272543)) (lf 1153061709118619886)) (node (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 9298185939426093072448) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726115) (lf 8781587005880947834894) (lf 15906726115) (lf 15906726115)) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622121) (lf 116559775957036) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695939) (lf 936830091722645524) (lf 1695939) (lf 1695939)) (node (lf 132507191877809) (lf 8781541988576371720240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466535) (lf 6346436651858344083484) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 13288128563) (lf 14295802005) (lf 14295802005)) (lf 13872528070710259515448)) (node (node (lf 12684861589) (lf 1144021519279570988) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510223393) (lf 107761266884616) (lf 6510223393) (lf 6510223393)) (lf 70926889590897)) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 9372062998708729348180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429788191944845590572) (lf 96766955749396) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277077))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030849705) (lf 123157382692916) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449731143) (lf 135801497583648) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 130854501072956) (lf 1007667) (lf 1007667))) (node (node (lf 5838675991) (lf 15033983072) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 7822257242551085383708) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 15838576691) (lf 16711950551) (lf 16711950551)) (lf 17114816747)) (node (node (lf 53330676293661) (lf 1080971125033140276) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 9150395804158429397038) (lf 139100905906333) (lf 139100905906333)) (node (lf 1603345245797105732) (lf 9445804897225986129928) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 141304358904033)) (node (node (lf 7181033517) (lf 85772107743256) (lf 7181033517) (lf 7181033517)) (node (lf 55531042054213) (lf 135798813253640) (lf 55531042054213) (lf 55531042054213)) (node (lf 8855504637150434525356) (lf 9445624759837960749076) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 15906349229) (lf 116558702215196) (lf 15906349229) (lf 15906349229)) (node (lf 7896134315035445444742) (lf 936847137911209992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058031) (lf 936856480001851424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1216014783430770703) (lf 3482023) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466515) (lf 136352864600136) (lf 1466515) (lf 1466515)) (node (lf 123709085556937) (lf 846773490995847216) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121131061) (lf 129755660517446) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 1144021517937393688) (lf 10268893321) (lf 10268893321)) (node (lf 16845873339) (lf 9372026939125384740892) (lf 16845873339) (lf 16845873339)) (node (lf 1794259) (lf 6493920521460625080328) (lf 1794259) (lf 1794259)) (lf 1153060609606975724)) (node (node (lf 15369412777) (lf 963880284506996808) (lf 15369412777) (lf 15369412777)) (node (lf 12819325103) (lf 9298113878533520130106) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 103363622961166) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195139))) (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (node (lf 131403384938639) (lf 105564391079976) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512009) (lf 9529876494) (lf 13490512009) (lf 13490512009)) (node (lf 62129856716849) (lf 17180917792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1728659) (lf 3219847) (lf 1728659) (lf 1728659)) (node (lf 466983) (lf 139653412798566) (lf 466983) (lf 466983)) (node (lf 8043744303020015894674) (lf 1112497972765573188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443416757)) (node (node (lf 119859250970780) (lf 954870334661230632) (lf 119859250970780) (lf 119859250970780)) (node (lf 68723839311917) (lf 9150539916047970631720) (lf 68723839311917) (lf 68723839311917)) (node (lf 1576312651909808158) (lf 1071931485487104008) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 1148555360443678910)) (node (node (lf 3154436131) (lf 1008923977362178134) (lf 3154436131) (lf 3154436131)) (node (lf 96718788228421268288241712) (lf 9298276011418640646208) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 140747018862606) (lf 1941613) (lf 1941613)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 62125695672361) (lf 138550008840236) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925315) (lf 9932529684) (lf 1925315) (lf 1925315)) (node (lf 141303419117745) (lf 129754184122416) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516071190661) (lf 13087604776) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023615) (lf 9371702679952213475356) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 1062958375723958342) (lf 1761367) (lf 1761367)) (lf 16712114361)) (node (node (lf 2080563215) (lf 1008913530592428078) (lf 2080563215) (lf 2080563215)) (node (lf 103916399599773) (lf 9298023798844391161900) (lf 103916399599773) (lf 103916399599773)) (node (lf 17181712592) (lf 108860778528776) (lf 17181712592) (lf 17181712592)) (lf 70926889525313)) (node (node (lf 1333096278779019272) (lf 1135032463510175844) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1153027620231119024) (lf 9372026976508780085344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104396091621) (lf 103364025614356) (lf 139104396091621) (lf 139104396091621)) (lf 3473689))) (node (node (node (lf 9740205152083657170948) (lf 3457381) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 132504104607917) (lf 139650057355316) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731087) (lf 135802839924768) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 8707755023276515573828) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 16107724912) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 9371783744745506291740) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 15972810803) (lf 16711868569) (lf 16711868569)) (lf 9372081034554964132026)) (node (node (lf 10625756967207516225564) (lf 900827140340645946) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 9297996778346138517550) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789637) (lf 7305577264003856629774) (lf 15369789637) (lf 15369789637)) (lf 141304224751841)) (node (node (lf 1342130966965354530) (lf 102264782405656) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 125908377247941) (lf 2023475) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 9445669795834234535956) (lf 1957999) (lf 1957999)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 126454307012636) (lf 7449485359) (lf 7449485359)) (node (lf 1646665) (lf 1062947927477813256) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 1153029265336860704) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95668115988614) (lf 3473779) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906966728) (lf 12013928496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 9445795924111591833670) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393353) (lf 1008913529384468508) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 7379472340983537303592) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389402653) (lf 7674512142180183867400) (lf 8389402653) (lf 8389402653)) (lf 1139548161054703804)) (node (node (lf 15369347205) (lf 1080973874818842696) (lf 15369347205) (lf 15369347205)) (node (lf 17114325167) (lf 9372080998813587701818) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 8707745986390446866446) (lf 7449976939) (lf 7449976939)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 1071953480082833550) (lf 136350717116456) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027399305) (lf 1071955127135223822) (lf 14027399305) (lf 14027399305)) (node (lf 70926083956785) (lf 103365904662576) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (node (lf 974871) (lf 138555109113976) (lf 974871) (lf 974871)) (node (lf 7852433477) (lf 1062957276212330564) (lf 7852433477) (lf 7852433477)) (lf 974951)) (node (node (lf 2214830101) (lf 1135014319756378152) (lf 2214830101) (lf 2214830101)) (node (lf 68723570810909) (lf 7084333445201925619756) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 96766150443016) (lf 1843297) (lf 1843297)) (lf 70927023841377)) (node (node (lf 11342766215) (lf 1135024766928781398) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228420168508112928) (lf 8855446071655795523656) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68726792478765) (lf 882786895388737556) (lf 68726792478765) (lf 68726792478765)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 11216124826914795126824) (lf 109962840309806) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15906513101) (lf 1062947928283119636) (lf 15906513101) (lf 15906513101)) (node (lf 1153054011731607728) (lf 7305793462074738245692) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7822122132367603810436) (lf 13087653934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361316282518) (lf 8486276978811053899804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430036119) (lf 13960110160) (lf 14430036119) (lf 14430036119)) (lf 8523849851)) (node (node (lf 18144022470681) (lf 1116999921649516590) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 9150539918246993887276) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789603) (lf 114358336749576) (lf 15369789603) (lf 15369789603)) (lf 70926620958785)) (node (node (lf 11342766217) (lf 1135033563021803622) (lf 11342766217) (lf 11342766217)) (node (lf 581699) (lf 9298276031209849946212) (lf 581699) (lf 581699)) (node (lf 139104396091565) (lf 107762072190996) (lf 139104396091565) (lf 139104396091565)) (lf 3277089))) (node (node (node (lf 900803497552822404) (lf 3424615) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080961229026328744) (lf 138550948364346) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16040714439) (lf 114361222430752) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 8707800059272789360708) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 17047249022) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9371810766343270563868) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 17181335680) (lf 16711852233) (lf 16711852233)) (lf 70926889492541)) (node (node (lf 811043) (lf 1144021520219095098) (lf 811043) (lf 811043)) (node (lf 4362592315) (lf 9150620984139798331438) (lf 4362592315) (lf 4362592315)) (node (lf 16443547845) (lf 9445399576558056931342) (lf 16443547845) (lf 16443547845)) (lf 141304224555201)) (node (node (lf 401453) (lf 131951596797976) (lf 401453) (lf 401453)) (node (lf 8412670170696942895236) (lf 806225706286743560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 882802288551657504) (lf 69826572574823) (lf 69826572574823)) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 4094042157) (lf 92369446043676) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821735768226848834) (lf 1112485874110955528) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826438291503) (lf 1071953475719790624) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 17985404932) (lf 3309933) (lf 17985404932) (lf 17985404932)) (node (lf 434227) (lf 136352327729216) (lf 434227) (lf 434227)) (node (lf 62128917192777) (lf 2023456) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 140750642741316) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 900827138058944536) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405299277976) (lf 8855446047466539712540) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950489) (lf 6936615357632695353352) (lf 16711950489) (lf 16711950489)) (lf 141304224768237)) (node (node (lf 15369314467) (lf 1026927930309902400) (lf 15369314467) (lf 15369314467)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012120989734) (lf 9529720846) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 9482770506747171700960))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 61026049777679) (lf 92369580261406) (lf 61026049777679) (lf 61026049777679)) (node (lf 1477224663142154308) (lf 98415820406798) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9372022478413690945710) (lf 1153030364848504864) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 12685058197) (lf 131956428636256) (lf 12685058197) (lf 12685058197)) (node (lf 1080987069898653896) (lf 12616958003) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16712114389) (lf 9445804936808404729936) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698373277) (lf 1008913529518686238) (lf 14698373277) (lf 14698373277)) (node (lf 68723570860085) (lf 8264925063722461151272) (lf 68723570860085) (lf 68723570860085)) (node (lf 191323345420316) (lf 792708304429383688) (lf 191323345420316) (lf 191323345420316)) (lf 141304358985967)) (node (node (lf 1026919682362589316) (lf 1008922877850550356) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 35738221944865) (lf 9150593972437638709312) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 8707754993589701623822) (lf 8255299691) (lf 8255299691)) (lf 3522823))) (node (node (node (lf 1006706695) (lf 3260753) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365801) (lf 102266124582956) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679555) (lf 1112485874916261908) (lf 1679555) (lf 1679555)) (node (lf 132507192107185) (lf 8781532981377116962864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515671) (lf 8264952076524132401176) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 936857586157355078) (lf 14295916693) (lf 14295916693)) (lf 2023639)) (node (node (lf 237589) (lf 963877534184423468) (lf 237589) (lf 237589)) (node (lf 95509714830349899516968988) (lf 7896017206044386557996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510223393) (lf 8781496930589865377800) (lf 6510223393) (lf 6510223393)) (lf 70927023743073)) (node (node (lf 15503581351) (lf 1117015865977405536) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728441) (lf 9298239993616737894484) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314408036) (lf 1153002877057499156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3277151) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783085) (lf 102266661453876) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 1153002877057654804) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 8781541995173441486908) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 16711868629) (lf 1071971072536854608) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 53330676293663) (lf 954870335466537012) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 9372080991117006307372) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 130851011411976) (lf 64328745918533) (lf 64328745918533)) (lf 141304358969585)) (node (node (lf 101716705222793) (lf 1135043458626453624) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 9372063014101892137072) (lf 1728707) (lf 1728707)) (node (lf 139104127393965) (lf 108861583835156) (lf 139104127393965) (lf 139104127393965)) (lf 3506473)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 12685025453) (lf 102265050841116) (lf 12685025453) (lf 12685025453)) (node (lf 127008023060679) (lf 891811141637423112) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735787) (lf 1062952873400696864) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 125357748158536) (lf 1482931) (lf 1482931)) (node (lf 1513271053890756686) (lf 135805658841120) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599349) (lf 8707800060372300988486) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428900450345598984) (lf 1080971123154092056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104751533025091634) (lf 9298194926834138529820) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1117015867253227672) (lf 8781289765007005958152) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719037)) (node (node (lf 12148121769) (lf 1135014321366990912) (lf 12148121769) (lf 12148121769)) (node (lf 12953575599) (lf 9298059835337991585850) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 96766553096206) (lf 131407143297191) (lf 131407143297191)) (lf 9482770504547611443392))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155279) (lf 131951999451166) (lf 105015240155279) (lf 105015240155279)) (node (lf 110514274869385) (lf 1112497969141694478) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946225) (lf 1153035862406725664) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 136354743648356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 1071960072789655603) (lf 14698586323) (lf 14698586323)) (lf 16980549813)) (node (node (lf 14698373267) (lf 1144021518340046878) (lf 14698373267) (lf 14698373267)) (node (lf 35738221977629) (lf 9297996775047603634216) (lf 35738221977629) (lf 35738221977629)) (node (lf 8523620383) (lf 936823494652723208) (lf 8523620383) (lf 8523620383)) (lf 9445881521099734106302)) (node (node (lf 2751782947) (lf 1117009268907638868) (lf 2751782947) (lf 2751782947)) (node (lf 70922862534705) (lf 9150666030031676768320) (lf 70922862534705) (lf 70922862534705)) (node (lf 16846266603) (lf 9445669792535699652622) (lf 16846266603) (lf 16846266603)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688745) (lf 123156845821996) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794255) (lf 936847138716516372) (lf 1794255) (lf 1794255)) (node (lf 141303419347153) (lf 114361021104176) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466519) (lf 6420223628153316507676) (lf 1466519) (lf 1466519)) (node (lf 16443416725) (lf 13289021510) (lf 16443416725) (lf 16443416725)) (lf 1693419988264583224)) (node (node (lf 12617752724) (lf 878300895061114926) (lf 12617752724) (lf 12617752724)) (node (lf 139101174472891) (lf 7822257251347178405932) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838113) (lf 8707745983091911983112) (lf 8657838113) (lf 8657838113)) (lf 70926889590881)) (node (node (lf 26940786663433) (lf 1035953271707844708) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 9372081013107238862932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429788193594314358828) (lf 8707655917696434176020) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3326229))) (node (node (node (lf 9740205143286557491204) (lf 3375461) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607919) (lf 126455917625396) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302181903) (lf 103358119960608) (lf 5302181903) (lf 5302181903)) (node (lf 679987) (lf 140750105870396) (lf 679987) (lf 679987))) (node (node (lf 5838725143) (lf 15302418532) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 8855274910680699322396) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 15839158380) (lf 15101255833) (lf 15101255833)) (lf 17114816731)) (node (node (lf 53330676293657) (lf 1116999922052169780) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 9297969756748374245422) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1603345246266892356) (lf 666610812324053006) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 141304358904001)) (node (node (lf 1342104577880981538) (lf 92369177608216) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 11953868501719538221060) (lf 135799618560020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368015970476) (lf 114359142055956) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 129754989985965) (lf 117658213859356) (lf 129754989985965) (lf 129754989985965)) (node (lf 8486430125394151096454) (lf 9127223304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735759) (lf 13153894432) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593105864873598982) (lf 3359091) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 882803945067020336) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566565) (lf 130855172161606) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094446217) (lf 774704902311346204) (lf 101715094446217) (lf 101715094446217)) (node (lf 16845889723) (lf 9298275991627431346204) (lf 16845889723) (lf 16845889723)) (node (lf 2056411) (lf 6936642379230459625480) (lf 2056411) (lf 2056411)) (lf 9445872513900345131196)) (node (node (lf 15369314437) (lf 1008916280780783688) (lf 15369314437) (lf 15369314437)) (node (lf 12819325087) (lf 9298194943326812946490) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720617126) (lf 7305793436785970806798) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 131404458745999) (lf 109962437656616) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399365) (lf 12013649934) (lf 14027399365) (lf 14027399365)) (node (lf 70926084186193) (lf 1071986461069115424) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 136355548954736) (lf 516147) (lf 516147)) (node (lf 1744981) (lf 936856486645727300) (lf 1744981) (lf 1744981)) (lf 9298276040562678857908)) (node (node (lf 119859250954386) (lf 1026927928699289640) (lf 119859250954386) (lf 119859250954386)) (node (lf 68723839311901) (lf 9298113868637915480104) (lf 68723839311901) (lf 68723839311901)) (node (lf 1576329145255378974) (lf 1152996279987732488) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 2105473)) (node (node (lf 6912598055) (lf 1026938375871692886) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 9372062987713613070400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722712165) (lf 8781713106670514438158) (lf 62129722712165) (lf 62129722712165)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446957) (lf 139649520484396) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925339) (lf 12013699092) (lf 1925339) (lf 1925339)) (node (lf 1153054011731837136) (lf 130853695766576) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136316053) (lf 11543273516) (lf 117110136316053) (lf 117110136316053)) (node (lf 1368215) (lf 6420241642551826022428) (lf 1368215) (lf 1368215)) (node (lf 12618104419007622332438) (lf 1071965574978715718) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249018041)) (node (node (lf 10671546511) (lf 1026927929101942830) (lf 10671546511) (lf 10671546511)) (node (lf 139100906021037) (lf 8265042159511796252716) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 8707754990291166740488) (lf 6913040483) (lf 6913040483)) (lf 70926889394241)) (node (node (lf 10920724719606218145800) (lf 1144039662764933220) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1153027620096901296) (lf 9298276029010826690656) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 132507057823949) (lf 8707709960891962720276) (lf 132507057823949) (lf 132507057823949)) (lf 3490073))) (node (node (node (lf 92919001325703) (lf 3539301) (lf 92919001325703) (lf 92919001325703)) (node (lf 132504104607913) (lf 105565599039546) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448519) (lf 108856349188128) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 8781541999571487998020) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 16643981379) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8265006121918684200988) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 15973376110) (lf 15101239497) (lf 15101239497)) (lf 2072701)) (node (node (lf 10625756967207516209176) (lf 954870335869190202) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298010295745849426076) (lf 9298023799943902789678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 81373390077966) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751809)) (node (node (lf 1342130966965370914) (lf 105563317338136) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8412670172896167502018) (lf 135805658841139) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856929895) (lf 129752305074196) (lf 62129856929895) (lf 62129856929895)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 131951865233436) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453701) (lf 1112518859460280328) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017710) (lf 936857579513495584) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113260302033030) (lf 3506547) (lf 113260302033030) (lf 113260302033030)) (node (lf 11363716797751741530132) (lf 139652204838996) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008921229322191048) (lf 1112518862144634928) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852564533) (lf 129756331606096) (lf 7852564533) (lf 7852564533))) (node (node (lf 828746454143238280) (lf 1080971123422527516) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026797) (lf 7822194198753371848744) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389304349) (lf 81372987424776) (lf 8389304349) (lf 8389304349)) (lf 1153060609204256956)) (node (node (lf 15369412741) (lf 1117002671837872200) (lf 15369412741) (lf 15369412741)) (node (lf 17114325151) (lf 8265042170506912530496) (lf 17114325151) (lf 17114325151)) (node (lf 7315742819) (lf 8781532962685419290638) (lf 7315742819) (lf 7315742819)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3342667) (lf 1220741) (lf 1220741)) (node (lf 1071961176731410574) (lf 138549740404776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 936859236700815496) (lf 1153019920428040206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13577380161132323242032) (lf 7305793455477668479024) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 139654620758136) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5704818709) (lf 1071964475467087940) (lf 5704818709) (lf 5704818709)) (lf 974935)) (node (node (lf 2214830101) (lf 1144021519011135528) (lf 2214830101) (lf 2214830101)) (node (lf 68723570745373) (lf 9150368781461153497132) (lf 68723570745373) (lf 68723570745373)) (node (lf 794705) (lf 8707655911099364409352) (lf 794705) (lf 794705)) (lf 70927023841345)) (node (node (lf 15503532199) (lf 1144031966183538774) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 9150593976835685220424) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930661) (lf 936830091722489876) (lf 68727060930661) (lf 68727060930661)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333678124) (lf 123156980039726) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15906480325) (lf 1112518860265586708) (lf 15906480325) (lf 15906480325)) (node (lf 1153054011597390000) (lf 107764756545596) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7822230220957885309074) (lf 13087703092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 9150359765465805717532) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 13959618640) (lf 118211661586583) (lf 118211661586583)) (lf 8389615723)) (node (node (lf 35736342749213) (lf 1135014320159031342) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 9371900847131911159852) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 8707800026287440527368) (lf 15504007331) (lf 15504007331)) (lf 70926084087873)) (node (node (lf 97318121824393) (lf 1144040762276560998) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 9372081021903331885156) (lf 680003) (lf 680003)) (node (lf 132507057627309) (lf 8707745989688981749780) (lf 132507057627309) (lf 132507057627309)) (lf 3375401))) (node (node (node (lf 900812293645844612) (lf 3457383) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880044) (lf 109964048269376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13893165199) (lf 135803645329440) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 8781587035567761784900) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 8265042150715703230492) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 17180917879) (lf 14295834777) (lf 14295834777)) (lf 8658067517)) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 9298194936729743179822) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260036) (lf 792711602964267022) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956250849)) (node (node (lf 7315267629) (lf 136349643374616) (lf 7315267629) (lf 7315267629)) (node (lf 8412670172895966150788) (lf 1112470480947937288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897071) (lf 891809487940616224) (lf 62129856897071) (lf 62129856897071)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 94568469331996) (lf 59927477755949) (lf 59927477755949)) (node (lf 98530627489893313900199942) (lf 846751500763291656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567834702) (lf 882808885621522464) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 17985536004) (lf 3342701) (lf 17985536004) (lf 17985536004)) (node (lf 483379) (lf 138551351017536) (lf 483379) (lf 483379)) (node (lf 12396716473473078771784) (lf 129754385448992) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1728691) (lf 8781713136357328388164) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 954870333587488792) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 7231763262812585050120) (lf 16711753881) (lf 16711753881)) (lf 141304224768189)) (node (node (lf 12148121763) (lf 1035935129564659776) (lf 12148121763) (lf 12148121763)) (node (lf 4228243487) (lf 9298023803242437673012) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 1062927584633028622) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700928))) (node (node (node (lf 873787397950718084) (lf 3342661) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 91277957943850287122137102) (lf 94568603549726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1477220814650114056) (lf 882783596854009870) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974385) (lf 13959299104) (lf 1974385) (lf 1974385))) (node (node (lf 10109185075051545919507) (lf 3424633) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 16443220149) (lf 136354475212896) (lf 16443220149) (lf 16443220149)) (node (lf 5839167571) (lf 12617932860) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 130857722298476) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550660243) (lf 1026927928028200990) (lf 12550660243) (lf 12550660243)) (node (lf 33539064438813) (lf 9150368779262130241576) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567320846488993820) (lf 846751500763136008) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141304358887615)) (node (node (lf 1026919682631024772) (lf 1026937276360065108) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 70922862567473) (lf 9298167925027583557696) (lf 70922862567473) (lf 70922862567473)) (node (lf 909419) (lf 9445624756539425865742) (lf 909419) (lf 909419)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794253) (lf 891794094777851924) (lf 1794253) (lf 1794253)) (node (lf 141303419363537) (lf 7674737344151785357360) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023609) (lf 8265006119719660945432) (lf 2023609) (lf 2023609)) (node (lf 117112149942421) (lf 936857582130823238) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 4093878293) (lf 1080971124496269356) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187765) (lf 8855247897879028072492) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838113) (lf 7305793433487435923464) (lf 8657838113) (lf 8657838113)) (lf 70927023743041)) (node (node (lf 15503515783) (lf 1135030264486920288) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 9372026969911710318676) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429734148749317144620) (lf 7231916391796985692180) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490067))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 105565196386356) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465167) (lf 96760446189600) (lf 5436465167) (lf 5436465167)) (node (lf 1007715) (lf 114361826410556) (lf 1007715) (lf 1007715))) (node (node (lf 1677910035) (lf 14362894422) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 6862999529118679597084) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 1112519963803762768) (lf 14430150809) (lf 14430150809)) (lf 16980599003)) (node (node (lf 35736342732825) (lf 1008913530995081268) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 6862999539014284247086) (lf 139100905971885) (lf 139100905971885)) (node (lf 1603345246266892386) (lf 140746616209416) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 141304358969569)) (node (node (lf 828759099802173576) (lf 1144050657881211000) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 9372081028500401651824) (lf 1859779) (lf 1859779)) (node (lf 9298240007368016167116) (lf 8707754996888236507156) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3277117) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 105563585773596) (lf 15906250925) (lf 15906250925)) (node (lf 127007083520135) (lf 1112497968739041288) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507192090799) (lf 1071960072789655584) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1216014782356905990) (lf 3441009) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1532083) (lf 126457259802696) (lf 1532083) (lf 1532083)) (node (lf 1513271053890756680) (lf 140746078707744) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8121131109) (lf 8781587036667273412678) (lf 8121131109) (lf 8121131109))) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341499) (lf 9150666010240467468316) (lf 12819341499) (lf 12819341499)) (node (lf 1117010369560772760) (lf 9445372551661757775880) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224653501)) (node (node (lf 11611218053) (lf 1144021520621748288) (lf 11611218053) (lf 11611218053)) (node (lf 12953575583) (lf 8855392020763685584954) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846534) (lf 8781442890692871716878) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482761497348356702400))) (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 131404458762415) (lf 94569274638376) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399367) (lf 936826793187762190) (lf 14027399367) (lf 14027399367)) (node (lf 70926084202577) (lf 15838576672) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1237139) (lf 3539321) (lf 1237139) (lf 1237139)) (node (lf 466995) (lf 138553766936676) (lf 466995) (lf 466995)) (node (lf 14295916691) (lf 1071960077420576828) (lf 14295916691) (lf 14295916691)) (lf 16443547861)) (node (node (lf 102265185861778) (lf 878307491728326696) (lf 102265185861778) (lf 102265185861778)) (node (lf 68723839311925) (lf 8265042157312772997160) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523538463) (lf 9127067656) (lf 8523538463) (lf 8523538463)) (lf 1153061709118619838)) (node (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 9298239982621621616704) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040943843) (lf 129751902421006) (lf 16040943843) (lf 16040943843)) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446959) (lf 131952938975276) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925327) (lf 936830094340128788) (lf 1925327) (lf 1925327)) (node (lf 141303419347121) (lf 8707800048277673082928) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 134704470204565) (lf 13288529990) (lf 134704470204565) (lf 134704470204565)) (lf 1693423836756623416)) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 9297996777246626889772) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010214945) (lf 8781532959386884407304) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590849)) (node (node (lf 10920724719606218145800) (lf 1080989267981631588) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1153027620231151800) (lf 9150666047623862812768) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057873069) (lf 8781442893991406600212) (lf 132507057873069) (lf 132507057873069)) (lf 3375385))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106114751766697) (lf 136351522422836) (lf 106114751766697) (lf 106114751766697)) (node (lf 909391) (lf 135802302988320) (lf 909391) (lf 909391)) (node (lf 111830139851395718072385586) (lf 7674737355146901635140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 15436636262) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 15838666860) (lf 16711868617) (lf 16711868617)) (lf 17114816699)) (node (node (lf 10625612834976808796184) (lf 1135014320561684532) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 7084387489496965791790) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681093) (lf 6493920524759159963662) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929)) (node (node (lf 1342130966160048162) (lf 94568200896536) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 11953940559313576148996) (lf 135802974158899) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298226494919463764140) (lf 8707800032884510294036) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 12013600776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735727) (lf 1062957271447273504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 3391859) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363464596172608782356) (lf 139651399532616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 132506252353741) (lf 936845484885434416) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566549) (lf 140750776959046) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268876937) (lf 954870333855924252) (lf 10268876937) (lf 10268876937)) (node (lf 1126004373065261234) (lf 9372062967922403770396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389402709) (lf 7231790284410349322248) (lf 8389402709) (lf 8389402709)) (lf 1153060609606975676)) (node (node (lf 12148121733) (lf 1026930679290298440) (lf 12148121733) (lf 12148121733)) (node (lf 17114325179) (lf 9298239979323086733370) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 7674728318260832927758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 855780697969049742) (lf 123156577386536) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912455598217) (lf 9530433550) (lf 114912455598217) (lf 114912455598217)) (node (lf 70926084186161) (lf 1153051255569743904) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (node (lf 417831) (lf 138554572243056) (lf 417831) (lf 417831)) (node (lf 5704933445) (lf 13154803780) (lf 5704933445) (lf 5704933445)) (lf 991351)) (node (node (lf 119859250970770) (lf 1080971124227833896) (lf 119859250970770) (lf 119859250970770)) (node (lf 33538661785629) (lf 9371900844932887904296) (lf 33538661785629) (lf 33538661785629)) (node (lf 1576329145255313438) (lf 7231916385199915925512) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 70927023841401)) (node (node (lf 11342766243) (lf 1080981571400237142) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288176160) (lf 9372081002112122585152) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68727060930667) (lf 792714901499150356) (lf 68727060930667) (lf 68727060930667)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 98967723868206) (lf 62126769446953) (lf 62126769446953)) (node (lf 1053962173398220994) (lf 9933086740) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1153054011731837104) (lf 140749300564016) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136348821) (lf 13087637548) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023591) (lf 6641602571436743295004) (lf 2023591) (lf 2023591)) (node (lf 14430134471) (lf 1112519963132674118) (lf 14430134471) (lf 14430134471)) (lf 1153058410315284664)) (node (node (lf 12819095695) (lf 1035935128356700206) (lf 12819095695) (lf 12819095695)) (node (lf 139100906021021) (lf 9150485875051465343020) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181475939) (lf 8781541966586139164680) (lf 7181475939) (lf 7181475939)) (lf 70926621089889)) (node (node (lf 1333096279248805896) (lf 1080990367493259366) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1597507) (lf 9372063005305799114848) (lf 1597507) (lf 1597507)) (node (lf 132507057823917) (lf 7305793440084505690132) (lf 132507057823917) (lf 132507057823917)) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 864788446912544936) (lf 109963645616186) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040730831) (lf 108859637678112) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 9445624786226239815748) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 16644595832) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 9150449837458353291292) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 16577839214) (lf 16711950549) (lf 16711950549)) (lf 8389615725)) (node (node (lf 1335331) (lf 1026927929907249210) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 8265042160611307880494) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 8707529813608332689422) (lf 16443613413) (lf 16443613413)) (lf 141304224686305)) (node (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 140754065293363) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574827) (lf 130851816718356) (lf 69826572574827) (lf 69826572574827)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 3154436111) (lf 136349911810076) (lf 3154436111) (lf 3154436111)) (node (lf 40136939708425) (lf 1071955126732570632) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 13288128544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113261375774854) (lf 3539315) (lf 113261375774854) (lf 113261375774854)) (node (lf 12685090997) (lf 123159664394326) (lf 12685090997) (lf 12685090997)) (node (lf 1080978823360118984) (lf 1071953475719815216) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852433461) (lf 130855843250256) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671595667) (lf 1116999920441557020) (lf 10671595667) (lf 10671595667)) (node (lf 68723839311931) (lf 8264916056523206393896) (lf 68723839311931) (lf 68723839311931)) (node (lf 191323345518676) (lf 8707529810309797806088) (lf 191323345518676) (lf 191323345518676)) (lf 2089087)) (node (node (lf 810742502202294404) (lf 1135017070347386952) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 9371810785588751483038) (lf 8855392024062220468288) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8255283307) (lf 9445615749340171108366) (lf 8255283307) (lf 8255283307)) (lf 3358983))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 139649252048936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 876623) (lf 81367283269652) (lf 876623) (lf 876623)) (node (lf 13577380161132323012656) (lf 7674728336952530599984) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 139654889193596) (lf 1515699) (lf 1515699)) (node (lf 7852433429) (lf 1153029268759904324) (lf 7852433429) (lf 7852433429)) (lf 2040055)) (node (node (lf 4093911069) (lf 878297596391964716) (lf 4093911069) (lf 4093911069)) (node (lf 95507501207548606221221916) (lf 9371729710346070769708) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1056865) (lf 7231970428395444469768) (lf 1056865) (lf 1056865)) (lf 70927023808625)) (node (node (lf 11745419427) (lf 1026943873429831776) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744829) (lf 9298167929425630068808) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129722662957) (lf 9932374036) (lf 62129722662957) (lf 62129722662957)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 11216124835161333678120) (lf 131953073193006) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1695823) (lf 1071938082557026324) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 8707746011679214305340) (lf 1007733) (lf 1007733))) (node (node (lf 7822230218758660702340) (lf 13087752250) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639465) (lf 9297933718055750565916) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 16577593424) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389615675)) (node (node (lf 53328528793629) (lf 1144021519413788718) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 9150593961442522431532) (lf 106115557073053) (lf 106115557073053)) (node (lf 8634112179769926238370) (lf 8781587002582412951560) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002361)) (node (node (lf 12416589993) (lf 1117024662070427760) (lf 12416589993) (lf 12416589993)) (node (lf 811075) (lf 9298276032309361573990) (lf 811075) (lf 811075)) (node (lf 139104127590605) (lf 8781532965983954173972) (lf 139104127590605) (lf 139104127590605)) (lf 3408169))) (node (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564880040) (lf 123158187999296) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16040714383) (lf 417824) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 9445669822222513602628) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 878296495538143256) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 9150539909450900865052) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 17181892736) (lf 16711852185) (lf 16711852185)) (lf 8389566573)) (node (node (lf 1859747) (lf 954870336271843392) (lf 1859747) (lf 1859747)) (node (lf 4362592287) (lf 9298276001523035996206) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 882783596853854222) (lf 1892455) (lf 1892455)) (lf 141303956250817)) (node (node (lf 499757) (lf 138548666662936) (lf 499757) (lf 499757)) (node (lf 1630279) (lf 98415417753608) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 936845484885409824) (lf 69826572574767) (lf 69826572574767)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p34808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122a040c0810026020a819c7010a4506a60258fcc834306a400b81a0a0630174119809ea05f055416d484d88d22132816c7d702e5201e45186c8857b0af440d8806a057008406f5029914e1b22799c17510b33ccc42c502787c211641fb50258f521ec645987b0a0470f8402083f8a0430ebc736485b9306263c3a0898a9047216c4458822862f0a3c28a8316a03f1bb43974efb8e021722130cefb04c140766fa84bd1d01406e77d825ca033014c01b8078a02f1c9c11a8620a0230e3c8088158a00b0bec802811ca02b2a2453f87411509404e2a68522a0230b141e5487b915221ea804c0132011403e0f1811500f1225e44b866ea01b006c09b500b803a068a804c01d033d401e374813491033f6c4204073910222cc420407180e60004038500585a20f2a801c7b50fb605d2800c78b0f0a0bf41e54fff81861f2645087c890a722a44294ffd837208e27fdc28f062d3fe618182da9fef16c42d786889feb0e940b94ff387c200ec21c83f89fe3053c0b94e8f834a0a8c16d484d88c611bc74747d18fa221327f7c02308ad3fb608180da9fd71ba418b4fe987ce1a227f3c2fb07953f9629f85229fc70a8c06f4fe18a82148a7efc4b50a49203e445880e8f73204c3dc47db91161f6a7eec7f504b93f6e45988589fb300ac7e94fd780a602727eac02b010d3f4e21f8fc29fa30b2c34285909f9f078c03f4fcd805601ba7e5c20301113f2601d807e8e0f1c1c38686889f8f016421684149f8b08dc3124fc39f6a021a7e0c4cb01b53efe380820b029217247decec901113eee442885c9f7311147dbc2930522009a7dacec90b913ece36a878e9f631e3c30b87888fef219c3fb4faf90be14827bec0331ef93eb6018813b01093eae0d88eae9f53152c2474fa78062022c76485c6910b219c4424fa580820fea306c6150c1a115a790c6c1072e3c82397c6c10e5d3e8e05580269f4300ec21c83fa9f3f0c040f34f9d8db61ae439c85ff0e453e6e14680cf05ea0ab27ccc64709413e5e3c384f70f1520f641e84409f2b207c4204f9380663e460438f8f89123e363dc881310913e2e1c883cc9ea3021c3d9806f0f5722843d548c19ea223027c4c8b311013e1e1c8876d07a50c36143830c9f0b230c4604f8385a20f4a7c0cf7b010d3dfe3de881f9166207a7bec08507da3dee3dc8813104d3de643088b1107d3dde08b807a8ffb22a43fe4f7581760a6a404c8c310111b3e35b86ce9ee73934724841d1c813dc60de85929ed30e347b44f6f81da129c26a4f6d9e720a6a7b5c6c10e5e0b4426f4f69837209a411b4f678c7618dc3188ea29e331afc78c4f3b850a1a4c79d4f658d52174c3894f3b8d6e0b8c79d4f638736185c0dc82409ec31afc1808f189ebf0e6c30f4f5d859e0b040f346d78d7e0c0436b4f538d7e1b5a76fcf53034520060e882bd1dbe1f723cec79d10010a6e142829a9eb71b04371872a9eb322e44264f579e8e042a7aac28d06ba0bc435682ac9e471b0c7914f538ba61c627a8c8c311453d1617686b71e893d3e7a181d48fc7224c3f14f4d8bb61c627a5c817114f22a44534f498d521c5a7a3c79b11593d160ea86cd1e871f8c44988aa9e830a3417882ac9e7f176c10a4f3d85da1adc14286931e771b3414c8f398ff6229279bc1711e6b1ec4799c8b30fb13cc635485d30afa19fc3894f2f8d5a1c5a40cc79d10313cb61018dc09e5701e421e487d912621f2794c6bf0d463c8c16186d6912b1afc35382f70dad1f4645c87d08f431e8444a866e9e4f213c3e74f258ff61f42791c5590b251fee45c87fa9e431bbc39748038f42200c15e47e1902e22a43f04877918621da78fc0691a393c7608482bd1dbe1f3a78dc1c50c26165278cc6a10dad22464498890902b1a0c16d43b1902a0ec23eac41d18191e6e3cd87d49e2f0a3c36086ef0d113c5608b807e9e2721dc46187dc9e23080c2d085c8909f230c427423d8dc61cb211dc23b059e08f276bc17d03911f2e411888b0f951c7614783170cf20b6a38cc71d0ce61c621eac6c3038215742c843d187aa0b041e84be58882022c76b8832975b2eb45f1873d17c93c3e05581309e1b1abc2be4f0b85fe079a784c3c907820b6a410c8a110413c1e17c81e71e0b0b3c1e64805844e0af43f888a9100910561f184149e070a4c07b8ec69e0306f42ca4eff838a15642c84efd84b63bee3d888b30fe93be604e809f00fa01ec07e839905fe3b1a3f3c8b10fcd1e5e04387b30f2e20841f74ef785e20f3a77ac5231de71ed43f6c88b10b51e663cc87ec9de316a422b4eef8ca21282776c6430b5217aa3f4c8b30fd13bae10e80909d973b2c3f44ee988f2127a773c5a7043607ba428c66f10a222e444b4829916220a2772c62d0b8d3b8e2d085c69dc30af43fc8edf9186200a76ec1e100f93b6e08381709db31f9c76bc8b10f5d3b5602780909da7116c3218ed188ee127a066c39d0dc60332767c43f03dd3b363d787bb91621eea765c8b30f793b2644288670f6d129623c809e8947128c22184a4819b1b043b0872e818b031406680269d8f1b0c0de82da9d8b11fc0514ec3830a06540134ec186fe05941dc4ebf8d82186475ec1c50b2d3aee0de85909d73137c07a85109d6f15542b34eb585ba0a1419582989d67018420c4eb185ba0c6c1d94eaf8aaa160a756c181031e009a364c6b70d91) (ReplayFast.packedGroup 6 0x455e0a78f0e9dcb166c77251558236044c16d515388de1e7a8a8c22d0135411e04e9047013d453e2598688a29b0bd4156514ba1f2022a052c021014a069414a80bea29308cc11a82daa28f045c8a2c05320ad411e1cc9046a28700e40298edca2831504290513f88ae04d43788ffaa27b1ea489dc7b120a944e60c58026a26f05f416d50d1827643448834fe382323f8a89ac4db05b544ce11a80a0a26311fc04e512f80b6017416d510d88ba4432896c157205d3c4e0d88f13112544ae4618136a25300fc893c45d09960fda892c01d0349448e40187dd03a9044608c811105b5440e1f19102a24344640b887db0f813ae608b8eb89e2b00dc78a511f807201ea88ec10f05b5446e03182daa23311c488bc151011d445601b811701b5444e1ca8ffaa223023c7668084a21f0e5440d510d8af2427a885c04500d9442687c8084a20f041c03651058a7e147a881c5a9209541767bd905ca20343dc76a50ff8306009a87ec0d90d66036a829c47f20a543ee04390f99ef60fba87bc7bd0f62021a87ac5ad21e716ac34450f18dea1492877c19f034615dc15650ed8812085c2bf861ea1d7007403c50e983f6169c7ea90e78f7220f2872c5a70f8d438e1f0845d08ad4386791861ea1bf135c2594fc1807e3f0281ec45d2079437626b90db815a12ca86cc021034540f62bc902281c740f415640dd81c6005406e50d78a261a2286ac04b00561ebc3d988290f56208420481a907de0fb443cc5550362160c34d887910c2159a869c393103543368668084a1a34094042509f8b52083c84f50cf828a12f47be50cd8f661eac03650cb8f5e1eec855508b8076422a0d9c7b70f5e1e643dd81b2a193002404850c788ba10b42bc9030a18b3b6477350c3845e1882860c4bd07d942fe85590bd8f7a1ec404450bb8dea179a85cc7e7216f1ebc04550b5808215e41fe50b38f1e1e343718732a1630e5c3778732a13b0fbc313909ca15f15642c850ad8ace21cc41a50ab84323b52854cecf1edd429e23982231edd4296221844f0bd5428e26583fca14316a484fc6450bd5419e2399066a13b15842f5509b8b5a16ac84cc4c309921a2284bc827212b1ee4042509389b60402848c43300f9423e22e85750bde1aac1fe50798076132c83c508d8d561c5a845c42d00b201ea844c2db210f03dc07d8026a10b1eec04750838c4e072c13f4095812a3b2c0f750818d5e134283fc6f90c6e173283ec5b90a4941ee00d807aa0f310e41fb507780b2009a83ac6f90c6e1722839c4e7082541c610c906f0f7a0242837c7e90b4208643e3800f03dd41b620f83ec8fdf1fbc0f7506b90ae1482834d03b00f11fbe3f7883ca0cf0114775486f90de21e2832c17d004d23262638688901b20344645063828a00c40455061807e0ff282fc5730af61a2282ec4bd07e1416e4468608a0b300ec02c842d00f9415e01c81e100f141560158084a0a708c404f5037808a023a80bc2091fa93fae23d84129f5711fc0504f6f808a024277cc47d00be028a75cc0ab01b53ac60438eaf80020242461c6ef072e3fea45cc21d1da922de01080d89167085450348b183ba079416d48a988fa017c04e48a1808a1ebc3dd80908367024400481ee835b06cc0d6825a900300ac400489f80a63be23cbc0330f2d22763628eb89137118481b408388c2020a44cc47f202d225e35e8f6e91271aec7d548718d763aba2c2c6bb0b09160635d85808b071aec2c143ed87b20fb21f8c3d907e10fbe1ec83ee8d971adc36546cd8d6e1b3226ac6bd09a91c8e35c8722880b0f6c202440b87b6102a204c3db08110a5e142829685330a1414c429d850a0a72203c3db080d21ae1bd8eb090370a3c7f5479390361e4a406c81b101920de45488368f4722a43d14813915221c23f7c8130fdd1f3640987cc8f8b204c3e247c791661f1a008c8b30021029e43580a6906321ac4184873912621ca437c8b9112d219e45c88b690c322e4437480b9172202a028c8c300a1204643388108f2b22843ca482d914220b23cfc8b10f3d1e464588790907722c4430466f913e19ba41cc89d0cdd20de44c866e906b226c337444190721102419c83708811f1e41a84408f4b20ec220479f90661102053c7c7014d01463cf80508f471e8c02847938f4a0142008c79300211e563ca80108f231e440084ed588da3b52818c03b07f13e861f08fa09f3b0e247ce4f718d863dc211ec6c104793e961f08fa49e371b0c78d4eff8d863bfa780c6c31e0110661f1841888230f8c2084eb387c63aca395c6c10e551cce36087328e5b1b0439644b387ca12ca1fbc3e107ed1cc63608730855b0a3415645938d86164a75ec6c31d79165e36185968b1f1b0c2c74eb58d3a3ad275dc6c31d75164636185908b2b1b0c2ca441787c6105a209c3e30825157e1f3855e87eb0f841fa43fd87c20ff21fdc3e107f50fe61f083f889bf1b1426f4fd188fe40c233ec67d1fa13f5e23c8fd691171dc47b0486591162192828c58d0391413e219807aa09b207c3d4504b88f6115a824c2291dad411e11482da911b219c4464fa78b42080c7d350458e42182a821c47f208308c430f503f85b6016c04d503d807a068a81dc05500ae0b6a400cfcd00da0bac4004f139e26074281cc41d006640d42455037805640da3d6c8130f5940de041903590821ec404240838842)) (q (ReplayFast.packedGroup 6 0x4b768d3806e900b0df440252db80a6129277ecefd01110d0637e8340a5b3050c7fa52d7854a067a96ac1db02fa067a969c0a9021e037a968c21901214b3e0f08280a59b15dc2b88688a597481c8fe52c98a7a4b1e231848ca58b118c24551bd888e46f2961c03b07f51f7e380859b1f690e0e23290c11f2a1f7a15ec28707060af2960c4650c5612327f7c51506263fba811c45920454afe0fd80868b4b166c2d290aca1db013c3dd882921da024295ec1430a8240ca95dc13f01154ae6017842307d94ade01983ec90df15542cf886f10e145e641d87bb0a8244640a8804322f14ad6217849ca567012c20452b18412021a7e9c2091fa54abe2a884a2a55b3b848f252ab82824256291909510bd4aa638785e8a54f0f0c952c1df05014a8e0a092a1a44e022294fc24f02e5476617091d8a237018488d529d806202147c69246a5370b540f3529985fe047294bc8af0d994a5674e9293883a3a4a930c423008a119c3d787b30f761eac048808f00de49840748387035e3c761758f1c913b227428452918096107c036528f8092200a946c021002e037a815c03d2056069a945c1d125133d0c3664845908a12227c7cf8f0109412e1f1904aa50f017c23e8412a50b0bec1e7528390c222927f7cfef02694a062118488a4ff004c892527d88ca18cc245527b9e720a72889c135222604c293cc03d01be49de01081a4a4eb0c74533440788da101a939c9eb141602ec509527188ce1222937ca1114260fac50c526d8d221b2a935c6ab0e2549a61ce8730a4cf29342428a4887fb417c02083fca4cb080c0ff8e6896972d2c5a98b4906362d3a5a5d26516960c945a15265863e0cbc5a0526399be107466840ef81e603bc0135261884600bc036525f8066021a92ec4670121496e60b8423196d49663d888410915495e32091cea4ab3dec045510980664422929c82107dd494607c8026a49f119c049524d88ce122a925c455088e19042f352498d2645b245fc79d117d3e060198f8107d9491e230848aa48b1b0c360861a9a73013c0228d38a48701140375241807a03623cbc3d90f2d01960328fb6a0b700f406e80db051a416a91fd03b00fd48f63d78086a477137c2068510a47311dc323849aa46f166c232879e9f7f166c3158fbea46b18e424652338b6e1e7a842c045210a1eba918c48f0b8e106c2b083faa45f0d0c1a082dd053948b6104862d0b91457e8af87b4a45716d43cf5229828a47f4913cef30a414896420881f2181488e23187c6a437486c420522189ca104a90fc0b3096548760278408a4371ec490cc203010d485e1cc8238a3ff1ec43dd91ff0109485607d80f100f5484e01991b4a42301ec03e81b922a9483e23c849ca41b1c8429b4fb59f6a022a203c04f080d482e01d842d113d48263808524a40f3e342465205805601147b7808f1f9a01b41c380e9048a06bc4005203883a466a900c11505430a8406c51ff8002023a8fec031028a02128fdc033010941f61ec8033097a051404287af0f661ed43cf88210fda41f41f851f9886601fc2798412a3ef0a74792810a8be322540cf45e98bd211242f851f58c2607142c847e180d23d12373c0271f6e06fc16d43b98fc20ee2372c6e50dce115a893c03f0856449a1c4c3890e4547ce009801d034d47c620e8488a3df0f642118796a3db1b8418651eb86b60f3a8f4c05f08fa027a8f3c6db0e45479634b82e7065e3dd28f1c6f91c2d478602c841309da01ea8efce2f0df238ca7a3c69102123d1c36543b587020ed28eec4592061476e1b48f9aa3b302ec08451d786fe47563a782e90d963d2c1da51d38c72020a8e8c4670916212404851cf8b5217b28e6c6e30e5d472e22d849a9e271ecc3d888211e260fba8e4c0010109471e322847f0c3d121e29e8486a38b20b404151c3828240d48cd47df8a9218bc243417b82f605e43ef4f1380961ea4415806d00de10241758f12a38316a42f3489390de224a8dfc7e30ffd458e8b18f0e8fbf07443ef8566a37b11542f547df90c21f7a8ddc05b1e1146e63658f4b0765441e01691069193133c464519da33a46de01591b5828202128d9d0850f4d110622091b18fda147a879c5f10bd61b9487951af8f2a1eca8d6cecd214d46ae842883e90931f1442451a98f3e20fa8d3c7ad1091469602590d1805643428d1c53d0911468640d8136a33f15e410783fd213617aa416c82d108546763d888412337152c24451998056171c7648086a32f3e3404351958b42439a8c9c7bb0fe53f3e08a8fcea32311c40a88092a2eb00248ba518f8f7646028c6c01b00fd462e2d486209eff3dfc1f7505b81520b6a3d2d05b0f49406608b9018a313072c13d518788d643928c2c5590d11460e2d0879ea303013c236808ea2ff136c2094fed805e0fb403684b51fd945f643487c5223145ee2d087c6a2b3132c8ac51798a66134c2095177843a024a8bac5a103fa07ba8b9c5a103dd443e09a910f0261227e23e8059082a227c2094eeb88e63baa8b8c4bd2182208c8a0516f8df21534293516d85c61b2a8b5c2231da945a616a8238a2cf169c0fa5165a2ce030201ac0350096107c8b25167800e01b28b2d107209a43028b1c3950269430601a90c0a2c3219c381512182a21504890515f8fda45028aec5150a2615be2b785750d11456e8a091190f8a217a8acc42b07ed) (q (ReplayFast.packedGroup 6 0x4e5e9cb83eea74710ec9bb53a1802230ca1a1c1ff06854e7e15281a0a73b3e3497b539b850e0a141409399869a0d7453247cb887e1f2a3efc20b0fbd47de17091f6a0df07f483753458d2a4d12758c4671d614e162309202a3f301648fc4f4785de3d1a8ebc68d23ad478621991e0805b00b49c2538184164e0279cc2e31e714d0634a9340a66b1d2c99a53958d1e1b3295dc02b257547ae17891eaa38f08c48e350cf87b2433a053c28b014d4d9e22c9366a7230e3c94252d3806e4b4a998c2e326614b5601c92d4a43b11b490e51ed870a47b28acc03f22b1476e35691daa71f1a8c36b537b889e17b2906cabd15121d3c55f40e381c606823dfc5a70f7d4806143828903fe169c04381f39db207ca7cac05908623b72419cf9507dd1efe143828903fe07ca3cac0f102b1180e3da91fa83d70e3411f40118c0607ac08b87bf087600dc03d801119e611cc01983d905160a2402187950b4e20ca608c2230121180e7ff801119e611cc1ec8c3f242615040a887af0f7620ec3cf80930c0614da3dfc7bf18213de63d7883b0a6d30467ff8c5295cf17fc29b47cb8a7a17e430192c91ef214da3dfccd903d61efc08b8c112722447a154c53f2419030e019814521821f2c0614011802207ac9ca82a90862332a154cfff07b24e3c8d791fb00861edc408847718a62fcc665937b082631fc2c6858715ce32940a584db05512b9e95b8edd19310aa6055803705060a1c142920105b60c3c09a8ae70a2a144c1548688a72b0f6402791af271f050463f537f8e5e18820f5c03307b20a2c1448c15008a11c40f542a182320a8295bc20526fd311e25a80e1054a31b2008ccd90f7e0042608c3d9008601648d7814118e91efe233803307b20a2c144804f083a1e448d7881d107e0fb428c848880233364233801118fe304466541eb8f221e543d787bf03d6021a608c47b242645e43d741eb812207ac4194011a71e30440a28139083600cc1ec828b05124e549cc92b7096a146493888410022013c62380371d714e6620d93979042210c8d15395a71e050463c4c11828a04e420d803307b20a2c14493950f221e9c40e883f256e14649388c4b182202ac01e8feca72b011460a538f88360f649c791af23f601143d88c11272721048d1538fa71e4e4620d939124261ec442093530866330a9c8c43318e9311e2198c46a71f0f6402791af85160a2401991af23f53d7e7af861aa65f00e4997538d87c64e2e05592e9004d3aee2ac8ebaa71310cc78a4fff80660a2c14291fd097a3ffa96bc03d25ad4176019905d23f93ffe0a28fff0f654e1e1ec8f7c81870a2c14284bd01854e161458285020e02fa9c1c42d2061477621b91dca7030a1c14281490e020d0a9bfc287050a04fc1d2833ea44b48948cd537d88c21084959537b88ea4b928b8c13d22e14de62a09228a6ef116c328849e9dbb00e476e5375829a281a9b9cf7b20c54dc68aa807ea6df4bdc9b6cf8d2601413e02c904ea6d711d42095175907e1eec42087e9043245d49684eef88b63bba9b4c0c7004d468e23191a2a2cb118c8cd4fe9808a44627d7c3e51fd11f362a58423005e12f4083813d1f5e1eb43e69164906b20d4439856aa6cf11d4214849ea6cb1194315848aa313085c8c453638c963b429b0c3db08d21e7a9afc61f0c3a0e742d8872ea6bb15841fa50a3807e428a422c52108c61fb4422535b88e245e285ac45d21694d6601d842d07ed4d5e40e882710421eec3d68843012201bc126848aa5c30544238854125c14d5609b80ab02994d4e233919aa6a311c40474ecf84323b3c968534f8c9610dc22c8ed0a423014c82950d380a63f5c90892da8c470d54869461d8c46113c30e4f39a6623ce4924534d8a7a48dc42b9032a69702ac097506587c6018c83243f387e6134214dc69d05354d2635980d522994d1e0da85fd10e14d1619985c30e054d0e17686caa6830ce414c533f85de49b299ec2ed0d9d40a681488ba9f7b3ef42e5533b89fe036299cced922e54cde40487f8a2db0ecc349916ca66b1a3436553338d320a6a998c69305310c36404830ca65f07840d1532d9f0a479a995c6df06194ca61cd8730a64f0d9c38c5325872618828b6cf4b22d94c8e2339085a10a4152305c4730c15475634691d4a6431c1c3c4531f8736473289ec02b008a44f403750a98f5e1eec3db879921510ee617283b903a14c7617b82aca1db11b4876531b81160d0c407c80f0f694c668d69054a62f193c38785eca62b01cc2e45313842217b2988c00b01214c3e101808aa17f07ec85f530d8b423ed2985c8eb004d3e2e17e87691f154c2621784a2a4230e649084f77806e3dda970d2e10a654c1e3e28868a60b0bfc16d530386be0f42980c14101114bfe102814901114bf614d869f0d321492947c047251d4bee02f8026a5f3136c2c682daa3274b448c9825aa5ef152c2464edb827a3b6a1a0c3a706814b76025842125b94bd623e805f1152104c979c14f09a614ca96ed2dd01053f3e01c8fce8c17182c04852f1802a04d2977c10302e94bb644085229e3b3dbc0d78045011e00ac03680e9070e3c72975c23123d146ce08b8080a01746cc0364e5f83fe397a3e1c0132015182e3e1888d0c154ba600e83d508294b9e23a843125cb016420a52e38ab2163a970c8690f8a023a95ac47525694b7e23380450916) (ReplayFast.packedGroup 6 0xd0602882111931014602893a0855f022c407833e8133078c03c40518132014422d8479050e00cc15780c3010a1edc40883570ac2442420d8ca5040a4adc1a08c8f0c9a154424d4357806602143db8811050e0d5c636820510660d0437a8c8f0c9a17a21abc033010a1ed43f687b71022116c95b85390bd617bc32686f51fca39b2061c149028231b204cc0c30ac202641ab805108b611e41438033182a1ecc41083f1096a3ffc201814b180e07ec0f98123024216644a0845688071e4c62943578066319c62192130156052c3d9882107e212d433640c381860abc028847905160a2401983d9182a1ebc3c88fff0806199414382850cd60d5c1b481fb168119ae0fd866a8807010c20d82850272050461f80ab007a0a9492080e109ce07ec2098b45080631d212fc21704bd21560a59156818700cc1578c150f6620841f680c3096a1ed43f680510cca1bd43878fff1fca31943e7c0ab029619b2061c3190272050406180ab007a311a3c9c0ab0cdb00f415280e08cd70a1c1428ad706a22b62332c45b0bde14e62cc81f2872f145486b428380660a0c1f742af81323262141c8270f724afa028c283013214e4674856100662d1c65087b70f66204441083f10a3a326402892b718fd0146636856122120f648d7801105720adc2d98423083a1e8c02888bb0f9e3ffc01980850f6a1f6c15c82af0cd61994085854b072e05d41d787028a730a0c04c82850a72325c63c8fff0282312c152814b03f62b5a29cc5610132004433682b9051619ac15b82b5050e0a2401983d9180630543db87af0f661e6441d87911042010c1f78423083a1e8c3c988c710aa13540fd81f31dce07b421f8cf3042e11fc051814f0a6614e42a18722980700cc6338c4324260504055814b0f664424410842307e2300c25a9114995b0a1c1448ee703da332c6564bf18a8a4b1a141cbf101320a0c674cc97193f399c63c9213101e4ada141c09917e22d1c5f880990506327c3138bf699c7085c0f64ca18066021c0429213067a31b264fc6271926319c37e921319421ec43208841193e119497b4c0785160a1c144803307b207ec95f81f30f6e1ebc2d387990f22301c0f680431997085c7624c439ffe310a60ac033257d07ce1438289006607ec0f992be97e30a0c04c8bf118f23ffc0a08c151895317e22384550bdd30560a58c9703f6281a5f8c62701322fc45fbc03325922fce7c692be97e3319c90987b117d721049644283813217a437a8283168e325c7338833850e0a140198832968f0a1c1428033072e319c6368833840a052498d42838bd21c3c37a883319d231e4909814105061ed2419c70f0dea02641428fff072e319c6478c3f0c760a940fd8b46872f484c0a0854b1de90a0e3f68fe481334e8414180990c9e19443228beb23d233cc66588330ac202648a383e90ca22fac8f4843d0506193c1cb8bf1072a028404d834323e61ba47974397850602643228cf30c9e0e5a536d2070109209626b8688872f1cc4900428397d647a404c86510c8a451c142882504ee3c041418bf30ba6064c679836f14ae29b4302839714e52fce1f491e9087a2fc41ca80a101360d0c1a891f297e30a1c53b8c1508463362141cbeb104a09dc5f981df03b20a0c16d805b02aa026a412cbeb23d2026432786510c8a0a0c13a83bd0786338c63f88250136027c1a1856125c633cc4198ed702aa2fc416d4beb813219145f54bed803200940cf4beb97d631fa412c28307b2004c00e804300b6017496b819f235e0a7c09d8bed05b51fae14f81a08687110c22785ee81f72fd420c409998fe026414180fb228e0a1c14283430ac21fac10b827b04fa07640c981df17e629941c5902f207d1fae143828900663b643f5847926ee106c1f788250f32459a1a1c0990bd20d0c23c8eef17ee09ec13e80a103be0e3c3bd83ce97ef0a1c116881b148a07fc65243438bd21bd404c828301f6451c1a140fb846211fc2d491c720a6188413d827d014203ec1ce82f91d8d0266141809918be09ec13e809b03be07641de805b17ed026604c8c5f04f609f417c83bd17e640be141828503b2064c16d88dd01f640ba62fc28318be2fae10b8beaa05f03dc7614beb99e6169c0a093ac81330f6404c8141235e010c852809c813317a41418ce304fa08b4114939b0e2246f404c8beb08b64ddc77781df17ea13d45f990f305b603dc2594ce3850e0a149cc4beb8bd24e6c1418c5f228e08a41168099012e077c5f54c5f846211fc2d491c720a609ec13e80a101f60be41de8ec68fd700cc14382891db2338c2d381f5182a1fac2119252980f3ffc62f4bf797e60b6a5f5c5e90e1e072c1418beb17ea10640aa8ec697eb1b1407e82da97d70a0c0198beb205d2fbe1b7812106ed2fae5f58bf117ea2fbc5fb862f25b90d0e143828500664eac0a080850f6e1e644088c07068632b2603c46521721efc60353af8846468a9d6c287051200cc04287b70f3207d285cc42323394116237904499c70a1c14480331cce338c63c85a703ea07fc09f90b8a75700cc7338ce318f207fc3df814121714ea61e182808187030c61f5201994a33e40ff872114a9332e01992011ccd20ce9d4883319954ea63178cf89db30a1c1448033195a07fc0438ed903d920ce019841d1066491a8a3d3a11ffe451c62953a7828244229d2d361107d)))) (q (q (ReplayFast.packedGroup 6 0xcbc521522b8066021c3d888410f5e0f649158796a80f166c31585c6a80b11cca01c223280306cc04353ff872e04da864c0870f6e1ebc3cc87bb219245ca92ac14924a91f7e0a487dea457119c915924c9eff0114019846723a23dbc2df8f7e844b03a41c3822510014f8601993e0a7fb11a478953fb8896111425053f980be104a809c1410df2404a303c6b90d76181a9bdc4bd1a41323e1528c8ea46715849bd4c438c56119433248398116158487c4357874a0d12006c357001a3932060c4bd241100361ab8c431ab60d5c9198e9d00664ac43db8799041247a410b88a9029e017c1f18e270b4207bc004800d02ee03046f6803d1f45030601992b10f6a1f6c3d987c90f561edc442810702760304035816f04ae3b62053c0a710714fde9db87ae818300cc083813b21a20fac06053f3a7e637b29fac41f03513f8e01e8fe2a7e73a2c71391a51ab5435695f846921a9327e8968ef8988748cc2198c9f08fa014c20a867d188502960198561014a37b29f8c7b7111a31d264fcc9f24654fbe1d78174814b04ec05253ed87ce05fc01353eb851a037a919d23300664ac43d7835722723a2a9f4ccdb19be44b29ebc41b219d48ce1ab8e9c8b6b17dc298435786ae394c101846300660f647008545010e1ebc3da87b10fda21045f881412466148a1abc5b508460d5c31c8d6327ae0d5c31c8c9f201d4f5e1ab863927ad383e4608722913f0a7c18243578b6a00cc44f92b10f6221041ab8e0e8c13119430453e7883a108c6a9435786ae00cc44f92b10f5e0f649f38c9f246e38c29f3c033113e4ac49f2c7b110822fc21abc89f0b6a00cc95887b110822fc41ab53d7a52616d244fc03303f6021c3d8884117e238ba2dac89f27be394c9eb8d3b08c6080c01980870f5e47bc2da93b8a7af4f7c729820327ad19ae232866aa32f465c92353e391320b6a710ce21010d4f862308f12a7bf07ec9eec03327b7021c9ecc7b127254f5e231866a9fa70bc416d4e218f6221048b2489f9c4210cc1f18039180e227a64fc7bf193d38867108e531c921184700854b04063e4a710c0331c4218e410492b11f021ec4420848b091e145c7e953d597e649f2710c03327aa38845f99164a7ab118471781fb27a715147c953d180be11f420a91e9038a31e29e7c00922e54f3626682ab01bd1e962cd87a48c13166c30453cb9f7617329e4c14f0a654f1e15180dca78b02fc41f53c38f8e22222d2c72f0c49168e2d185a4a7831d8c11e53bf871a0f329dec59b22a54eee1d38e2c9e67150495e81431e654ee61ec879ea76f166c235879ea76b1e0c1e853b387221cc2037c06d00de4ec608181cb24f14ebe2328e549f5321047d452b98b1a106243cc04b08c200bc420883f1086207c41487ab25720fbc959887900dd4eb68608dbe84bf053c0b0825ea7570d9c06e53a182fe157a2e4c5a103fa17229cdc3d9017d097e12f8ef8a733072c0d2537b896a49e29b9c59b0b914c6e3808d42a5bb0384963c021034d0c3618688b4a56f16848d4486d9d6e21c443b886ca07f18b474f4115822a40fa94fc365034945a61689168a4a70e3c1af83caa42f32048965201865e3ce28e3c7e922e5459e0578026a2af3d0c3655147851a0a440d251398b424d82899c63311e544566769154a20f0a3414886770d0a15f40d250d9806e043c05480daa1af078c0ed82daa0d7052c09a4b2584a2091c592504d81e20b6a81fc2a3248140be3158e54a01f18cc7534fff8072014c807912c98eb169c63a4c9f88fa014c21984150b1a104c26d83e3180e00e464f807f03c63b1c8968efa993300e40f18c989e0300840cf4efb846a3be23dfc47d0f7d3b8e1038efa9db307f47714e0f8846358c6978d3b0c722fc26dcd15310ad33ce1d7854702e533a6055814b01b5338e9b088572579332e2a0813d097a41aa656c0af026d3286081850e993f046c8aa912d22653266151819e992f22142e54c8d827a3232649c7211761323e055814b2481323625e914098f322a490b91e898eb086c3044c6da58248dc41f4c659d16107c6ad4c478286150495e88591fe9310e01c889e987f15341d48172980f014c01c8fb6980708b4050838f04f92fde0ce9138968f06847aa8280968b005486c4b41851a0a440d34ad783be0a8c0d049419de6022a419c3e3087a238a407c44708aa17b23f8c05d208d1efe36186c500be10623d1c149028a36e23c9c1491c1d19b69b990c08cd700cc332d197091514e60a28dbe88071b0c20c4357883a387a1a0cc8b191a455219fc14122810ae6221937a856f0f540d181df1d8d0ad6152902b0342040c0e58070844f06848f9826b013d02fe2d39152800f041c8838007017d07ce0ef87ea83db0a4c147813481ef03dc07892408187108c01e81a1034e072c010924101c2040c25a8071209a4ae2008d3a1002200cc1ec8289051601440fb80870f5e1e4402187b70f320a1c67184a4802300441138c9f018600cc1ec8289051601440fb80870f5e1e4402187b110821ed43ed87b710221e64143828503e607b421f82b5067e093c5fb42b5850e0a240f68c6d195a152c97b814f253d089e1098050802301440fb8033010e1ec4420834106ae325c6338c93270a4ebc01983d905120a2c3d787910f6e1e6402881f700220ae415b82b5050e1e8c3f887bf044e07b21abc20f00a1) (ReplayFast.packedGroup 6 0x83491593cf0f2e15843e181a302ee4f847898033010e1ebc3dd87b70f321e5c2b280670b423fb48b988051d3e087c745843308f62c6c8fc8f4516ad4f86101922b0066388241cc20d00660fa47869415027220e29e7c203168e07843cb8561282a502a915c20d168e078410187970ac21f0c9158f131c4d48ae1018b47007207843cb85610066021c3db8799041a068c0bb9173042e3614a07941d0c4e515c71951b38276022a823c14b1e1d3fb601994049fa70f1c1404fcd8866450a7d1c28d0522067a789c43b1db93ace32992ae9d1f10ec8d94cd9845e0b6a61bd35318673e349094b47800e00cc1018d2f010e3e043da84b50fda48bc3e792bd1a85209e76a85fd2439201602791188cd704d4059868882f300f48a3801d00b63a3a003c007048600cc10180870f6e1ebc3d98799104205e43358827168e4eb486888051bc9209e01980870f6620843db87990f5e017c8f49053042e4eb42d09173001243441848df68cd7001c0bc80330406021c3d987ab0f6e20443cc8f81096a1e5c2b08243056a19ac4138b471f9a01bca2f81cb27fa0a547318cd11d2a04fca27864b04623f448298e9704fe016c1e08048968f002402184a5042e45ca413c4790066021c3d987ab1f0212d43cb85610f6e1e648f48217279e47a4116822907c600f402f8fb720a622a43df806d00de040c151905b208e2fd40648eb307aa009a335c033010e00f43d787b70f32090c3358e1f100b516c9fe466b87c6017c8f4821722e605dc7d141798066080c0438179061600cc04387af0f763fa4a05430b8f6620849d641798066080c04387b30f561ebc3dd8f81096a1e5c2b080070902090c15a830b104e19ac39a88051fd202d401980870f6e20443cb85630aca05e47c048058066021c3d787bb214e516c6d1466b8066021c41387b30f563e0425a87970ac20ad43db8811048620145a380451e2601bc7318e97052a19aa5a3cd931b66368c09f804b289e0a540374827848600cc6418c7f1b0a515470f430b8066080c04387b30f563e0425a87970ac20ad43d787bb000e1204121830b104e2d1c39a80b50066021c3d787bb0f6e20447c087970ac615947f48179806630cc61b81791b252d1e21782b51fd216cc38c8d930e022a52413c0070406209c40288378aa24c22402c5f30066021c3d987ab1f0212d43cb8561056a1edc44291ad1009209e0038203061600cc04387b30f563e0425a87970ac20ad43d787bb0f6e221432586531fd220166d88d9326e636ca185c033010e1ecc3d58f81096a1e5c2b082b5007a02d43da87ed10421edc40885630aca12041218c8318fe382c6c29417008a02ac7f68139096e1c047f2830a8f5b15845278b470b7a294a335c13f289d05e609f883680e310bc24d4049851a3f4a023c033282a0a9496b856100420fbc920882702061eb488540078cd6356c33582430066389c66e8cd904061e5c04385610f661ed43d587c90fb648ac6d4945f0b423a7c0bc823127c24fcc6f68ef90276041c8688007029e01c40b7804700920b7c40253e1a45636a4a2f8e9f08fe08c401980871f0212d405080ab1d3e337c66d824327fa3f8c9f08e8aa8bf00cc043859b0f5e0c261ec9152856b083415a4179810e1ecc3d587b70f32336466e824303e207bc004817921a23f340368ded03960414a0a88010612399a915ce270066021c3d78f518f763fa2335c66b040600cc7108d2e8cd7080c7a8866b24554f86a2e912c8cd700cc04387b1108245940198087048619ac9f091e91c3d517602f81d90b1a4122915c2030066021c3d8884122ca3dfa8f7c13f0a9640ca7bfd22b1b093d461018033010e1ec442091ef0ac219ac10b8f7f1ea208c48b28e309ea3021c3d987ab0f6e1e641218c33186e36142d081f103de00240bc90d11ea201b46ba81cb020a505440083091b2540de04387b110821ebc3dd8467283240dc0b192709e1b00f4152941525ae00840bf8f0d01c1516e2cd846b27714ff601993fca8b302ac7f15457878e09e2a2ad4171e25514e39b8f38a8a3119c420883f10861ec43dd87ab20aa40dc0ad910aa89f1bec1d483449eff00cc2338f7f1142021aa26c71f202a1d0c3a48aa69ac35134748841f1ac1513620e84231ab1512e66d841d199951263368c54a16f02fc0a490b68cd718ac33543b987020ee2a23c43b228551162c9867f0e5d4dce37d937283e708340f9544383624a2e176928aa883359ca1fc41f1d2d50f6238879e888311bc220543b912a0692a1cc0870f6e221437c8f10a86f083413c54358e322aba2e5c5a10b954536358914ca8671fb4292543180b2105a220c6f90b360f6429f9153088221fc1f5942aa85f1a04389522f8cda3472112c22501093ed660c8c1705b520de25b8701061716847da863f111e1ff4917830b106d50b62d99264a857166c31485c4a017011480554298d821872556c75b1559509e1a88134a84b008400b80e0a8471ea43de9204a843433c6f9541f889a111c24f4f1380663c4aa0ec635281d506e151911aa6e718a49b94f1388da3c4aa0ccfd5204a442aa0bc2251fa95056106939ea1f7158487d54138d7e1b043c654118cda37b2a07c4670cc9503631587dea81719b46ba422588e601143d787b30f761eac0478091044a01b297cc47b0f1e1e2c36a87272236104c97c8414a813)) (q (ReplayFast.packedGroup 6 0x9ec13b864f071e406439882b7228a00e460380f105f6140c0f2904905b60c2c8b88c508617480c2a58aab1546318c3028a5c856f47a40ee81f704f64064029809b04ee0e3c327809f089640dc90891450072301c07882fb03ca412416d8341240e31041c18c9083cb4b8c15b41dda3e24064029809f08be026c81b830b03ca07748f7430b861640dc029809f08be4f4ca08430ba06e014c04f830b04f6389c313845f090e210440f93ac861747a481b8053013e117c8e0821100661e8c185808aa3831eb48e050f38d8643ca7e9c64f1fa5485e6429154a40f31f463d9154a22b33c488a520388be04ec7d691090f62158442090a50c4e122a8f8c1dd03ca014c04f845f013640dc8f7d3e927a6321490b51c1a3de38bc019813b01161ec44208e9d240647028f7cdef27a637028e0d1651d1943ee9b087aea1e719f48aa50e5826e04c41a58353050142a61a68134902b19e440a4f7d9efa399a850d207010d40de20d91428f530a943d44fcd943a283c3a38a228f5300f43d44e0d86ca037a6eac1a1168a509a0ecc1df03b20b6a652c149028238323d4c3ef07da158425a92dc808f011c6ea90370f5219b401980870f6620841f7856127ba37b422d8fcd245e10ec10f93631bed1ea681b90a11baa011c86790a903ee37b46528d1d0f5236fa652d0a91bda07dc6df8141236e44243d785610f763292854d0cf186e36fa81bc047206d42860238dd50ca2191432790a90c4e42849268841219e119c1ec90e51bed42a66ba8da91b620e0c6d950a1a19e37b281bd0cf1ae93fb6735862f1cd93a3e02c843126d5375602387ad219e37d243cc46123e1201637381c305b51f4e2308033108220fc40f887907de0fb49dc81098d3612dc2d140c383fe3752023c0471d1e030c8a88033010e1ebc3dd93dd1c4e087c74f8109100a3a2a084c43308f64d6a061c047006643ec74780c3008e00cc084865108b63f346978141010e1f4c3da85a90fda179c37a8fe09f9b3f543d787bb041e3292038c47500e1329622d8045214244646524109808e00cc04387b1108204248d18d5a821302d402380c31d1e00cc04387af0f7600443d68243008a042488c8e268fa7087c6b24109806640dc08442bb8d421c5a084c033010e1ecc3d587af0f76119c7c9940f07b2506492180511ede0bac15d81090fa622442a4863d0bf21e7a7bec5431cd93a3e0618e8f08b61944023803307b2021c3d787b30f6a20843f683ef0ac236140a08fe1017e1bd48e08db09d7308442f4871121e53a3e6d4804727b933662a18f92928300cc0a4894119531bf47f24c2d8b32179a400cc2b185a1a223d3c2112551039e58d861e8187011c3d68033018600dc07381170f4e3a7421d8e8f00f6010c02c8e9308da38bc04389f714921ebc13787bb14fa058404747a78f5a08948278e92844b00cc04387b110821ebc41487bb19b249c2110c7bb1052336210fc5a71fd9039e3d68dae8187011c3d6803307b2090c6758cef1b5e358ca0c8fd5008a1ebc3d98f810f56208492183ef05d61a6c0bd87912152039c10f8221100101467ea8033206e4982023c1ff03ee00cc06180470f4e3ae4328845b1b2601446a18141221202142b087af214242943dd8e6b26ee10c48b58e6280a332a40fb805108b600cc12181412212158485082251cd53ae63d387ad1cd11ea60a091090ac242949d147a7808e0f640a08f7d096a1f3a023ce0b01861eb402381e1006e07dc6408c851c5e194413d8281077a0f0c834810f05b606fc96b4047808e04e46978fcd1b09011e06182b51b0a116c0fb8033008e072c69792430f521e9c40f87bb07de15848508ca5a14e38c2023c1f7008e34ba15ac7ad1c5d030e06182b5194a3ae461b8e669d73052c01b83d902823df425a8eb8a313206c2f4500b822e323a652c0c31c16052c0f0803703ee0a9496b802117cb045c06c42b5818636146c981e1282a15849d340c38066030c15a8e671a86364c6528ca908ce2f9404287b128450ad606182b5186e356c0a08fcda21244f42b081cb28290ad6061803307b234240a09109010a3df42b087b3096a1eac15a4be588ce00cca28928102d3057c0b4900a8187382c0fb8033054a36147138d2f190631fc23394230f62207c04283ef027215840614b47a49a189c92191891edd1eb65a380a5288e3f345a380a50f5a00cc5f28f9523de495409f808b0f5e4ff47bf8fcd280b19b46f253fd9f9a47bca0552558cda374a8f7cb47014a45460f08e8e9eff1eec4024be59b0a2d1c0528f951c3e11b43d68fcd00660f642d08be50292382a710d25507dd02963d68b4700663f347bf921100a638847338e27027e022c3d987c910420fbc66d8cdf007207848a191452032040c05293ed0866046c2c7904922aa44b48a84e219f9a00cc7108b471efe48443d680331c1650347184f7f9f9a1eb40198f7f23de399c09f808b27d71ed49e7c7ed257947be7bf8fcd0066021c3da87ed23de4f3a9f0c1e1271301649c453cf8066021c3d888410f5a4d4c6c94f7f9c4e3dfc7e6c7ad28593366203852b23012d5e1c88620963708ac66c483985264faa3d6c7ad0b662d1c58d820303c220e48a1843b28211eb62d98b47041a2c6c10181e110723f3490880330f2e310c3d68b571d2948ae21d849e96af189c8cb4b1b84062d1c121803903c2) (q (ReplayFast.packedGroup 6 0x1ed43f687db027602d416582c9051e0a4c0a6821126c604dc223936b04824c8c23393730c4e4bda9b9c211101e0d8c13e536b842219148e786f50a96148a9b1c2c9059a0562991c28f051a30ec2a58465240605cc61e83a124e31c3c1b74c2383fe087a3eac20f04ed1a1e9b1868718aa1f5461192711816463e0a881412645308e3ea927102a243449b58cb11003463c3d747d58faa108c16582c9057e0b3401b8fb48fab308c3ea921307c61ebc4008fb698471204868944a8d0f308c9388c2908461a1a9b1d1a926c62fe461190d1185611848cd88410f624dae980936583ee09da9b1d3530282210441f87b10f7602140009118a5bb0a441468579034d200602192dc8d0f1a1434186770d0e2fe46118037018641dc40052dd8f76446294ec7bb107e4d4a946c3c706dd2d1e01584670f5e1ecc3d887bb0f5621045a3427783c209da624cc491901433601f828d052600ac26580df01c2040c09c90cca43711848ce51c18faa302c2108cb08fab108c3ea4853918e214c26a4c49993631248d188411fb61ec423190192382486c60d9213067e302c91bc4b52169486e3d89211a2f6001490c51c1993631248d4c463233944a61ed917a994708c423f85a90c8a187a624d01905220a4c20d8c492352108421191c1051a0a4c658803f099644a40708cd30272052c82a93eb194547061f1805f004e00fc92d51a9a0324502624d0191892450616582c9057e0b347da4c498282106c2a2846320aa10843d787b510761f6c624814f11523332624c5331db6134c9438c489f1f00c47c7507785220a4c1f19076a1a30f8c1488293006e41da57cc0531fa52ba657c832515d120e601b8117107142de53c8a6b063629fa835c28f051a36e65068a0b0636283a650c0db05ea038244dc1ff216d001e0038ca1108220fc3d8889a99bb053c4544ca18c562fc244dd219000a48da423c4230f59001e0368e8b000e4702417c7af24251f263eb81708f4302ac189906a8613454c3d7400780be11f41f180070be60c2401f842b2715182623e842b00be00fc9c64309828200ac04287af0b360c2473c402d84164dca003c06d203200b4232862b000e18246198d188c131e840164007805a001c02f847d0c56119421593f9082a134c2bf854517e2211c41f888d1076182410b93c91df11e86015854b084b486c960402d9bda470400383e900da337409d8fad0f661f2401687b50fda1ebc2cd915322823f841ef800b07ba12fc37b90d10f4220bc21240079136001c80c8ca11a39001e0038ddb1136328631593e51f59001e44d90190846001a44dce790b36226c6f64bfd853e0f0c182489b87b236e4646406d8f5240640368d2e8fa70444946406d8f522ff43e98ca1235207fc705806d1ef638ba036d1a903ee108431593651136210c09c87ab00d91f4e3d48ca1084238546418c7f014a1f4c8d151a98056108423583db010e19943d7882926fa17d43cf4c438056310a650ce270f531ea45fe90192352328420d91c12252152c6b192c10b364e92650d1a90f522ff480c8ca124223dec6b15211a6ca21043d88203260146a63d490191942030c6a54ca1a3821ea690887a8916f134c65047a98f522ff48d488b6a4e3106c89451a99cf23dee2bc845d214522de74e802b07b6412490c41a989961f3a036c02b054a00f402581a900da072c08188b725ad1ea68d48bfd041a107c02591b71ef60a9401783ef07da1ea42b084b5027201bc81291faa35349c42d3841f08d60f6c8d4919aa4e3169c2358e67029247ec9dc87aea4c30f243c75255a1320fda5fecbfd07fe406492a8c6527e549565fe8ded17fa0f6c92a8e2727ee3eb292acbfd07fe406473c8e9d207a106c9f9422984521eca5fecbfd0186107490bd0cf1b7d2ff62359019242e48446a58bfd245e30cc68e522f8c56358a5fec20f008215e485a903d08ba2d0425a841b028248bc94e924717fa210484d854b1fb617bc921c6f50a4d48be2bc820f00822d0422e86271832467a90bd0191a5e108401592171c5e080c62152179c2a3214640804108ba467c313853911354846210846b2339481e3d891b6a407153c317848ca3e3108473c51ef87b602fa053c0a70f21470680c8d5aa3670f6c9fb5145815641aa8a1c6f92855445617681d0a1e702fc42b8fe0a033450c21c9019228610e48799143013610cc73850f3a28610e41ed90f301363852879d0f32286106c9e29164a1e7450c21c809b00a63c4c73c50d3806246ca824c0bf0f5d40de20d92f490d31ee44345019813648447414fd387c200ec7db4c6388723dda62ec43b21a5314643f85c69883153c2464c33a73a3eb2243c211275101ce03994068707317462d82da8683107474a427780723e8a114c82107e1026ea23914504ee026c1168229206e1eb488a430b8e422aaa13bc09b045a08a48a1921100ce090c13b830b03ee451401c81e11f46140c28390f309fa455466f854b146e2a9c5518a9903621a447a2430b84ee450c81b803307b24844219884d27a6021c3d780bf1d3d09de0f08276856f1e2c280878684ef083c01c8fa3228a026c1168229242d07761088fd28137078404d40c398664e1204dc09b03ba07dc81b87ad242209ec13b90190caa0f1c86780c28137078404d41e5907614ca04dc1dd03ee014c04f844b013647a48a190372422) (ReplayFast.packedGroup 6 0x4efa418c831115908a6019822901150fc6019909707e14fa621a93e8a7d704f489053e98996409a8adc33f0282456c42f800127a71ee48da47a18a2a1e829e4c13b1e6e3eb29dcc4df0a1903060a380c0a7531ec49d453ad8c564b229d4c02b24314326104821921914e8e0078ee6a73b18cc3dd883f25ed4db610d924d83f634041d7901a904f1ef44158841104d42be0098063215e0fe2413c82724993b8e2cd862d1dc54d963dd92d0a6a34bdc42092fb8f62340296ec20926021ed43f69012a58b10bc24f52978c861282856c5570b721b7485652718c661194246455d838215742c952679dea022215ec0e9057a4a5a900c74f2401074e14c91bf03a5488617080bb0539224e35d85551125486e90d9221174a1d1c5eb52218e8a1d745da521b8eb21d5c39f8ba8a42300f415281a681e703c4079809ca3ff1cdc54351c7a89a2aaa2d5c5ab0abd471627d9220a383471c3de517b813e0e6404e4539828214e2892c039224a01fa88bc03903460bcc86b903b22cd4346210921aa19b15349f74f6f88f21282758c04526a128c651c8a33049e28c2680c1fb260132d604a8cb499a747149be4cbb87220e2c3794cb18f62119c9084c87800a45ea63ac05f08fa105262dc57f18e930ae93e8633108219943f48c1b80063b9a603c4671edd026e04d804697f7079c560c291051a00f40d2421f83f6087a531c1fb19352986148829307c64bea52bc4bd014921f680c800c8d0f0b2c15f92dd0d0e083c0f347fd851e0a3410892708d0f0a4414685790349057e16582bf0522057a0b1c4b5014b14f49144095890202941218163012a00343438cbb07c21ff40208fb68ffb058c3438095014a090c240800d19762be460d8c870086017c6698421234a433462d4687814a090c0b18481012a003431c868715f2301c1f18cb10ffa1ec44208c2a8ffb025434380a5180e11441048089027207b2343c0a50412090c0b18481012a003414682930d0e21043d8808920c63f54043813917f6302c01484cb01c11a1e05286390d0e4b123c0c87d0ffd1a1e04a868707c6017c7db804124b51a1e66680a50c7230ac04acc35014a086405281fb014a058c9b280a50486058c16582c9046e290410a8319051a295c52f80950d0e1cd43c08a5d0efa1ddc5308a630d1a0b8c99887fb114a1b2a3c0c54b0ff91a1e04a87fd0fea1ec4052824305960b2411b82bf07a629643c086868ffb1fcc3dd87f50f623ac4612478182d60222343c163014a1e041d78c870d0e30923c0c163014a340461e868788ce45d42464095814a025412e44838ffa231a04ac163014a32046768c350b42119ca0091750006000424681650129058e0b18c8127ca2b020b1c0a50c7633ec052863319ea118c56087b110823204868854b233602942d98687090618ec38787810836189c9ce91170426058a88bc5a90e1e189c1af926705721dbc310478186320a3c1468371144228345058a170d321b7c3c08703143e22ec4539248a1a305046404ac18d0e4e740528243011204e41098ac08907120c37a939d1902152c0a08ef52601120e343939d051e0a3424180890272084c1ba448389061a1c0528217273a0a3c14687b70fee09741d0906b84260dba615c3ff1102491a241d39d1902120c9b68c2a8907029412182cb0d0e0b2411b939d08c2120c66683e300be3edc9c58cb7007a5122615c6871902152c24480a504860b2c1648237273a4c043da87ed11024e2c65b925b21a2323462a488189020b2c16482bf059a512c6668cb708422be47da4687814a090c16482bf0796320416593a3194e0e943438881185608dc88b8a590bb62a0c1268a33031e41dc0f34c2b85920afc1e582cb051e0a3488b8a6714ea31e445485e50646440c091906a9103029464083a5273a04fc04487b1108222049d491c122c9220612182cb059208dc8ff8c2a8d0f02946408ca7074a090c16482bf07960b2c44093a90d0d22061ff80a51902329c1d2824305920afc1e5828f051a445c5338a7523820c8c37a846119023f84440919aa383106c81e91c0a753029464083a511c2301a9d2c04525a14e8e65380a519024e7412182c9057e0f2c1d28a46a73b07ec052538b8082084c96e4051884601429b9c63908ce45d497b53658c7233b2563c3a511c12b0616482bf051e0a341b683750e1e0f4a0b1c1631582291c1278a4e958309241238a8282c7290452c825514bd057e14681e7033d056e0af816302b62bd20afcac702be2b028ffc21914b1445e147828d1893299c53a8325150d1a1e11b8a59043230d2052cc9b1892320434380a5186905a642091ff107d02960b480a5009e119c9b287af0f76445a9b2c08902724daa5a3c41d008d0e0e1e3871a82d302940fb8169040609dc60d416988ce00ac2109451168e12240b49054814b02949b583830f5e1eec7f49140870704e47d6905501122fec60d814b04163022052c0a50f5e4dac09c9365011102963dd911905960b2415f82cd008600040529373028202147e990d10f6a32ec1c193858fda32329b9c00b08ce460a052c0430902334c7e98cb128960292991c0bb14e11a1e64d8c8118921a1c9918fad0f6221043da87ed0276053c05a828f05264dac09b814d04223f8496486f50c4e203a991c68726464dae16482cd051e0a4c9b1c159025d4c8e7d687b11082))))) (q (q (q (ReplayFast.packedGroup 6 0x6c226844708aa1ac42818551014618842f3841322ea22e671d8e671cc6382c73588b91b254a2609c913f071e038c9a59288a57305fc34452899eaa4a228bac147028636dc6b68dc11b7a14f48ba5289a6921c7609c871d291944fe17a83c1079544c61e082f5071a0f2a655c237226208e20e1c38d03860122637c06308f64ae2278c09b1d090f0663783c101c64d2494480c7019e4d2c09a93912946113422884470a26145480c84f10a0644fc9b4828d087a4184358819907fa15e438d8caaa6d3194c250513f851a1efc02f913f08314a260a682f50782047403b9349055a1ac43538c6f01c64da41218265251150c60be81a29ba305246e84c6f8a7204e407182f5051a031ca4b8c6f286144fe89f8f08a51328145098a09143e06bc88a82ed0d224a22a08c4730b365042a18c049269604d4a5294a2a6d34da45a2812e9ba305146e843c187820aac17a80e3286152a60a28ddaa863053408e901903c2501ca51812e87ab50c4209847b07a947c635f86c10f090f061e091f0a94f2c4458a873f163147c607182f5055a3e6c9c8934a87830f0417a82ad26920e84a538117190a1afc16b86c502063ed4284853b20053d0e6328f4323e239c2a53c2f5051a3c241e082ad018e3e6c071813526c6529622687f0a9470e3c9b154a187c2527e2e9857ca93b1b041c88048a6d30bd41568671051a4e44784817d26d1526e1769157039d52661c686c3038a0122a4bc38f26955256067811ca923033c0a6513f838244fa971c51d0a3626928b0c0471b3144fe0e3913c9e8731946a54a99828234a2071c38b05ea524489f8ffb102a038c00f91608e3b147428d8a98824f44543468f4281c7525417a838b1ff620541e59491227e049c33982ad01a64194146867903b21bc433f88c3250a1c7489e81c9292e09cc32492e301c5525e22586210b1d3d0e7a186c8a92b0bd41c58ffb102a19cc156828d079619e40ec86f10cfe206c38e8265038609b4071913d07c21114a49c5ed0af932ae678949319555246a488f9aa927082c3808ade98df05040a48c6ea27f524c1c58f0f089a114489f549385ea0e2c15694918ce63feaa47d48d142e145c509548d94422a6c28c8aa8a91700c43ef54898e02051c25e8b00a90f13c420a84dea6d30bd4156811d0d624cba8b0c38b0e3a056409383cb00ba4064013803d02391c760be871ca27b034c9b441fd8dbe0e148f388c503fa458278ec02f08e244f486780850f661eac3d787bb1e394f4e30b823890bf4f4c42f548589f2285a573c15108ce152c3de884110c6024c57392f6a90716dc7f054818df23f92982c5990bdd44fe223913ea2f311c48bc51779d9a446287bc03321ee44622fac5f5256543e601790f91fa903362d48fd10462328c79180a10c4203342f34eef88f23bba801d1b70282400a8bac46722ea48d2295c15122ed122623f80531fa201ec03e917b01e64c12203c467103a20843dd882910864604203852b0911156e2ad8026a8ff1b3c50f547d8d1e1b2a375c6eb0e5551ee3268070a8f312f491454778a7e48a28e5c643239551d618986f29c4300cc710423f837208fa778c47f1de151ce21a849ea8e30d8c38c546f8aa24ad2a36c43b255d51a64609248a27f3fec0558515227d08863d8822128d151ae8c0884910f151a64208878a8cf11749ac546589a6518e238814122f151869ad945f8f5e46daa2dc1451f1d01ce03992c0a52f116c94b545588e241f2110c2210f5d4fce25e93789693020403e805722a92d0e11a8ec486630cc45a1833d066e2e1a5a1c33116a60cec5a1433186620cd41968b48861b1b7c186870283a306bc12281d0970706e49f943bb851a0bcc16d43b7871e0562158c3bb05620eda194c33906522e0a9fbc47909353db63498f6d24912e1618e833306562e1290dd21b175b2ebc5d693f71761514602c842d0076422c03e84e71d7650c29f7d11910922fc29f3c03b085a016403f4baf8e3e2eba9e6c74327dd1a1e0208686a52f11dc94b503f8c7240fa953c03d2799403e31c900ea05f18e48174c65a7ce3192910c20d254d461e1ed91868b5715c42d551638156458a34fc69f24411ff61e387fca4172be490547a78c9e1e9a99ac2ed266931ee04a8c7a99c30254670486f8aca21ba8cfc45d233d41c60fe9070a89f1bac22b5239a4d24ca405051c98aa248e28bcd17925c21ebc8e4539d896a456a45cc461273a22e2a25c4331eed46ae233804523564a02a24c4710f761e7c0059118a88f0f6c9db5231a5421edc3d884b5110a21049184ecf8002000c76751a7806610748cb5073a7064b0c221907290470fbc41185228b5705fc2c385aaa217122c8d3910aa85b10ac81e51bba0a63f448dd4f9988ee3e62a15cf5f046d509e30d8f5f203d508e2709286a83b10eca0b522d8b3648b2a0cc03b1fbe0fdaa0bc64d0aa2472a9f4c03f27d145de2399176a82b184c77f54118406500aa07c6f90e0239b283dc01520f5489e25e8145244e418a77ac1451dea418aa06ce811c8218dc742529fa53e068aa05c61707361cb2a03c015003601f200bc01d002e01f29fed17b04714fe69fb8bad17674fdc9fc4baf97662eb49fb8bae97671cfc3a3873917654fe63a98be8a7ef1d643a193f6975f1cfc39b8baea7ef1d3c5f353f387322fd29f7c7370e822e9a84bc26905f2) (ReplayFast.packedGroup 6 0xd641a3835d063217040fe8c6b193a04f4407914518890756069863f018e1474403876f01c60efc39a84f907820d641a38319009206ac2c2806703aa17040fe824916562e4499a82ed1e9d0926124868d17960ff48f68bc1101652644628f9d16f1092636f8703061a22ec1c288a717964cd459b41fd84a609245998b3716562c8c346949903fa17ec59841d5963a2d745ad8b4d266a0bb436d868d070a228c45588a51f0a1f8c433872303aa18b4381458581c60bd441843fd870a17ec8f6880d23cd031e07184f900ea0d7406383fd03262cd21fec0e306320d7427c8735018e0d1c5c9876f179a43fc45183c1267a2f22063c8070ede038c39a83c106b20d1c1ae80c7169e2e645cd80d30b0a2cb2069c19300e9031e403876f01c60efc39a83c106ba0ff45f48691018e01243618be1054a0f04071835d17d20d645b2807505ea064c08e8b3900ce094c0d8949a818f0f04071835d17d20d645b2807505ea06ac0638193023a2ce403382531e89031e16b80e306ba27a41ac8b6505ea034c0638a4b17010ff640380e3077e1cd418c83850dc2213445183fd0e46231440591ec87fb0f04071835d0bfe17ec44883fd16fe52645ef489181c60d7417a8ab1051a52647638b28909b202496148078c7e1dbc3c184f90782038c1a3835d0632213440388a31012224428e8be725862e5a448cbc723da2e3a426cbe30a3a2f0a403c0e309f20d743c188070e6a1b22403c6910d1a2f1231fc0e306320d6c39a878306ba0d1c1ac83c109f21dbc566863f161e2c4c58890ff11462b6231fc0e306320d741a3835b06b20f0427c87350f061dbc566863f15ba2b7c570868d0dbe0e1440388a31f0a1c8c7ce85fb15aa526456d48078d922b7231fc63f01c60c641ae834706b60d641e084f90e6a1e0c3b78acd11222c545808b19109a201c37083851f0a07a43918ae50bf6526458648918dbe1704381884d0d1a2bfa31fc0e306320d741a3835b06b20f0427c87350f061dbc56688bb117a229c448863f116a2b3c99a81e915c652645654acf81c61cd427c83c106b60d7458a83fd16012b2e12993350b822c2c58b85fb0c7922d656e933515bd18fe45a8f85051a0bd4071831906ba0d1c1ad8359078213e439a83bf0f061dbc5668acf0c7e2b84565838523ce3b1c2fd8ada959f2b4458c8ec7070a1b8439185fb161918fe45a8f8501c60c641ae834706b60d641e084f90e6a1e0c3b78acd15d62b4c31f838523ce52642fd8ace95d722d47c2828d05ea038c18c835d068e0d6c1ac83c109f21cd41df87830ede2b347638aeb16162c5c1c285fb23cd2bae45d88a715b31a343644acd95b22bb45788af315d62bbc2e086db109a40a4381463f83d22b322c2c25305da0ff445188ab10ee1f8c448932f16e652645ca81b10bf616140ea863f0842140c5c6532f84a606bc88a4b8183d22e02961c0e3063247b287fc80923d940c61c8872e94970e340e186e687830a34071834706b60f0406380d305ea1afc52543c180ea141c07182f507820472257c3910ed20f4a1e0c19d03261afc1468b49077e225203ac3c109fe0f0406a80e306b20d6c1a382f500ea0ef408e901903c22d149b140758782035417a811d01c60d6c1ac83c101aa1acc1a3835d06320bd4937949d09f213f49b48075095e1344818844702660e3c1e987350a7228645038a21143e1a3c2e1934880eb01d40c1803921fe4c2c467851b11f149be01c932ea44b1be42a68b6094974d2c8a294a3225a113422892248783038c17a83c110630a9408e43c181c60d741ad8359149652241e092c3291a045ca488a21143249bc4185491828205146db82091b81292e5298a070a3a292aa46c0e306b25232a47c41f0f5952360f09368a913038c1ad835d0a061c72885c46722154ed61ae871c876f0e3c1db901907a54cbe0ed9430a1ff00e403a90fe87830bd4071835d068e0d6c1ac83c1265e317c1a185e9026a04cc00d838f02b240641e9809f0c8208e29c8c38f02654da601c87c300f94cbe07182f5023a0d741ac834718be45121e0c0e306b20bd41e082a502fa4cbc08e47f185ae1fc289fc1411b790f06071835d06b20d6c17a83c1227d489602e9224a27f17a4167913f0e3b1c74a4743c187820bd406a811c8783038c1ac83c1007250c29a4ca21141a288c1c2830ca44b0b3c16b9224a513111422985eea44b1b9c04f43c185ea0f0406a81db023945d60198261a57e07ec13043c181c60d641ad82f506ba17a41678275227e0f04a47513f8f060f4a1e0c0e306ba0d642f48275059e0bd41e987830e39038e17a83c101c60b3c1e5513191e6236c12688d29e67284c3488a1e940728845118737143d22e61228a04909b1a4434b8b149063170c74043fd85da49b2071d13f071e038c1fe845510610ff689f838f01c60ff42238831a92204ca358c5410a7a37fa1fed49107820ff49da913f071e45d4a4e86b0884f20c421346b1942e280c2968a2287fb44c4071913f071e04cc226812f0036028c17a934b055a1ac4353934901661454169828d07fa3d548ba949d078218842f383a102060f443c2850309da15442098f33117221349448df51c5e3a7494a9224a5130f64a448ded269a37da799ce5d1c2a3ccc7405175a27e0e3c898949d0782038c17a813925120f443c1877b269604bc09982ad09da)) (q (ReplayFast.packedGroup 6 0x19564058293051e1f9c22682cd059219523f3c7e70fe6326c34282cb1122106c217859319da32040238ca319ea22869cd945e9123326c3f9937719d922069ad87ae909b11d4962483181a204723f9c7f30522326c147828d182e32040a091b70f6a1fb47f092bd29021bd4653928d19f51fce0fb880b19361f9c017802d0f5a106c64080870f6a05043f69481255e33ea3f3d1410523019464d87d503c200e488340659936019414893e904ef02543ea827703c2224467081f7041a158473385a102921c047de4291a0320a4404a8c7b1862313401891b50f5e1eec88c80431fa50a4680c802d086e0a42032c80b008219f41f0802d05960b349b380648cfb1164016867c8fbb14f484a46fb89f613d43c7467d886a3ba2148d41f05920b3414782930521195623c829182b204da113c0450fb9074e5d793f9176d00b60e98a630059074e40586770ca61a0c328802d03ee0a3c1468227052209d40ff81d31cd10a46342867705220a340cf81a1008215f2113c203005b1f9c0168ab11015074e389836e805b074c45d87e7044e099c8f486550ca633ec66683db041a329c01693b710fd195666d81d30fce089c13391e9203222ec16582c9057e0b3441842278b661f9c0e9901911761fcc11386550cfa28fc92d87ad1886302a33ec7e703a6406445d87f305960b2415f82cd0df619f4418c88118863ed233ec67d04811bee1138cda848310ac63a422783a61fcc33e88bb0b3616cc31386850cee089c2b0857d118a33341ed93b718a1089e3f381d308f20a3411341d38fce090413b81d31176088c61a41d38fce09c41398267101609043f9867d0ca61944033820d0cee1a0c38a82bf1ea6329c0e9884c84d722847ea42418fce22ec04a826b1862304c01586fb0fe60b2c16482410446290237dc473041e33842cd940284d722ec3f387f30d0619dc16482bf051e0a3432886530e5a3d4c5258041159620c45fc8c2104d6099c139820d18121c5437d822316ea2db418d8b7284d722ec3f38fa304d609d41118b3b167e1d0c59e48318fce292c418856111762b2c2cd862723312b2e3f38ab18ca233b2525c2cb05920afc1668cb7186a3ed402290f7190128fe3f3865319b520c6020883104e22d0245dc7f319e91f9e164880b0fe61f9c23c82cb15620b2440587f30fce0b2c51f8a4b057e0b2c0f388ba9563004c11c809e917722ec8a34a4b949633b253dc5410a65292e3f987e71936202c16482cb04724b6c25280130c4e0b2c63c85a11496307c5ff8c0d1a020f6c1844a4b859631e42d090170f6e1ebc44287f71db21584525821b26c23352525c291051a4e6412d4a3f84724b6a504c42f18e923162148c74916b00ac45a80868fcf1f9c64d48bb8bae3e8a3f3c7f305960b2415f82cd0fce33d461a8fb520ce1ef43d88fd4909b1a0c33b828f051a2da45b783250e362dd20e9c28f051a22ec17281d316da2dcc5bf8b7d06361a4c42641d385ca0a3c14688c516f62dc45b581b1063e1a640e948c5851e0a343a792011cda0c7c5b348bb96422c9c9008b28909b06c40e947e7909a224401c8fa30bae15843138c350fce33b2426c80b0fe6189c16582bf039619f40f392e7193633d461a884d199922e610e8473232522d681293f4912300e48a3484d809e11b410e9192901b23ec403c74311ed1fd6765925c8fe7202c3258c9b0c8e190c403862719da20340e5884d0432096c3fa87f30f621fa43dd8890901b189c40386430c8e20346768291051a00e40d285610fce213661e92dd184920363238643101a213467647e79db221fc44387bb0fce1ee4448cecf256121368a090170f6e22142d0907519f520c60209146900f201c405880d8c96326a403c8070c86202e04a8cda900f090c6768807001a202c57c8cb49017090c0068c1719b632dc7ea87b11082474c666804114c1201e12182cb057e201c405880d03ce441a406c80b100e19dc15f86471ea6189c02992db1f6e185c47d88f7220e33ec65b81cb0e8645d2405cced0052191c313943919f5201e0208af919da202c2d0880690170afc165824303ce451a403caf90c4e15848cc8c168fbb1eec92e463f80561992245ca71063629ea1c3c39d01fa1cbc34084de81c7108c017804508ce16fc24591d122164b7c41f81af05d61eec0e8808f0fba0e1c074880281ab15242a68e12818f2a9c5548737155501d6071835b00ea0bd408e80d5018e4ed21e0c68d251507f63a686ce80eb038c1ad835d018e07f403a83c1033a064c03e43c181c6034c1df835b068e006c029936283fb13f438e40d381c6034c152853881a70bd407180d306b60d1c1e084fd03f917fe50488b9140d13c61f283e109a10f0617a80e300ea067406980c707820d6c14685ff071a07541e9863f083610e42788a1f142e1d5c50e463f8a121b145a445ff81c6034c03380c707820d641ad835d141228145108f33143e285c5038245035e1d34a4d458583aa3e1c32b865d08ee1892124c6f31f5d031e06980c701c60d6c1a382f50492047428181fc87fb05040a28f2c876f3d0c51a43858e6e28fa124c2a501c507f61db9407025d04f6451813c83ab0e3413683d2827b0bb436640c789f20f040718359068e1cd41e387830ede18fc40380c70a3a034c0ea86c3027a2c745ae8b5b169a2d6499a83850bf64cb4451413d8a3a) (q (ReplayFast.packedGroup 6 0x239c03e88e308023dc44774d239c660504467434f844a3a2425a834f1d363bb4691841d097a37ca691ceed166a383443e82251d1212d41a78e9b03ee497c3d988210066114c22283ef0ac2179c31391a728410d3e2288019004645140a5834f01c12cd671981f71dda497c3da87ed067e089459a8d0f029e38cc0fb8eed24be1ed43ed8019004612d40a084bd0a82348c7b68170966b089474d8e3303ee3bb492f87b30f5600cc00c8023083e00d49488f81020612d459a8df89edb040c59a4e9b9dda08941f18e89096a12f43e78dea9d1338cc77681f724be1ed43f6833e9c1b3cb46d981f71dda497c3d787bb044a46040a78d0f88a23832332c3e10282386a138d0bf1b3d098e3198664844b0f8474282250896111413886271d36343c24f841b07ce098c1f18ebd003e011c04e92691aa31ea47554d0f84e2189c1128445089648ac00f82251d3612947968e6d03ee354468780469aa30f846a842639d3609c4313822507c23a14744823104c63db2744c3e11d0a114c1f3801f08960f8c252861f008e3dc47444d0f883e34d46878d61809e43da6a8ce1b1aa2367c6b0804b22ed3e361e782c30b253a6e1e88e571cda2b1c7194d61a576497c6a842719d36395c6b088f307c209c47428f6d808e3a2600c801f07c6106c7444e9b9f0638ca744c07d2881358658a88f28b2f06f42cb47a991de17ec47d422587c63a5c75087a903ee08947c18e5707c22d1c742422587c20f8c7128e1b1e9e08946c247a99c663a84736813f0f523db472b47a983ee02243d7882908a60f8422583e320322c546b08e771aa21ea49be8e890afe41026b0c0890f6620841f180331ac20fbc3d68e9a962b007c2258b149d37158404487b50fda114c22283e30a96030c29190bb1d353e0e73682431edb0f445634f578d860b4c16b86c11f893d3e1f083e31c4a107470d4f4b91c223e419788dc8443107411091fa9e5b0f8c74b4f2788a611141088b3283af0bb40eb483387c20f8c7a188329e4b14a44734eed87c23a12767cef30a49065e0c38197004d3b2e07582ef1eae1b2a578c2c51f052ba6574831b065e2bc2706c02302620d4c09b4cd58e4a1bca65acc212225329e011910e993b02ac8324c51a71e17c2606c02f181931360558ab098870164219911e98631ca48c54c21852602cc9664c1b96ea3c8c30d4c139bda417473c4c0d88464e5a605cd4b20ba3472604ce4504323672284c6bf0a11300e73682051cad2fe68b08d8c97d313bc2594be7859e164c7af4be383f643e22adc3e70ab52f86107857c97bf0b3c393859097b301640e3859297af11c48384bcfa2ee3eb2567c2ff159d2f3605d8b7c97970be413a8f86972f0ba4a3e8f4b172d2f261d0862704ae28c25e3c2031bdd2f161018e28802f078c01c8081002e0bd40cf47a382821e8a0ebd15703ad2f0e02a91668fa30e3c1c680a086ff03a41bf88028217129c08587d109810a661c6826907a5074634c8299237e07425e0c77515a92ede07591d897531ddc7a64b9b85f209bc1e64b9985f209bc1e54b9786fa0eca5cac2f106b20f2a5c9d38f0bd12e4621c8fc8971f49640444b8da23610625c0c6a515a92dfe89780a296fb0b849994b7b817a02e44814b798d86071416d4b758c3607143104ae788ba15e42f545f98aba164c1f380268bef119c2a58ae7244617e42fb8b7381264c1c29b466186fa06bc17291228adb10d422c920e83df082410c90c90b42000c00081ef1d964b422b4c5690cc215b25b8c2191c812dbe01d902696db1134223849c959f06e45674b6b80664ac25b4c17727312d9e3848711216a15e426392b916592d7623390a096b72f3c5e8874f17452d66219858725c92d3e5548aa70e9e29fa5a6c6110f112cfe9588f8d246916562ca8f1b038e129259ec6c50d86104259dcbd717b21d3c5d44b39858a0b040ac4b3785ea52522e8c5d10bbe115a59ace0d01b52cce59385ec96632c9c1099288965b084c9084b2b85c63db2594c7050e163eba593c7090e223eba591c6f922092c262118b09213a4b7a438c6ad0559208e2f685eb0dea15844114853836a1814438466381ea521a32fc66911461b2c32f866310a61c8a334cf85109e1c8c33484d496430df48ea4b1d88b20fd258cc5ab21ba1a2258bc467253a023a58ac267013d2c4e37c93cb2901211629e88448feb166c23382030446500400180010fea45ca588c203244909fe0ec827e961f12d49ae4b0d8f623ea2585c537042e1c7c3104b09808a119c017842326ad2bee1af83ce95ef10d481e4af596122bdc57d874115e92c265848b170e922c1a584c7430eb62c22580ca1d04aa283a57fd21502b12bce34a90ac95cb00cc5724aef88b63bb2576c0630b1a1052575d3f1257d2b96876923c910741fc37c853f2362220a066c4770ca2116c777823123d20332571c1fb18364afa570c70121292b7e04f805b04f6300c0ec4add940a287412b8a0e95b70a141bf8ee115992b660b391d495ab0bf47a94ad38722407a568c39921112b3e1cc904c959b1a6419782988d3f1a7c79291d895970da47974ab1807a037a531c6a7263903fe07f9250949703bc03a4a418d361a7c2b588730ffd042e075810a947f03ac25380bb09aa3c9c08541bb83763ab245dc0651123195465b47f3883e011a3f3c41f256511ae2d3846b1079) (ReplayFast.packedGroup 6 0x804076822507c2009400c810d11f21c641b4836b034e1aa479889490e25043674d80ed07ce0f840868a418d4615f2086c025003222540d283e707c20f8c36b8f710d4a276c520850709e604344cf4a4193a615544d7896f1482244274dc8cf01da009400c87190d420da41b581a707ce0f842be4e5f8d421b8c3894e39840607ec7214cbf86ba3bda5f3c45308962d5e1c68b56964f09cc1e8495d871a08da34fc0e90d3d080607683e11d0208044ae835f164d257607683e11d0208044ae8b278406235a58ac0190046036427c80e092bb11440118349026909be222844b27f6140424f420187c20804137827301da2b3446b493f87ce0f8c4ae426f81da0f847408e5d1c82081c10a88d6840303b422983e707c2007c22583e3164e08047b8909704de027c30f8acd125e24fa100c22501da0f844798b270032007c1f18e811ce239743148e831272414c6cc8b15250a11b410b80791a961684100802b28012c9e07683e1281a23ca58ac45307ce112c1f189391f1a187a566c2031cbd26e61f383e1004a00642be82a7033d03b658a83e1196e32e456680ed1372190c1e88b2717cd26e656680ed07a232fc11283e11cf218ec56689b9071a2c5465b8cb901da2c9c47c88f30c2e23ec39b88f705fa0f4a4dcc0ed07c2007c225809f1372236a58ace39197e0f847418b151b32087446d4b15803e2c5471ccacd197e03b41c6823912b607ec10988d69c1b1aac2684d51935a26ac39f89b09a470f9c1f186131d7932fe07683e11c8131460d88f44981330244f48749138d30263aa873d13952fb61cd86170e612f9e2298445042617b25f0c2ef272927964f3873d13c90aee37482ba96e33024111821b1b150e9e1d38e39075e381a1d3c3a7075237ea599c74f11ed2c56225809e959b0f840768e41044a38541d788e093b351d496649b996e236624aec6110b1d256e1618f04928f0f9c1f189cd1ee224d249cc45307ce112c1f18be692571b043718fae92430b74566491d88a6112c3f2cbcb05f20754312460b83f638f20e7c43d0a0601e2076c1cf0c1603b41f08e5d0ca20f841f181ff0fca406458a843d1e86250a3f2c3e1125e235c13388da847b141c03c41cf88a6111411e81cf041e17aa11ec3e1196d073e2298445044a182c3f285ed123a03b41f292cd039e08f248ec3e1197108f6112860b0fca08f42fdc02500323142193d38f033d08f62298445044a182c3f285ed0dd20f8c1f3858f01da11441f08023128e08f459a891d0bf625ec72e8e83064e0c842fe892112e204dc4af839923d524764ec873f13b917ee1f085fb1d0508f6112860b0fca251c22984450bda1ba407689df13c625e43a1898903d225641c6826917da47ac11e891c8fcb0f9c1f08be10bc21a8c599892b197e1f94497ce83044636623f2c95912b61d2c4ae460b81da089422983e108960f8c32292450c1632dc4978c1b039e1f945998673206124be222909e9257114c22285ed04ca2cca3f2c453088a3ebc371820f0bd9182e32288950c160c041078bec8c17114c2228f191ea61a8c2f343bd857e19dc7a941cf8dc63d22076c3e11972084422984451a4600b459385ef0c8a194401280191aa217c40cf829f07c60f9c2c78243003e3834076841b1db904364dd84011ce103b680c83e307ce163c313822507c203b44f283bd1d0639c46cc898d0b4e013c11187430c1503b603383e307ce163c1218225125e26744ec893903620ef44c5875505ca1cf44e281cf13ce49a427485030fca24ac4dc890f0f3603b40b0810c925f090c112868d0e9e0ef44c39443125d0ef60168025003e07541de81c91d13455482b4e0d87c20f8c21e8f43126226744cc899f03620f026a8c22507c20f8c0f0938f04ea10f47a1897d133a1d3c4cf4d2387c232dc7934cc18dc62cd265dc45308a20bf465d83ce96672ccc4f089df0e9e262265fc01f0896099404f427184e223ca4a4c6e3166a278c3a189de928f252c4a3873f12912cd659a87470eb2279a5f1cbe30e8e1d4c4f44be393c61cf44f04b35931e1cfc4c54b33966626343a5898a96671d643a989e484e323dc3a588f8847b11440118139221d08961f08e85166600b4138823d1cae0f8ca208b35044a114c2228e331ace33fc7548d23164e17bc2b08be2966708f459a822508a611147198cfb19fe3aa45998d22847b08f479682711d4238cc8688d66847b2cd411e86511d5108f611e83e304e251042228ee9008d08f61f1827128822cd41128453088a0f9c1f0801f089610f475480470ca217b4252917b019a23cc11e8ebd1aa12cd613883e3166a3bb4a2087ac98bb05448884b359cae082411288d684e33cb459a8271003e3c4a138cb350876395c1388e57166a006400f86651b664b6c7eb807b00fa33fc67d8ace8ccb07ec0198e0c84e32cd41f08019197e33043328c5d04e1383610c91009a1f11b40f74b359dda343c59a8e6d027e3a84230822508a6111420e90392212189c2b085eb10fa011c691cf831cad343e59a8e6d02923a847a783e11c3611841128453088a088481c91091b12189c2b085eb10f92cd67508d0f1e9e0f8470d8c91012a433c59a8dc49a1f0f8474280c31d412cd600c8023022e052c3d090fd1f5d0d3e17c8298844b089459a83e51c1a0f8c687815509be3a6c1f38019003e348c1b5834f0876)))) (q (q (ReplayFast.packedGroup 6 0xe1c4b886a5050a092234fc1d1004a00647c38273034519be0e8810d0cde0a5420d85fb01da009400c86a5070e2f2c0d2466f95aa0742330c1af0362255a2b5c10d11f5158e4f18751139507460e888e085cb06d446d42e187160bc41a383cc821b043447c82250e6e23da142c2f107160d1c1e7420188a61144169838b0491043638f822505ca043410084f7050a0dfc2b1896f01da0f8c27585010a0a26ec4cf891107d60b844e9938f1e5224ec1d889da86ff13dc146837e8ac7089439c810d040213dc14280ed07c625ac27585010a0a26dc4cd890d0ad60b849c78f29126e275c1d8c069080228fa142c9af0e7226aa100c2010e721cec4e1420193c21d144e3410d821a080428084ef138e14a44dd42018bf60434100899e821b17ec01682e50e3e089439d810d137e13dc1bf85050bf625a428084f70032008c06f84f7134e242c05d899707c613ac4da8285128e10046f242858032007c0e5807f1e3d0436112873b0bf60b9417e8453088a0f8400c8023021a141c28084fb121213bc44a89a51366259c06f80bb0e4214bc97186f9203a37dc492891b0bde1914929410d844a1cec1728285076204345c089a4821b00b4172871f09ee0dfc28284f709d6268c00c802301be17ec1f3802507c6158c49982751ee226a42008de5034e043498189168ac7009400c93988763265427b8990850b1b6c112873b05ca1ae407683eb050a26521bfc6bf08a6114400c80230a0a1a9c7d786f307160d1c8f580db14c50a1607683eb096a1a542fd802d0d7e08941f080190046141444a84eb120a258c06f8993050a02ec253837f0cde158c37e901d1662374a1bfc2e101da0fac3ce9341179a250c18c8b2685cb1c7c0e880ed044a26344c5873909ee26244bf85fb0a0226141f5897c83a303b411283a103a21c7c39e898b13ca2f8c28084f70bf6267c4d783eb13a507460e888f8840322544e980ed004a00641f589af0d4a1b5c0d241d1844a1d5410081d105ca302438a940b0ce61b5c1d842e583a2080407684f705ca0dfc2808bed070d0dfe17282250ea603b42b5898685cb08943a983e707ca0f8c9c786a31e5214142fd8be3135624dc48689d709d63c5c34b82e50d7606c44db897901d60a1c1bd831f10061fe47ba889512d50746100822501da07441bf84f70d3e19845f185010bf60e1a330c2250ea603b4229844b07c613ac790926912921b6428285010cc23ca42fd861e8cc317cc330899b126226444cb899312e6184434b84a7050e224c4cc46618ad6184448383eb12aa24d44e6890b136a19844bb490792a224cc4d48907134625d4330c24b0d7601a407586608d3f03b49c78501070e252433986d6870f26844ea83eb13610dfe112875501da0f9c1f18c0912a60e1c1be89b30d7a0dfc9c788950dae3dc44df89670d4a270414282dd134a06d41f589950a0e242407592ac86ff08941d8871483a30804112875503a21c544a9892506fe0ec61d889bf0bf725842fd4661850e19821d8c561004a0064a1d437f86fa08943aa80ed07ce0f8c9c788950dae3dc44df89670d4a270414282dd134a1aec0da83eb132a141c1d8890883a308041d080ed07ce0f8c1bf850112ca07dc19985fb251213dc0e888951ee2141449385c31cd20dbc34f894f124626644b189050d7606d416e80e915b5249e4d38955124e27344b4890b06fa1aec0da828505ba0ec68f280e91dc107461bf896503ee08042fd9289066614041d080ed0a0a225427b83b10b8639a41b781d10d3f0fac79089b083a30ccc498894f12c60b940e843b1934e249c485896902c21a7a1bfc201044a1d4c1f383e517c6256449484f709d60df44d589b70d7a263c4e7938f0d4624dc2828f1705ca06bc125890d12f20584143831f06fe0ec24c7c2250ea603b41f589878a02266a4b2c2010a02238c27b80ed11ae23941f588ed12c3175c520494b86a6230a4a4c39d0e5d15ae4e783eb135508065998224821b2dec4b280b7120d03b611283e101da3b744c38e81021a1be44f4410d844a261c4a483e1021a25844a5873d12de08044888167016e36ea100c56b044a3b744c382010a0a262e604898f131a1cec4c149878ad61a84086813901da114c222844b0e323fbc3894961929615ac08681390032008c99d80e0877b1a841de892a929722542b547158e2a27843ae89c68e2b1d4c3aa89c28d271ab4495456b8046043409c8451026a043409c820101da089400c80231e422cd42b589e50dd21c5493580e1129633044ef456b844a08047908b3501da262c4c4898f0e6e2634374871512c21a4c38c8f65063215aa42dc98710b527964f2874f0e8627a274dc6c10dc600b47d7494b844a0f841f287431c1a04344a58e9b1dbb043409c8ebd88a2008c7908134929703b41f08ddd0e32043409c8451004604d41878355040647344a54e9b936202f44b847158d5a1ba41a88714998303b438c810d004a00643898f650d5a33041aa81a6998304e42288023026929061f383e114810c9e0128019064e069a4c3c98713961d0c4e249878eb61d244f34949840223822b5c98507ce009400c83e312c206949988f710ffe261c43985550ad50436467820101da08941f08025003204344a4898d0e320da41b5819f034e1aa4798938f0e2633044c4410d821a2526076822507c21be4740410d919e) (q (ReplayFast.packedGroup 6 0x54e0e488f9016e054c3b488db11e623dc1be845307ce112c1f1840686fb1a3405b87352162237c17788ef0d92228c43b934711da07a40c888d685df0f9c1f1859682a723e405b81c904de114c0128019003e112c01188e111b623cc127815305de04f43b3861f11de4fec98585fd0a8a3942177c8db11e6093c1be845307ce112c1f188f705de101e7b8861e85df0ba434680b70e6a42c445588de82a723e446d88e1039223cc12780b70896007c04f81c91b0a17ec13780250032007c0118dff02a61ac4985415387c637f41f08dfb083a238c20387350a761d9c27a850328d623dc47288cb02a643047a341c991f202dc0e4855105dd0e26162929a85df11140e4844b093a10ec29787d5039202dc326826f016e1cd41f383e31ee223bc47088cb05f21dfc3b681e70e2a23dc47d81b905de1b2c36d838911b514be22281c9089612740128019003e008c30280b707420724326871507ce0f8c7b8852f11ba064c0c685668a5f02dc39a82dd12421fec452852e8fab11140e4844b093a009400c801f00461f8498542e385c649ec924438991820e2238ac3e707c21a2c34686950afa2742331c2ef0d9514be36588f68393072448387150e3e02dc0128019003e008c29787890c0b4c2c27d87d48a5f1c5448388e10702072448688cb07c20f8c21e8067016e1cd41378453088a1df427484f511ee239c472868d267e3b2c45180bb1f0a23748f3818d032617cc2f7865883931c541f383e31ee200b438f845307c2006400f844b07c623bc471883300f6242c2978acf0c4a236c30281c91d0514be1f2801f08962344331852f11cd242e1f186c511ce100466849078e2a1b6c05b873507ce0f8c7b8802d004a006400f802305f21dfc3c188ef11ee4c2c34686c911463e14296838911a2236c5c18f24871318141c44715816e241c38a80b704de242c47d87650ed63d8c484890d11c202dc39a83e1004a006400f802307c6238c47b930b11b60ba4346816502d60df47b986cb11a2233c1d288a31012048499588de921b0f841f1890c9213009400c801f00462422486c0770879242e38a88fb016e1d947b188f711c2236c5908333065e235c0c688dc8e2b09bc225801f013e06e438a88fa92132384985816d1195241e3b688fa920b4ff411d45c387ca0f8c07e84de8acf074439a88f911de23dc47688e111ae1a3417485c30aaa1b2c94185669203111422583e30836127c63246a388a611141f383e10d460644a49472d87c20f8c39648ab863e46e23fcc3391e7109be13788f9016e1f8c3fc88978bf620ca3fcc1e104dd1f8e32981e1106509be47c80b70fc623dc11e88330ca609ba11ec019003e08f23f1c8f90fc602dc46982430d8e1a34437878f0f0e15443fc883300ce3d12437c8d304860f9c1f186490ca6163c41988ef00ce31423f1c0b710de1f8c47b486f8032007c3bf826f106608f611e807c8fc702dc39a88d304861a349a188a311563e143f1886f04e6099447988db035e3e747a288fb00ce1dbc9fd883290df234c012801907c644540d181ab03623c8c47747f987ce0f8c0d781b111b63afc47747e189fa1f5628b88e48e9b230c3c3472d887a17ee2a893fa849317ec124471587364f4a35cc02f25211ade108931688d70f6c23543d580b20f52357c45b28f50ca6199832884031d1c10046a580660fba34fc47b16b11a1e1b58ba8895f0bf4257466f88ee472a330c77b28e117ee3ea86868b0b1a845e04563886e2dba1f9c47b15d90ec61c893c086ff195464a40b78dea02da1a0c28d222d0b7ea0992f8857b166c43742998c624db20bcc05d02f109c61ec91ae849301048cf424588c240e2100c62717650756232920283930d0474f41b58d5e0fca09ec3e707c63dc2086c8f9016f089412480b7004a006400f802311ee1d3498540b7816e140c08688fb03a204f405b8bcb09320f8400c801f07c63caa05bc0b7027b08941248270816f09240e8810d01da114c1f383e3005a02dc17c827517963dc414c83d313ce27744af838f0716080435b868d036a24b44bd813d070e1acc4b882e3057a0b7a09ec27505f215dc2c240b7849207442b588d311c624fc1c886c1005a03b4012801f016e0bec27681d51f0e072412182db01e223dc34684f90cc20914427813c848b3d1420f88e711a2225c47240b7927e23dc34682ed06fe06bc1d88f8707a20bc446587e10d9a091445287fb0632237446b8b7d06be02dc46743b184861f84465437f8d1a0dfc121826d1202255c0d887e086ff3e1c1e882f106320dfc79e894c86ff3e1c161839127a50b7e27c8912849303b412484f705be0c9e2fd850105090b7e12484f703a20bf435f810d01da0b7c65d83cf05920e447d786a30a020e1a16fc2490a02092427b81d1021a03b41f1832706fe2a5c1c389b112e24e3c79484eb0a0a24f44ee89bd12260b7c1d8432783a2092417e84af0d7e03b412186551e4e13dc520828591da238c1f588e4849307445c0822504920a1444a89670ea225aa142c29503a20bf4112810d0492158c1c8828525c6246c57d8326850b1d4428b89aa849307440868249050a272c54b84fb0a2e26c2142c2fd1f0e2f2c471839107c2006400f83e30a0e01e456a843d0ce6192c396424983a20bf42fd841b0cde09245e5869e849317ec01686bf03a20434076845308a2) (ReplayFast.packedGroup 6 0x1d743a488f303d73a6c47d41cf821a238405b870d0d4208943ad88f6836302dc2288ca6821b02dc0e788e50d5607ac0d8810d03d6008c22890a9016d04361f383e5047e08f434482bf021908f616382d3079506c600c80b7004a007c011823d036108fe2288023200d06c612180b701da195416886ab125623ec0d888eb039e239415d823f048603b432a80b707c20f9400f86ab09a224ac27a8f771202268215dc1eb016e0f84012801907ca09cc13a82d10d56134458a835d1dbd08fe38f822503d602dc2288023047e1cfc85482ba85db1afc47b42bb844a073c05b83e107ca007c15d82ed1aa21aac26884f51eed0bb62c280b6857707ac0e780b708a2008c17689ad057604d2176c0ed09ee13d4480899c847f03b40e780b707c20f9400f89ab0d56134427a8f771202266a0f5c0b70032007c225802306c60c9c18682ed0cc207ac11f91eb250a0f3c06f82f900f213d49bb883285db0bb4475430d85da0c3405b432785da02dc1b183d1061b1dec475423f86c611441c5838f26a90346068823e85db06c405b8363039e23ec3b186e3211a2392168c1cf11c908fe35584f083d702dc1b1814c83a30f9c1f181eb0b1d073e05b81cf072208fc8e641cf847e089405b88fb039e23cc39f82d0839f02dc1f383e1039e1aa4a4f41cf896a08fc17688eb01da07440e583e10032007c1f182850932073a177c32701d90bb611280b70e820b462c288f6847f02dc0128019003e008c11ec7630ef60b420e8c4b5016e0f9c1f080250032007c01188d305da0ec417788fb03a223cc3d4830d0e6a1dec3ba930b11ee1a4436488a310ee08f447686a919ea33dc594857c847b0bbc47780b7076223ec00f844b10a6236c134838d047e08f404e430d816e089439f8f6111ed074605b83b111f609d43bc888b03a2089407688f7050a1d0447584990cb50bb646980b707ce0f8c1768f710ef22472176c1eb17ce02dc3b191cc856707fc71d41d18ba6195a09ed02f1ca5043616483ca816f04f400c801f016e01e403e84fd11ca23e428b813d016e006400f807900fa140c47540b7821a07440128019003e008c05b877d0eca0b42137c1b111f502de0e888f9004a006400f802311ee0c3447080b7119e09bc28d930a84df0cd43b588fb0702147456c88e509f2232a05bc13d11a602dc0e888f90772236c18688e10e6a23dc34682ed0d96228c7c2826f003e112c15988eb0ed623ec36d83810e4617cc1bd831f11be048404e823a86f723ac3b588fb0772236c69188ef0e6a1a3417686cb11463e1436d83810e46180409c825111ae22bc40c88a510ce189c1f083d7076a1c0c8a9887f107e215c7728bf10a42158490084b511ba0d947338499050a3972159c13d11a602dc0e888f90772236c18688e104a2235c137853b1f621e24203894b0a76238447b88df06f6145c8ea82b322d2239448482c31061101e18c831f1186237a186c1d1004a006400f802306190ee60128019003e008c12588e1061b1db43c182d191f64c2c0d8c52d047a2342093d31b1ac502de0e8813d04de0f9c1f083e311a623e405b88330c8e163c47781b105a239247208d3b083e238c24c88e1016e1cd409388f70eca141c47d890907710b4609e88d311de06c447c80b70e6a07443bf812711ed08f629485c311cd0746186883305a2074409e8019003e01f403c823d0acd0c3616885fb03a10b4618682d1068e008c228835b02690b4618682f104de0f441e582d100ea101a222c03322950c3609e830d004a00640d2430d91f202dc186852f027a072400c801f112e01e417d826f088a0f2c1c69130888b0d7c222452f827a006400f889700f2045c29c88ce861b158409e826f07c20f8c186844503ee15ac720852f0bf63dcc3cb456b861a04f4222813903ee158413783e11c82006400f803301161ecc41086a5083601f4480444588a611142f689b88a5f3af42b5430d84de0c3429784068acf140c3c7452f84de38ec1f18f4b1fce0b3c5f38e551e463f9c1c885fc880f04f42228019003e112c03c872d093e20ca186c3d103a107ae2298019003e112c01183e316ea17e430d41c991a623cc12b88e0827b072447c813d061a04f447c81c903d50c360c884068567007c225890483d723cc2e088d682a70dec186413d91f202dc39a81c9027a1a8c0c8819311ee235c3fc88dc827b159c47c81c908a611142f38ce10566054c09e81ea83fb1afc360878683d702dc39a83e707ca232c47088ed11de0b9c34a8eb710ea2184439879d114a22f4490947d11ba23dc353818d0d7e1a2446b86d92689054e22981c9088a179c2b38153037209bc1f081fd03d600347218e87226639ea0fec8f9039223b409e81fc8567159c22981c9088a179c670815304de14bc1c6859683fb1a542f980b708a6009400c801f0896008c30d88ef0ed21dbc75b88f7261621b443082b3114a07f22fec7a911e5165e0dc8453003e112c6558ffd248a2b3a297c44b003e159c22981c9088a179c67081530a5e1afc567809d037209bc11b8939047514be2b38453039211142f38ce111f202dc0a981b904de007c3c386c1073614ba2b3c8f9016e07242fd452f959e32aa203c8ed0b7a23ca1bece0f2491054e0e4844b08a6054c31082ef11f223ec46d88f311de1ce47ce88c710f6229c9a388ed0d4623dc924819311b9))) (q (ReplayFast.packedGroup 6 0x312229c0191d59009e00c802688a30f8c0418d2f087240f4717444b907e4b22208c4392079068e00c85ef0dca068a204c03925ae007408b8078880f0b5403a92d487cf02c496643e39c2a0f8c1f343ed984204da1f3ce01083a4f7a1f2d1bd221d0f8e20e809b07610f8620e809a87af157431243bd918618721dcc4bd0a410ed68558d848767152471943b1810634ba1bdc37b23450cde2b08c9681a31b0ca1440839c3e020c01592190b4243ea041c0d1066e020c3138c85049238ba041c0d1066e0ec419b8e1f0106210c3d5883f0f76334c35d84610842120463f8e310056465c03692051b090ec68868e2e870f14f4a2d40d19c2a0cdc06888471c5d034619b8e1f08421204068806d008d034601584211c6203442bf8ca3008d0346025842126fa034441587b1103e415428c83ec86ff461c3de437d8af217a21bdc84108c244a21b4c6391c5d0cde700802b1c3e118421081fb0a7a3e4219ac14920650cb631a86f90a923f64246426383f6098a193cb2d02ba4b5a191c06d1c3d068e0d181a102fe1acc344428b803202ac01f80268513169c10d93c3208906f6144828b0f2105760de8f2282b7056c0b2816102ba2b0a186ce8f25ce47742b18ebb09ce4f9a177c73d0e862aea176c8490a550b9681a81d485c70cec19b8a5285a30c941918a20838f1d645cb41c1803207040e380268577006480f944f0e5d0ac625a8b1c8537051468e428588b210d48e4426f969a1e3a127c47508b210a420990af082108fe2179286847b0cbc012422581c213f406c41eb828231720e8c6c50a1106c62a28e14821b4fbc076c1510bed03462308879105a102205ed39b107d02e60dc861e816f0b1c16983cc804b1a6449088bf0e05007e15f82c9003d008e733841d1cc5007e32a824307a500660688023003e009400c88e501a200b405b86ab12560aec011880d0449009627b82ee803312d401180ed0032007c012850501720a12012c019003e009427580bd017212d415d802301da0894476838707d61d0c4ce40bd804602dc1f283e30dc63daa05cc2bb0046089440380d1016e1aa40f54025803212d40688023003e0bbc28740198576007c28084e90a06006417382e9121d006605b8019004a1aa44764025857603440118225016e0f9c1f080250e86527c4e8402581a200b405b892b021a275200cc69b0576034400f80b70362006405e80bb11fa243c34386cd11fe22943fd8eb4803306c405a856101a2007c05b8025003207444b6890f0172247c343836910e20bcc0d141d18576008c1128743047a008c11282bb0e86074211ec0d1005a02dc48186931225074601180b7017223ec46788dd0dc62b2a0d8c0d1005a02dc0d888f703a20c3449541d18046089415d874311f507261b38f4c836323dc34d82bb01a2008c112801f016e1b3445288ad0ff61e6c75a829b06320ea419681b112321a1c4a241b181a2008c05b8bb71e9a23fa086c0d1016e0f9ca5040d18046089408680b711c223cc0688759077a23da068c023044a043447088f30e8e23ea011c01f016e114c1f383e508961cd43bb8761057603442bf861b03a20ba411e828d0d5a072447988fb0f520e040d883b319ee1a2436c86e90e46237c463831d114e235ca3e80228363205c45382bb036207420e4c23d057602dc00f8777021a072211ec01f016e1d8447d81d101a215fc15d801f016e1d843bb8735070208fc193823d0dc223cc46e87a906f908fe0e88735047e2374a3482bb0702074417480d10afe007c05b87610eee1cd447987a911be1c8c924916d0cce228c195887711ae160c31182e4847f0aec1c081d10e6a2374174831b22d9074600f80b70ee623da0e4c1c9031a0c9a0d8c2e90e6a1b3a068c01f016e1d843bb81d111dd007e00f80d080470664476401f816e007c35081b1044a1d7c137401f804a008c00c801f261604344708243016e0f9c1f088f70eb6089411f88dd051a1ab4495878d0c9e15f447687e30d1e21ba11fc10d11c223dc174875b249222bc40c8ec110d6234446f8121119e05ac19682b0847b02dc46f88f30c46093c46d41cf86d63d32068c2e301a206c611e88ea81a303440d8810d016e0f9c1f083e5044a073c1b5823f28261c1c1bf832711c108fe11f80b6839f034417180b707ce0f940e7828f0dd20bb434441cf844a034405b81cf047f1dc447b41cfa7f608fc0e782bb05a20c9e46b825511e50b4671d88d7063a237a11fc10d07c20dfc04a8c7b158e399a0e7c10d044a504c05b8b290429034617181b1021a02dc36381cf044a0344168892b0f1a189c11f81390dea0f9c1f083e50e1e1c1c6358c73191207ec019930c847f0b8c0e7822501a20b4405b823f11ae0b8c0e7822501a20b4408686c7016e24ac79f878c847f07ec6358e3b1652082c7014207840e38ba0e7c6c7021a02dc42d823f12561d5c3ad81ce81a302dc0d8810d121203448ed88eb11c21cd4174816511ca237493688d1114a04843fd88df06364cc2171c0b70d420b8c47b88eb044a04343ad88e085c706c417180b7061b1ab446e42e3816e1c340a686a111ee02d439a868b05c509be13788ea85a300b49fd8c7a85770434470423f821a260c05b885b138a24ac3ac802d1385073e0168988836306c422881ed004a008c00c801f2616073c05b892b04dd08f608688e1016e) (q (ReplayFast.packedGroup 6 0x1d76851809b1a390ef61ff808302820ffc0418fad01120cd404d83bd0dc307ec69e43bd8af2117485183bc8d8f491456f45c18136358a210c42108c24674041452da7b2415219ac5c1066910262968b7e866b0cd41ff808321a2026c6a543bd83f6344a19ac41d07c1026e1ff808302820ffc04d80828623083478642218406058e0448f7f0f5d043605680de814b0c44379409b81361b847e5409b8136058c80c8daf009e02941ed83ff0219058e1de809b02c6088409c8149066a0a94734422181361dbc72941638136029423083db1ca6058c363409b8136106c81e875d014a0f6c1ff80c3009e04360868082813710443ae820f0442026c2048771029239723b8c75d014a030c72e882707631ec41d8440983c210223b7c0a508c20f6c363475d88220ef2363c5a703f6439c04443bd814a12041ed83ff0d8e0ef47b946c78b82029423083e104c639021f0d3d923f5098e0fd8c2a848b43d422b4221882208840a2824507c2376a122c4110442051405284611bb6372c20e803304c5088605285f3048a104480c80c30d8e088401880850f5e1eec4978ed48d8f376c11080c2848b104405282450d8e00c404287b11082390431992c88d8f09141ed8dc7077b18cc2d386c6848b10741228633219e372a052c75d07660ffc04180a5203202541de8daf009e2f3c6fa475d814a406404a83bd168e3a021dec4110b820ef43ae901907c236723aec2211d050ef606182210eba0ffc0418645041e0ef40f0803907fe106c65c8f15003a015c02a87c31932067c7918b1b04f2527430e43bd809e19142d49353162e20fc0a787bb105243b476a921d0156113410b83bc8ebb030c110804f07fe020c5e78dda81870ffc041901901863662052c0a50b830ffc3b243e39d9a4afa0b1c1451be9029605284111ca642fc05284111ca6058c05284111d4d058e052841102c639a46528205007211841ff80890f6e1ed43d887f70fb621046d780530106466c2a592f708361a543b04163814a10441ff81630eca0f8a19ac4cb022e03720b1c09508c20ffc20d8cf11b5e014c0418d0103f61ebc9b7883b0c4e18ec75481631bea0a9483c84cb1e2a3f3c969844903b64f8a0b1c0950106152c23f8039066a058c7d0433599e215ec2b985c11836112419a45c199e21c7c392868921320fdc29884470eb90f8e05284110b820f8c6fa47038f4223243e743e3854a0254052803907fe41e421c84cb022e110c2248fa101be4b4c2b983e30e061dbc31392451ebe435a3b7c46103f62e3a2e0c46107fe00c48e18082899f05241d844c7a16a133c26390f508ba15e42e0476da7fa027a333c66721491da62f385ef0c4e07dc5c747658282020a3b1c145217d02961ff8083014a030c72086e5828242fa052c3ff014a020a333c6670685029604a84810dca02940618e828dcb17ec74040a5807211841ff85a9018632e46cc8e410a96050423f80531a0207ec3db87af0f6a1ec49b787f710761f6c42086270c76466c742841b11321a543b08e5d042602943728ddb1e2a435c05484f08ec34b641d28601829e180412c40a58a9632e42d482130e1e1b9440785770ae2306c38f87250d12029425a85310ebb134c90f472d829e180412e471584261b92386d03d09ea42d228fc53d0a3d1c0e0ae8bd9172117e600a9276838307042fc456f8ade0fd2374c45d1fe50ef62bf9047077a04da373c5610d491b9632092a88dc3050423087af0f6a1ec49b087ed10823f842db92f68db31bd43ee46cf8e02499a2fac3db0be91b369118bea8d7b1fb435e46c98dea3f6c28f46c7a2a6112a2fac79f105217d235ed2430bcd1ace3d887e915c51ab62a586a7828229b2351c0a922911a6631a8c408d2b072c12b92ef00fd153e31d854e8d1f18d4347454f8a9e2d72349c14919511a3e2a48b5c8d0f14f497692c88ccf1c3c32d46618a96020a32bc81d2181188e9e3905a8c1b084c9cf44ad8d8202ac9ff88c31e2e1f3c25690468c0b0e748c54601842e3eaa0e1c01d00aa070c0cf45fd860e4ffa2fdc00d1b5d17de1da8e57075238ea2e8c73d1571170e31a86f9262a4bda2d8c1170156052c7e0458f845e4552228d2b72469034611880d0880b1aec35e840487c700548c643b5874a40821c7c34f07a60e3c7d540838106387a1d9c4390076170a1d8c1ff01110cd62d8925481070f8c04183b108a210e481e81e11c5e163c2d083b519621ef44208ed5042e0ecc29e936110ae0cd4705820d28ad0ece719863507650ed671786270c920ed48ef88411f123c422c7c3e3076210e481e8e2f010611443fa8e3088a340646c243b58c4e19241d9c46107661232041ce0108a20f8c0418d2f0b1e010421c83b5006236fc2e1c4cb022e3e84040907b0326037a1dac3b5256117061098b670bdd163e0fd8439076a40f48318089194a402c6e043b58f5e1eec1da44519c0211441f18461010618e4697858f1b7e165e29e92ca8b1f10e4029863903f6045c2658f151f42064c2b080dd027202240cbc7b7110a3b6200cc019032d160e00c8bc28ad700642e841bb803206ea2b3c019210d14be00c8ad08a5b006440245298032292a07fc01901fd03be00c80ee8a3b006489e451b80323bc21a0c0190681146600c8bf68a1f0064372450980321b9a27ec0190c1913c600c8ec288af006422b40c58032) (ReplayFast.packedGroup 6 0x21dc20d811101be4a9c2628689115a1dee23d85a90c8a491412188bb0aa61384382872508263e5c0308f088b0b0aac1518f9b01ae446c16d87650a32060c2f48601050203f465f85850ef61432415c4231c2a00ac4154877822221dc01e80df09ea22b629e887b94d6293419c83211552206c53c4877949229a419c8321152a206c53b484f815600f412188bb041e21e407080d9044a139c209801d00c207640cf452da5d6083c322852d1a8601640f0884f029a21ec621914d05ea2d1443b487b8072078423d85a90c8a491412188bb041e16ac96a81a1033e15dc010839702622ce42198604909f14b49f08d428cc7462c1c882788a5b14f4886806f10ea14b43d1814d1422285c2a984e909ea14042818735142a284c50f8f3313d6129c33180eb81d6228c42784d48a5b11ec107910d10ea16a43229245048622ec2d5887b027214b2455d41b0a3109f6322822f23160e4413e452d90ea14b2453d13b1081181623d85a90c8a491444b822f0c09225e5fa911b1fd521ee055803d10f2038406c84f9044a14f4545487981560aac151839722c6443c88d85190bd121de28c88710bd121d62118e5c90df035473f486b8e2217ba433c107008a4faa28fc51f2345218646193251ff5216e2d4864111324002429c42b250d21261ce91cc90870e5c88148339486291418d8a46864f117419385e690634d943d742418c26090229ace130a8214d209fc151027e30fa3d4c4670f5120b644091b49057118c04a91b50282470c3d787dd08364d6c37a8d9908ba16242f34827954a1d2c553481f8aa628da40cc04503d5205e9c287b4901b2c3490948078836468a402d03723451fe641d90368fd71eec10c924e8fd310cc7f547e38c4e4b223f0c43325c91f5602c944a8f5346d48e187af08364d6a3cec0370ec91e6e2738fea8d2b1a5412c479782a24f223c1c20512811dfe4a08ea08ef331bc16d47738c762c123b8cf230c391dbe0f0803903863a2228fc8411fb6147a3b1d03b0162009a3b0c2130fd51cb62878f2e8c0317a48de91a08bd70e2494c4461a1964afa193d0610a1e2322065c4470bcd01be065806f221a0c9a065c0cb013639e471384218066102e02783bd88da07aa193c09b1c99032e037809b0196443472642838b524914114c45d0b11068e22e85a9211e17ac2f786410841032e037809b07fe032c7268da91cf240646518d5b1e8615fc1148e67029247ec3d78829034508a604d8da91c9a0ffc651855d04220c9a086c55d064d032e037809b07fe39346d48e791bda40647a190ce80df032c037809b1ef61d8c6f640cb80de026c3328e7880df032c20d903d0196106c037809b07fe3d0c6d48e790066014c23f809b0072389c0fd92bf02821edc3da87f70fb61fb41de8ea1021a399c64682831bd9043601c809b19b6337c2d483ff0e2a158460d905d04521c946f684b5259a045c152810c877b389c0a0805308c20ebc2a681730d2a1802141cf1503960ef2065c06f013636a406582830136356c01585a908ba01bc7bd8579216a0cd42f384b50f464afc37a8ece85071cb437440cb8b66026c2f98e790066032c86a8d5a834711a495940cb813639e48678ded022e00dc6d48053006611fc66d8cdf00de16a41ff8e2703f60a0c95f8f810ac21edc3da84b503461fdc3ed8e6712823a8444c8261077a08cc0e580cb189a3ffc2c982ab08151cb622e85a908fe146c57c924522b9102e256861a84c311fc13043bd8a821d82130c61f015607020d1c213054a40aa037c09b0c823a846d4862700de00cc0fd92bf0f6e1ed43fb87db08c101be037841b0c82189c04d903d1b2e39fc709876f01aa05041d78d01042e1ed43b88faa80df19040168243013636a4750806f19be3dec20890b5034637b425a8213028a47f41de8e6680df026c32085b30be60ffc73c8033219e37b41308d5b087a012c0fd92bf1f0222d487c87af0f6612d425d81cd0ac220a43d5806f10da1ae444a88b70815098604d8e79219e37b408b826088c3389c0a0854d075e1cb40b9426180a6026c73c90cf1bda00cc23f86411d42189c1ff87731c4e15840fd8d0102820ebc7c087b708c2098425a88111cce072c93c86fd052a0d121dec7b50dfa50ca0d1c45d08fe15e42d485ef0a1e42d4261804121320ef40d147758d0219cc268476f8ede39fa3b9c2831cfe384c06a876f028234041d782170f6a028c3b8c7db1fe11dbe9268e128ed30cd484690b48ecb02ac0134657a1da195a3aec5930c451c0e0a68a05031a282a311d42b0c3d17061bd901e8b13457422b455f8aa23e6228ec51d1ccd0ede21e83b68a3b17dc9dd8dfe819705fc01e817927da069428e80c90196188a267c1e3030a14ba230c641042616a4596860d0aba1f9452344218a1e1c5a1dec3891eba05fc2af85890776069a1bdc2cf1e463d7a19ac5a904262b9a04dc3ff0842026c1ff82030b4243ec980808281370cd404d841b207a170204dc37b077a4e4c19a809b0f6211843d891fd1a3e30742b984cf1cd115ce055824300ca010410682a50e064fb42b991f288c30cd422e857923fa1d7419a43bd81360ef43d88841248e1d9404d8d63013634ec19a90b5096a11742bc8461077a1ec442087b50fda026c93e8f7b1a3a05146b285a921e21da23b2c6391a750ef61ff83bd0eca3f2a159c1fb0565)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c8f980631eae17742629102834703c40878f5d007a02a432083d1005a16ac23d85a9034a22a47ab8321027202ac229906503463c2c7cf8c4d096a154c1bc887b254e12b49ff881b075a138e29e8ea0875b513490643799cce21d44224321a6963fec3398297815604c20d2c0f1021e0e247ae80a9034a0562123ca7f14ba091c52641a5805a11ec3df91e90c262b3c63a841909c63132087c03d01e202a432083d1016a06840d2927f0bba176c010817d22060c841bc810f024a122c2a98f7d1c7639b453f8a7914d62aa41d68297266e4caa087c2c1021d0c8688180f10c8200b42d5847b0b520c847ab84c582224a9c1cb432187a200b423d809d23d204ac30986170aa6122c63a84191cce2fd42c684fb1fc502a63ea80a88197032c1909274819729941958a74815302a423d85a901e216ac29a84c501960aac0648326876b2a0c542873f15110c9e1cc924527fe0c5443040cb807a03c42628f5d034a008493f8535015216ac23d80cb01be0c9c28384f31fd5032e2d48399248a0ed4310839327fe4d5435580ca876b16a439388c30e524d5484680ca864f03c426285a908f60e647ae85ab0a6a491401e81a5064e00840d081f701be040c28e8621071a0e4c9ff86b50e160ed228ec72711860e441dac51d0aa60ed429e90b6876b38ec6a18e0b1efa0ed480144c581e214d4054847b0b5249142d5869d098a0a8c064911b0ef51dfe00c85e88ef70aac9ff801923111b7e161817d0172069228ec51d1ccd1a7607880a9098a14d423d85a9248a0a8c88d80d701920aac01e812320ca006489685e9046e2c64371918a8a6b0b2c29a460196ea08dc310458d9cda150c8e3451d8efe39e2245cc4909160c7c1978a64898b00f4054847b0b52491407880ab20ca14d426288a90a3a044406f451d815600f483285ab08f608dc8c588c3095a4d54355924b203d131607880ab007a419429a847b0b524914088847b01e202ac01e90650a6a313428e84c48a6b0afc5fd451d9f3e49fc8e244c5815203c4055803d20ca1314626851d0712056228ec12101e2048c881847b0b5204e492281a10bca404425a8305112e106c37d88451cce147462444c588f616a492280a9015600f48328c4d0246440c871812101e216ac02f8a61238a44b462684b5015604e495384c50d1214d422982f90bd21c142a986010b1a2112300ce670a3a291c533832114e9163645688748a6b16a40d083050bca335498142dd908a4e1c73c40a985ba16a423d839901520aac92285ab01560a3409840b9871202e40f342dd815211ec2d492450b560a8c146911b007a1d940c3887881531634054411587d639e2054c47b0b52491416e803d022a076c0f180a905b60a4c5f240a980b202a208ac03d228e0694010817d01b2045488e42dd88f616a492282dd007a451c29a458d85820b3c07887d5021d00965058a0d1442283c57486df00490e661ce83990c41043e01e81e724fe0694010942501b208943cd40f789ea104a05ccec7017102a605484db021e03dc08042dd807a03c405580d920ca3c2a14eca1d14162864507869d05ba0a743ff87fb10e6229475b8a1b0b1a3e7c50f875928fd14d60d2802102fa22f2296cdf320ba39fa078c47b0b52191492282431176083c2d5827d109e0534055803d20ca03c406b80cf05560a8c1cb911b0a3217a43008bf521b61a24382889507e3154c28640f1909e0534055827d08f616a43229245048622ec07881df2712213c0a6803d041e090c45d847b0b52191492280ab04fa03c40ef819f20ca1f4c1078645048622ec23d85a9248a213c0a680ab04fa03c40ef852d027214d413d910d007a067c00e90650aee16ac1cb856b0ac212d48e288c907e2106c302d1091b2e456c70943f1a21a12d413e8e67041e191423d84150ef6186443d83f10f0a21ba29ac243117611ec2d48645248a00f410780ab04fa077c0cf801d0ac2419488682311df2462c13c814f225a1c7c17d8c4d096a14d420d91091a92384c8af91b68a6b3fac26983f11a92384c29a8869236d0fc62b083f081e3213c0a6803d0156419409c827d0a5a399c23d85a90c8a491412188bb041e44342d585e915ae180416d860501e2106c62692a7098a13d425a868910f61c149c3886e909f213c43b427d88f609f2427c84f041e191446588af0bd1232e4388f55254904c61cb813090ef213c3d1852d10ee399a427c47b04fa11ec2d48645248a090c45d820f0b5621e401e820f048622ec23d85a90c8a491442780d9044a0fcc08848c9898a4b32463c1930501230688d841b07e644d47f5487590ea350a427c03d0036008405481d9033e0a8c16d8b1b20a109f6107827c8653213c5a58329170e0c845c448bf815600f48328879117b044406c4227844e1eba45bd1091bc20806231838683a72ebc0e98bad04021d2c5da41df83be446c2784585a1260b6a057c5a90c8a49141078015004202bc059819f034e4b340ef81d9163630c2296c6450b0a053429688af041e17a41f2887103be2d12457c20f0aee064c7a0828087cb0f942f4452d8b0a05343d1852d10ef11ec1078a0704fa282c19c83211442206c50646638c8a08bc331484f87422e145a54585807a02ac832852d08f616a43229245048622ec10785ab04fa213c2c2847b041e09f401e85a90c8a491412188bb0b56) (ReplayFast.packedGroup 6 0xf4156811484a7032c40780f1007a057c08a80190af214d4129880f007a0ab62d480ab024222a42564253807a04e423d85a9248a4d541cc811f20ca147425a8111189904a601e847b0b5249142ef850f0156232406f41259506174455b411588f616a492280190aee16ac40582d10196045400c8577024a3d042d4847b01e2202c099812904a60b8c538833d1485094e5058a0706722882094ce3b0f4604a20ddc0151e0104a65038a1d04a62812092c80b08f616a492280190aee16ac1688115003204a453180f1019611ec2d49245024a1e8c0dd4125901e04943c38725196904a607881151016032c23d85a9248a00642bb85ab05a204a471d87a305590b462ef8842855b2c04503411581960064078803d02be045214ec2a30b5211ec5ab83ca82673d7417c80b882530cc41568a0f0656282a092ce671c7639b428b863b271e2a0c52782511471045623d85a9248a15dc2d5839722c622fa07dc4f51fd5032e23d85a9248a00642bb85ab0bc6202c421407788f602748bd80fa8033032c03b801901e2049408a8129029a129c0c18059053a21c462f8a6308f602a41a0829702660b849c8411580320494065803900ee03c408a81a7025a053416842dd85de0cba168c29707a217942b4412d80b210cc03d84f307a9045600c814d00ee032c09280190bba440c2ed847b00b200e408a812d08a504ce1778132825b47843d1812d05a1049606580590032049414e8871025217a214ec03903c60bd403c412980b200e40c69090824b032c01c8019024a069c010814d07c904960658077003203c408a83d1029a06040f181cb007211ec2d4858305ba04943d185530e06283c506831b0709049673681491b71032e03b812901e211ec14e85d90a1e3cbc88185db0c4e1bd408a8f070bd604e409280cb0b1918f65078a1f0e86288a2f5c01900ee03c408a8f0702520a742ed847b0bb2143c79785691eba440c80f83330bcb1e8c2a98af48ad339b40a48a0f14160cac503429d8032053414e43b5876a15a43ac8747157916960a48e668ad32ad43a18ab8853b04542d4847b01e2202c7ae80b905e604a414e84470bca17fc887429d822a16a423d80f10032202c7ae80b905e60bfc09480771e0e16cc287908d0f460a72197ce6d18060ab6523940914a504a600c814d0ad203c403b811506663c1c00c813305de230c09441339cda05241568a0f144206341978a0a82530ccc7ae8f0708f604a4099844718be0aec0c682ef091639b2199cf9f18de13bc1f942ad9cda05240ddca0f14420ccc50341299eba0e2423d85a900c604a462f8135002a00840d382f307760ab478181b90ce61692094cf5d1e0e11ec2ee818d2206122c09482bb1cda06ec7cf82ee8ad316a42f3845d022a11ec078801910163d7405c82f305fe0c0416180771e0e16cc28b848b11863fec31086810ce608dc0a484d100be0274090829c8a2f399c71d8e6d0c76121655b8ab50e9e2a0a08ac0f1003201dc23d848502290b4650b8a0d14160b447be44c5948e1d3c529448587a21e8c0a68a0f0bee382c18a8a21065e282c5318a1f0e9e38ca18ac5db0bb21cb40d0411580ee0064078811485bb2184377831516ea20520c7cb45026d04561e887a3029a2b7450785f71c0101de16e818f08f6006432090c70072131403b80591fd61e8c0a684e71422478450c8a1d142e284c2428114898b0b74253c0590072424216ec5f30b6603c400c87350c82063c3d1814d143240142f58a1d15ba34ec7008e4d1b9618f43e6888f102615a2065c0cb10650a76939829c831f063c00c814d101619042d5847b0989063e621847b003203c401240eb87e6225a012c6410bd216a42f3845d00de16cc3d1814d13d628744058025140a03ac50b818f142e288428b82dc831f01a42428d5a804b1cd40c6818f1eba2e6436f80251f3e1d32075c73505d61a7450884f509d214045098a1528fe129c075469d8a7601a46a594791a3919ae3c5878f0e4e3fe22ffc015258d16363438e668b0b00cc84a453590ea399a28ec8451ccd13162d492450e161c141cb88610cd512b623d9065026e230c4308621062a08da201c47b07323bea1f8cb5b07e22f543ac8ba687e31d4c3a8874b17490e5674284231acd0e167338e3b1efa1dca177d20d05de47fc5424379807a1d92190ca3d070a28ea155c41909d2105214bc47b0c221f820d1c39d0575043e5498737152d035e0ab8b42819f2cec9e68bd50e7a2e92054c6c5080500663ea801880c711ec3df8f56803302a401680f10b5611ec2d4810f05560a8c00c805f00c6079c3e18f570bba210a00cc0a9021e0aac01685ab00320b4c06782970192035c1cb93ff062a2c62067c01905a602a408782ab005a16ac2d4839d072a033c09180d7209617643798b18819f02ac1cb81348033043c01e801903061d9200cc0a9021e0a8c078802d007a16ac23d85a9003222a47ab83210192033c83285848033190444a82a301e200b401e80190192035c067906517ea0fc200cc2a301f6190401685ab08f616a47ab81a305560f4401e80ab072e419400c910f026a08dc4618553075a395c0a485fe834b154c40f8a7f04a229320d1c02d1cce39b42a482ab07a202ac1cb81351186154c8e340fb805a11ec8f48fd10c2603ea087c0f1015200b42d5847b0b52043c7ae81a30036)) (q (ReplayFast.packedGroup 6 0x4b3443540b7a02a51348e3875b157902be03b85ab08f616a41218645213e22ec9228577108501de00c821308f616a403b87090bbe176438780af06ba40c40d08b750c420be413481e6815f006410980770bbe1c3c2ec844708f616a405791cd1e420e6413e8f5d031d02be23d85a900ee176492280190bbe1c243888447042616ac5ba80af10161a2405b84d701ce0e247ae83bb23e6104c27a85ff0965039e2238b450f8603dc25940b7815e006410980770e22177c38780e50bb203ac22e83b51cae02c405b8aa514fe095452640e5912a1b5c0d040b1872a3a82057c5a900ee176423d862116ea491400c870f0bbe1c2438880eb08ba111c2d5806f0be6090c0f9822f11763c6488d88c105b61a2407284dd0162104c25984f5076a02dc53f8aa715562a7c17483810cbd01de075845d003211ec2d480af005a190432280f1054e0a7c03b835b00c6039c30883912062446c34084d105561c72073c5a9015e191400c80f100ee0d1c1ad829f0baa00b4223821308f6032c5a2813480ef02bc32080f100320a7c15385d50c8a00b4075845d042616ac03b86c10c2e184479080e71eba230408a855301f5045629f80b681fb131452840fb94ba03e652681e914f1039e360847b0f863b5c20c84db09ae0b6c394868880ef02bc3208553015e175400c82130b5211ec016864501e20a7c06587c30c822254075845d075a395c0d280b70a7a01dc07381411c5903c605785d50c8a190400c821303423d7407882f907a503c605786410aa616a423d80af005a19142ea801904260684320836f1e42032c161837702720ccc7ae91f301d611741d68bef1cae32ac45480e7016e091a073c47b08360e547f58e2d1b5a0356269917881973d741c481e71d8e06e431240af81d6111c00c821308f616a492285e90aee02bc146829f03160674065834716ae14a488d802701aa039c07e83d281cf11ec92283c715aa154c8188681036a143407c923b01cd03562d4924516ea1bcc1f382da8197006410985e9015e06740c58193053e0a342b0847b0b524914075845d088e03c407d80fd1e4222541b98139019623041cc872907d9032e2a980cb01aa0fc207ec7250e4e4b3488d8027016212c43bc40fb851a11ec9228b750c4214bc07d878b0f0e1404275815f08260e4c80640fb8aa6225490d8e570a5a14f40d240f18032084c2f488c7015f006410985e90ac211ec2d4924501d6117418c80af101603c40998f5d01720ddc1b782c306020bfc09c80fb0dde04844548c210c4613c420780fd14562a5453e8a9313ee05848eb40fd88ba22a42b08c131056302a07dc78701f903c607580af1016006410985e90aee158423d85a9248a117422385ab037603ec5ab80f1022a0f1439288c1259a135c5c684b30c3212d48f48130822b12bc2b083190aa60f4c79083750272094c59c91e9022a186463a841b0196035688480d481e316a423d80fb16ae006410981bb01d6202c2f485770ac2491422e844716ea03c41e282db052e057c26d84f503d90a5e40583c505b6446c10981bb0bd21e148e284db03db12cc4ec40f18aa62b5407882e10a72032a07dc0af0032084c0dd880b0bd211ec2d49245088e0ddc1b7830f02420c4c45492cd0c023c840f6911b052e135c07d84b2852f0ab486f41ed9f661d9c18284d709f212ca078c1ed01e1077e55a8ab90e6e2ada07ec1d305c502be00c82130bd211ec2d49245048622ec07e827d015e077a07ec2431176006410985e90ac211ec2d4924501d6117433180fd096a420434084ab18de0a041e183c702be40c420d8621046204c629c813083db07b455c873b156d07b63ab8745157904c6422860481fb006410981bb08f6198c12188bb0bd215dc2d492450b5607b414083c3078e2b542a980fd04a604c207ec47b248a090c45d80fd18de413428640fd88f6491407e840d01cd094e1a593fe83db0fcc23d80190426198c12188bb0b524914910815fa23645fc16d40eb888e03ac00c4115954e3cec53540f1904e2aa2075c2a5007a11ec64780ab0296411c3e79163044a07b42738b3d01d64a1c59c40b78a7a38b46f991711cfd006623d80f1003202dc01c815f052e094c2e985d70c820f44621914d0229094e23d80b701e216a41298b5700b20262129c47b016e00e4129829780b2413c27984330825094e0af80b700321e8c0a68c43229a016401c843300fa06445078a071416287c1958f3a80ff455423d8059015200e403f8feb030a03fc86b415f8faa02da04cc03907963f9c04c41158c820a5c16e40c988f601640549077108502de064864101e2057c05b811482bf006406485d30c82045435f86c102530bbc67f4115803203242ea802d0aee16ac42140c9822a03240a640cb916e14b2064c0f104a616a423d8b571fce032c00c803d02be032414e81288193045406585a908f603c4129803d02be04cc0648b57248a00644558115019616a423d80f104a600f40af8133019241944078b571fce491400c819f01be00744648b5707a21c9431086f3024232aa064c0c903750b8e2968395116d0b861ca852c85a3230c300425384a6053408a42ad8df60b7a129c0cb022a03c401e815f04a60324151847b0b52491400c85770b561464193911a84a7032c078803d02be11ec2d49245003215dc2d582d10196094c194880f01e2) (q (ReplayFast.packedGroup 6 0x3f42f3844308ba2d5c21e8e6300a23f9c5ca8a95004a49fc53480c7013a0c940908a7680a3006421e815d00de16a41688a771ce20a1c7458d53199e368c231838700a103f600c815d002e084c03785610af20664731843d152a29a4738833b221103be037801900ea190400b820f02ba03bc2d485e708ba03f20b0c15d01fb10f453e8a351522095c72440ef8032057400b821300de16cc2bc8199087a398c0c780ad9186122a00bc0750c8200642d485e924ae0ae40d5924506f61c9496680ad01de00e407f80fd002e0f2c178819f003a026200bc0fd00ea19042f492570b520ae4922801906f606ac39292cd01de03fc2b0880f15ce01bc00b86fb02c21e3c27490db0369058607f816109de06ec25940fd80ea19042f492570b520ae4922801906f606ac39292cd01de03fc01c80fd078a40ec03c8101880e455207fc03903c606143b190d681fb01d432085a9057249142f4801924ae06ac39292cd101e005c37d80fd09d213bc3c740fd984212ca07cc5070daa41a200bc0ef00ea19042d482b9248a17a400c837b007201f400b903a81df006403a86410bd215842d48ae700de03e2056c0750c8216a415c92450bd2006492b81ab0e4a4b341bd80ef0072078407e80ff0792043481d861f0382157405690ee81ff006403a86410bd2495c0d580fd118616a415c924501de1c94966837b0ac22b9c03780ff065206d405682a30201058653182f7015a040681d851881fb01d432085a90572491407781e1007217a400c925703561c94966837b101e515c1158c2101fa0784a2b822b078e455444f903b1636146426c8bef020103f607e84fb17d103f68aa86d5247d03be03a86410b520ae492285e90032495c0d5837b101e2b9c037815d087a03bc46180fd050246ec06440fd832a06140ec8567195903be32085a9057249142f4856115ce006403783c7050206540c281d90326159c0778377027229f44fb8a2b2212058470840cb80a602748bd8039058a0b640798567030241a2052c63b1d1501d603a80a501961ba403780190349031e2fc924080eb0294065803900ea006403785a90bd249bc1a180c700a6027c8bd809d1e36185c668855302623a5c8aa807903c61f9429780cf03062fbc15940cf96c62d4439e8b60818f02942d483430bd2032c03a801900de031c790861101fa0f443f280ce81fb08bc44a855302622d3c74b40c780de00641a1926f007208f407e811b112a031a11ec06f0032154c0988e9714fe2aac39e8aa8845f0ca48358e62823716a40d38f6907ad03f62d48b450f8607044ae8624814b00640378579034a032c01c80a508fe014c7e8809f22f6027408d86c122aa133c03c40c78aa6031a052c0cb00ea006408d86c1014a2b4c1c880d3045e13f48e740d380720b5416181db25aa034c83440a580de00642b085790aee3c840528e971c9207ec07e411b80de006403a857701963a5c724811b03f62944529873714a9046e01c938f1ea617c408d90ea845f3c8c2d484430baa188a0f6c95d0c3907a67238e3d101a37f2072c1f70426039207bc4b101ed06d6738905d1bc906ae2d484430baa306a065c0190b5204b40d5843d08ba42d42f380cb0d82184430a82bb27421ca484c40cb803206ac21e870d019601bc063ce97018e06be2a48e8a835704b400c806f207a06ac79081a5003205742f4861714b629240f48a768357032c00c815d00de043c74b41a583ee084c0cece9701cb39c44a08e6281970064065843d09f642d2065c895025a006403a806f01963c8407282131f16122c73140cba07a04b400c815d00ea16cc2f9819d05fa2b5434586750196084c783895b277e164c54683b714b606bc4368a8e819716a41a180ca833b225400c815d0b66063e54a8a69152e29f436d873d0479039644a80e5034219cc7ae872e8197225407281a10da6032a0aec41b207a3d0a087c10f1529018e6598063199104b603780190ac215e407cce8b1aa630347384075803201bc2d48645221a083c15c85e9248a15842bb837b18361cbc790868101f200e40f0855302620294096810d00ea187a086c20f04561dba03ac5710aba164c0cf82d5058601d426f83cf0a1a0434840412d87e23a5a052c89515aa02941b780ff9cce396c0198023272d03e688680191e8610f410786450bd215c4121806f01f2328c2a9813102ba3ca42c98b2f177e2ef40d583c081f33d0c06440f781fe137a064c0471ce1029644a8ad50651018e019939680330064052871500c6084c2a98131019203ac06781e1069e0f4c52e838b01f1033e10981a10c1a2d147aa834706b6317c09a40c980c610cc00c80a50e2a04c42a9806301ee078423d8059025a00e41098b41015216ac9728feb019e17a40648613048e395a096c0630072006410980a50e2a225409681a6831729fc55387591549033e3888709104903262f48611019d02962d580630aee00e405280c8826314fc271411588f60164054843307e64dc207bc4a700c50296031801901ee00e402c8fb90bbe111c23d80a90b5210cc1f9815f1fd6135c9668729014903de031807f85820b0c01c80591f7211ec054843300fd03c624280f10ea61d6455d40f1950a1d2c54340eb85f21d82073ca81155a2a82057c47b07e601de59e815e80c701dc0578019042616ac2d4910300c6144c28a880b072e) (ReplayFast.packedGroup 6 0x40603c8e191b3a398409f8859195103ae00b8e83020203ac70281410296285a080c211008e107474a80331b6238c407fc1410fba1ea437a82b881fb0f64318846f051103ee359888881f3108c7c940f797a64ecc5d140ef8d662102075d4791b9d039e00b8e9e80ab1bf402a40d381a639343188e9e81cb00ac0198d48803328c40728bc900310396541824b14bd034e31d862f1ca9032e18b845681931cc439582c10ce63d4a063c4451d0902e63df8c9e815b1134a1340a5863e054a03cc1410f25005600a80f680eb4e2c26340578596015a037c5510d5d018e35d82bc80af0b543f8402588c611c46d04019849a296200bc06f003201d400b80f900de00640128075002e1c3c37a8e631d1639c4019853d00ab052484a4025804a01bc00c8075002e16a402a845d216a01042bc805708fe143c3b4908d014a176c1ae81a70aba1f9202bc06f003201548868579004a01d400b80570bb61ba42bc80411ef63d540d081a705f2032c1c48f5d226d015e8868769066a19fc371895b0b2607b202ac06f003201d400b802500ae018c23f807900aa029417c838e80ab11fc2d48b5700a902962ed81a106ba0c5203cc5d30bbe02e2031c47f0b52191410782310d8d015e0378019014a031c037801900ea005c01280a5019200e402b806303b601e42ed870906c60d741a69031034e046c010844d026901e617c80790426425c5cd839101ce187203cc5a901fe42941ae8b570799018e02b806f003201d400b8025014a032474b80630bb604b40d0835d056603ba031c0e501d5015e037801900ea005c01280a5019215842e9805700c601e417c80ad0e120f3203cc06f003201d400b85d3004a015c8e680a50ac2018c2f080c90072040406980791e46070c30e40a5804a01bc00c8075002e16a4322820f014a078407d90a503422d5c65f40fb83c200e41078645004a01bc00c8075002e158402b91cd197e067c2ae861d00c60432073c1611ee103260ae80c881970b1c16b81e681933a2c6a98e971c9206bc31d848f00562fca052c0190191009607e806f003206942a980a5004a01bc00c8075002e3a5c099806f003201d400b8f61016d0296065806f00320294063c2b303390296063806f003201d400b80251ec202941a8855302623a5c05b861701f502962a980190b5201bc03a8017004a032c06385d9030200e405281a70aba3d842f981311d2e293453f80e714d62a8c75a85550f0216020c0cf610396057421e8f5d239a2a4c53e8a970e863a4473b8d591b4e395c0178b08818f0094037801900ea005c2a98f61018d03fe85285a9034e157431140cb80de006403a8017004a3d8405285a90486191410781e1214a057421e80cb0462154c0988b770c422eec5aa8bbd17722e7479081c7063a2e2a065c019004a0784064c15d00de0322012c06f0032009481e841b1ef63a2c1008de4804b0294037801900ea005c07f85db0342225431380cb004a04b474b8553026207a405b8a4d14fe185c592412d88364da2012c15d087a28d40128a7c81ff0294037801900ea005c2d480ff08fe04b40998b750c36164c0b0c6750cfe1c5a099d1cd073a0e6c7d5412d84261c248de81a11596375207fc0a501fa032c037801902c203ac0fb8e971d1639c47248da31c3e00cc2a740fd80de006403a801701f31bd481e841b216a12d428f8e8a81df3a2c738846319b103ae01c85a9214a2d143e1926f0382188a065c645041e0a02063c13103163a5a031ccb324c6018a056c0ff2599029600c806f00ea005c2e980ad0bbe02e42bc8e8b1d2e39c47248da3035e00cc05281fb16b902e62d4847f0a36170460d40ad80de006403a8017025a17842e992ce80eb0254662405587a203ac1e9405181063872012ca4904a2392200bc01900de16a403a8641002e07dc109802500a2179c221845d00aa2d5c5cc80ad1d1639c420d93dc815b084c1078b951fce449202ac0750c8216a402885e708864914012801700aa226405680cb21ad02b603a86410b5201442f3845d003202b437d841b004a005c02a80530886491492580390426083c03780c70f0e1e3c39284e901321dfc07782a3017103be0fb94051ce102662fc86b50131031e32085a90bce110c922924b09de1b4436a850110b61c9404c85f914c602e63518260815b009403a805100aa19042d485e70886491401c848880ab01bc00c8017042601d432085a900a2179c7318443004a02b402a8727056d015603a86410b5201442f3845d0032005c012844300de07dc10782131cc602b420d924500720b44245818d01f20152056c6410b5202b4393878b0f0e188428283930102063424540ad841e19042d492450072084c168848b031a2d2204cd3ed229d01563c7853b1d1639c42318f9280a3005c03a8641003216a42b885770bc6014402b805508fe146c922839680af0b3c1c8838d0ee1015600b820f0426009402880750ae2404432085a90132006c02b8bd9046e188c30e844d225501460378019002e084c731819900ea19042d980510916230c3c587870a02063a028c0750c8207f400b8191004a00e420d807d01022d2402b80550cd61c9c2828786804b005c109820f00ea190400c806f0b5200940c88f5d031a179c22181330172398c18080ad0f0d009600c815d002e084c10781f700ea190403785a901de)))) (q (q (ReplayFast.packedGroup 6 0x2e604d80b9053e375c6ef8d71038e345a14fcd4b1b3208be2a5810720060e848fe87b110821ecc3d587af0f7600c40228467180e01ac97b8217210502e604d822f0172375c6ef8d1700be517411891b71d8a035c89687b102aa07641e188410fc650da05cd4a9013608340188e8304620b746a3945d1df202e41e1829f0db22fba16ed1fd0f6a1f6c2a5809b1db6053c77c8e7085b31ebc3dd90a71b31070e0e1904681ef0acc2a980f685ab17342b08fdf07f50b468c187af261d0b162328d8e857b086c6d842b9802e3a5215bc4010a610ace32e80170cb50ab6102901b0111093604d824d245237a2155c42717c10a9e38c8bd0853b051437c8ecf20c50a5e38c87a10e250a2670686ab285d0a1e04d8e9484ab18cc74a424d891a21043d8809b19ae4bfc03a8e64848f18cc74141e3843a11cc2d381fb0d6650043de81e28383026c73840f99002022203fc00900fe394a071c0590fd101fe126800900fe094c35880e30856380407c88a9250e053c269846314f6218c9038d3a81c7118c07180f9001a070469b40f988c634ec0da8d8c81c7118c6fd8c6918ce34940068033084603e40718d7c80ff0024123824d11760954129827d0d6216c4143807f205d0a1e23181ab259636da13ec00d1c8106ae0a0854508c64dbc53686870b7606aa12ac2530faa095484586b10206372c70087971b19095612987d50d62095213cc5a103564862071c0e3272d095612a8e4084c314f412ad4791b95091e004824684a7026c72442518d86105a123c2471c9909360048e4c848f38ec11ec203046f14f40b7422f8f7e32ca115c103040315143cb41e98a8a07a20f6c00d1a11076e04d8da28387458c3ca8c8e82b7458c57f41599e1e458c86c8158801300240ad8e81001a056c0e1846303b607b468590b91b0d07b629e8e2f02a246ac6b141db82b617ec0e1815b001206bc21980591eee076a0f4c2ed24e1078e0008eea83b740748ad8e2e8387056c74e41a58222323a0adc1a502b5069e59f8c871081056e0048e79001a056a0ccc471036900260cc81a7001206be04d8e92833300240d7842d00b2069c6708199201e0da423d8feb0282134c8bc807f1b5d066629e803b154a066484541b5805620620d7c009034e06bc73481b508c6358c6d792ff008a20c20d7c1af0012069c0da81c3201e0da46b18daf038f11ec01587a88387118c0d4848d10821ec49658d011b8106d60d781a70012118c0da83691ac607068db919d0ff21eba0dac463091a20fc215883b25e906be29e80088357001436641a78012069631c88f108c614f4228419da50e4bcc77c419989f2478422193588013002474e41978b422f5c005943c82df0524367415b804236a2073c151188d00260cc80e70012065c25a84cb02b50026104903f1c4e356c23d802b202e1edc3d787b30f6a1e643dd87ab0fb63fa46d4805f013e22a410b814f22e600240bb80410eca37b409d810700d6095c0b741978856065c7d240e7833210b402c80e7207e389c23d8feb0282134c8bc8da919b601fa073c19d096a08240cc84cb034a38b46de814520c648a43da853b0fda149490486f51cce422c5278a1d09fe039a0d2c19d096a08240c5419d833210b401d83fb032f15841048e27032e4c020ccce8b07b608242348e27032b4654980418f8b360c220c5c1410a824a820adce2726f237b20a9c04f179d046e01592aa81ef04c4552402188e207ba00ac021002901fe02c84391fd6136c26b847b167a01fc26484e71fee4f9c20190d680ff10e423d8b3d07e64d647d0844900fe100c0af40e786be1e3a069c565096e167c44940c983964a7a03cc0f7002e01e406980e70e42032203cc0e70e42005c39a80791eb614fc55540e78236039a064c53f019101e6107837d00f104b622e938328a2519a08dc0790a8604b408d801701a5032639a80c8823701e408d8543025b1c34552411b80f2005c3178cf7049103de386807881cb086c0fd86b31fb901e6072811b00f204b4733854702861bf42c240e5823601e40968e6707521cd42a98547002e39f40a9872101ca03da096c07902361cd42a9812d002e054c0c0815a830b022c0c1d39b0f5d056e2a380171ca20504099947924261bd46f887b50fb633cc866814f0206052c055904702b604bc1a4880e82a7151c39a8e3f1cfa18c41d7872101ed04b639a85530236151c03c8017042204b40a987211cfa1c842a38141160a51e40a58df082a71cd407b8bd307423d6c99483f1172609e2096c12d023601e40a98181a73620ba0a9c01702a608442a38033028206046d590191abe46dca3c90950f6a37c437a87530fb6203c42a8172830311c40a88f7923f5054e2a3813f8e7204ce01992aa825b046c03c80e5802e1cd42a981411cfa11bc39085470e6a169c09690191a9203948db90950f5e1d4c3cf89c927662602096c46f1b2e05441118b72823701e4713410d8dd61cac37684568203005c718407980f218ec2a187350aa62a92075c85109a901e62a18735002e154c03c87210c5e03265e993b31eb603241f8407988c6150c00b807901d6040401984630a861a9c71841019c32391480c81411a9e00ac53640eb802e3a0c0699019002e38c401984632386108c6b240798e6a154c2a18aa50e6a154c2a1801701d6040403c91fb0f6a1fb439a86931fd9) (ReplayFast.packedGroup 6 0x8c40a4831e865702f403083e90656349c6a2803308ca21d48e1432b817a359418b8060865316d48a943279ac6120411e8534864b026c3d691fb05ca355218fc08305ca47ea18ec875008d0c5e01983d911350c2605e8d3a85db196403f40bd817a01841768481001a108c7008c371b190bb62408017084638049d7919c81af052478e40bd80c2108c45d80bd008e08c417680d705ca46da06bc4230902005c023884705da017c3df90cf0462370417291fb28ba035c65242eda352020a05ec061084602f41f081411c6102f6232853d017a4a02162d1c1012109461018fc280eb1b14128406180c201d469d42ab8c4e18bc03f407580c2094c03a80611c8101d6030807502d210ac63a8481002e47a4309807f0e6a03dc0588e528537196403f873501ed06ae22e85ad213615ba0b4c42b27a104f600b8e5280eb018403a8481002e394c13c80b18902189c31a807e80eb01d4058853d090204f432c848d11e221043e385a11ca502c623382c480eb1204231853d207a15e485a841b096a468c4228841107e1ec4a2d81491faa38ec0fb866700ea373c16e8d6e80c30184058816881731eec05c41698136354a058c0b100c206ac9758168835722ec058806102d20a6c0b488bb05560bb429e82ab0902119418481ab0c56001c9658d108357119491781aa8613119429e847d0f7e10ac94384d7062d0aae3df857285370a6c15582ed9a4234cc1178fac85573514893830885370a6c15584810c56001c693948b1a210aae14d814d0f460aac68f8e6900620bb2155c53d053605343d1847d0f7e0ffc22e842b250e135c05183f509ca139c2708b0715862bf41558b028537120414d862b000e349c0a487df000a4d3214dc465224e39a469881ff245e4dba0b4c1690536358c6848d2f0b42080c98094490f5d0c6ea419448862b50f43d74279a59221043d88278861308f46b4429b8902005c6b241db8f7634bc05cc1510172512203ac075054a15e418441698a7a05a40d4842b207a0a6c0ed8d6283eb003c0fa42dd8f76088c98880be854303b468541ab9a6230cc68f416982d211940d5862b1f7e165c68a41aba85a358a0b4c1ab22b2449c16e84431a1634c423281510f5205a400280ed2591076e315846518da001453641ab9f7e1fd468240b98f96493a030c0b100c202e40d588bb062a076c215928709a622a40a7853d05424b020edc53d117610ac94384d709a611f43df8465062e0c6c0a78e2f236e0a840ed431b917610ac94384db18ea3be41168b790be63bfc0f9431788ba0844051831707ea189c25a909b091a17bc3648840862f11740518eb8862b0c5418b87a3114e4eb218ac3170f460534454814f06360c52150c83f10760a8218acdf5062a38ba18dc42b08fa117494384d70f7e028c1fa84e10a7a285a051c45d0aea028a18bc5f30c110c562a581072791032e7fd86f101950c268f980a885db233444d42dd8f46449c652429f8f46053451040b985ba0a7c0d580b908560bb205cc1ab085640f405c8e68853f0b740d5842b053e0bb681e8dae853f10ac81e802b08ca169c14f82230f7a50043d89055236e0ff46448572835706ac16ec53d005610920d5c09b08ca020c8ce841b207a3a4a051d0f50b11018603080a3035638c48db822f8f6221040edc7af10760b720d5c2870147018497580b100c2020c330822f046246dc01581410f6a1f6c3d888410fda1ebc41d81db08fe118c19f916503561f7425a841b0c4e1bfc2db879f07ba0bb40a780a3002601741fb83fb08924382176c46301363b6c0b88173054214dc2608105070219a442542e58a7a118c3d787b110762104403819c85c7005c0d742dd88c614f440242a188c614f4299422f81364bac24082e480c30184058416f841605ba0edc54902bf1be484a406180c20b748c782e280c301840af918f1c61057e030846702be06d4041415f80c2057c8c7802b08f610ac59e8dbf0ae6132c2d082032432382c7d287b70e020cda0afc46723fa08bc3d78203046e460c705820d11a9018645d80611b62076c11e8d9308f635d461c842b22b200fc055814b07e6111c150815e80c336c404d8da304060184174c2371b2501860a28319041a080c503842b1b0a47f42a581070f6229344f788410a0a13b41968a511fd63ce40308b3714850b9600b8e9285c738c4170c481002e38ba16ec4811b62005c6d742d98f76112a14fc045044649720afd16302bd069600b8e808173052498c40b1816206946a5829f017239740a482d88173385401e848105ba005c05c91a885bb46dc3da87ed1cba4af474041a58162069414f8d4b1ba20b6616c9054853f12047418e5d002e499411b8e80834b02c40d28e151a9637448db87af029a12040038e5d1d02083c05f81ff1229069624081a5053e345c69f8d4f23fa005c3da93cf1a990a7e0d2809b236e1ed43ed829f046239c42a58ef9029e3b6c6ed429fa36e1ed43ed854b0136377c73a81c799ba3b6a0d2c09b1c3206949758d46834b08c46e890550f5e1ec441d884108c614f48d1841b033a020a058c0b11c2a152c0a087cf191e052ca4240d781ae069205cc41b09023d0c02f847d271902c670a88bb0172376c23285f32952152c0188c331f1e0b94315829f1a9647f43da87db0836152c04d84811db6053c7408e71016231d477c8eff0f4d)) (q (ReplayFast.packedGroup 6 0x1643d6841b08f610542c3911f1fd603d41f982910066119c089810300ea078401c92190f62210434c811523f213b42a2848d0c4e04f43cb8df8836301840f0809527120184148809501f600cc3d6841b0226016488f81030fea06be1008df68227018402c911f00ea078401c81130fea38c423d8feb07e6045434f841523f213b4101868f1c660646324813d9e122f7c3c640fb80c2078404a80b12712018402c80050866447c0818ddb000a06c43cb40bd800a390204ac25300c2078404a87ad0406020c20d809b00c205442a290f700863c5488f8de502064f22058c0051c2902560e080058902001400b809501620c9c2319350812b00142408017012a38ba058c0fb012a120409e8004812b0184058920b017a03ec04a8d8c8163020c0d981ae812b1204002801703220c9c03080b120b2072c04a8191043207ec0a08efc812b064424080610162001404a8467002e0da43ea85971b81064603080b100b210b40028feb09a611ec07d8481012a005c06ad4631c0502c604a848105c6001204ac0d5000a0644030847b1f8e161c02c842d00ea3fac24080fb012a005c01d911f20b203d486b84d723c213cc05880f70e0e0efc1374191835e4dcc0c841af813603ec72441918902018407d8095000a005c01d8083085a016423d8feb00ea3f1c2c38191223e416407a90d709ae478427980b101ee1c9c1df9320832301840418059085a080c88f905900b210b47bb81db0f4605340c88a0681f71204002801700c2406407d8daf00c206bc02c842d000a3fac269847b28c6001407d82e0835f0014240801701f606ba0ebc727218503ee0308005090209dc0f681d7041a078480c8c391b0a080c04d80fb1b4618d421683f327ce08bc6d941d783da018424082770486001400b806708ce07841068227085a01641f98feb00ea4f9c0ed857b09e61684101822f09da08dc0a0854b0b86499c5af8b1f0dfe075a11bce3323be15249338b61052e14e2117c0610c92163ca2b422783da01840f0809b08ce168410180830b8603ec313820d19a23a5ca2b8573042e3794018940083db018480c8481000a005c93282e901ab1204030800501aa005c21680591fd611ec93284d3046e518c705407389b601ca06ac09b047a398a039c8b10229001604d846300c2089c03980d52032001472582550cc207b2113c09b000a01cc03080d52032020c7258e99036718e410480fa800b026c03980d500c240640d984650cc2020c246883f0d5a001405f41eda46e093206ac0d5082201820d9c6331c910356039808301aa01cc14340d581aa18ac03981ae82d306cc98040d580e6026c06a812d88ca152c246883f0f761ab40008c1081ab07b46d2407380c201cc096822680e701cc096806080e70354039806102d23964193920b17e236d40d3c83f02a21faa0b4c0d502d212041554169834e035603981691c62018480c90c7028201642168db522b612d49ac844301aa104a0b4c061218e05a4113c0731c5d05a603090c700c240640398daf0282152c0308059085a447c08180b902a21f22039c16900e638c41018141260203ec3d787b50fda0c6c6d840738a7a080c03941ed840603ea039c06100e6158484581db80b210b483940fba6021ec4420854b091a10fc07d41a789020a6a0b4d20b00c103ee030803b2602050491840bd8c7209e2030c53d08c602f403080fb034e48d20aec06913d503ee04d80fb1aa6026c07d8e930902005c04d80fb1d2a057481e841b045d057607d80bd00c2026c24080171cea1194319824302ba182c31f40fb82d203ec0ed942d017a018424080171a0e078c6a7416983b6358a07dc1db1ac6120400b80bd00c205a42408017017a01846a780fb03d9076e0ed8227017a01846d78467064e0b649d241dba85a076a11dc2190579089e0ed80bd00c2089c240824323d208ec19380f70e6a0904004423b84864f4420d8ea700564f520b4c24302d1089e05e80610486076c240801702d1076e05e80610486076c11d8e391b3608641138fd48477120405e80610486076c00b823b16e22364123846521d1091e1218b711b3a011492e802b07c5076e05e81db1d0107b62328633063e098a0edc0bd0902005c74181db017a01841178465083607b463a422f817a08bc03041ed8afe00ac57541db8902005c05e824700c102f60ed82a10c7207b423380bd00661ab469742a1854202f46b141ed854202f424081ed03b7026c05e830903b61204150831c864f090c24086270c7600220f6c24303d90a8605e809b0542354a18fc41b18b631d2172c21f1a050a862408017017a35940ed80ef8a7a03bc93840bd817a07ec017842327b508be232826283b7018405e830905ca076c1178d2f008e106c231803307b2050490986ad0f5e1ed415087ed063e11ec9ad879f0b42342a18fcd6906363432117c0bd1a5e0184117921283b70c7c2408d2f002e118c019821124261ab43d7862703b603fc68641db83b6342218fc31f083634bc24080170a7a359490987af250e134c01983d908ca1ab4192c83b06510c7e1ec831f27b2484a18fc481002e34cc9e291a2863b355463287ac854318ac15042e5861202f403083e906560b9418e8d2f0286152c24080171ac6080c36742e5813608c418f8d271a820b94909431f863e050c11883e90902005c1938324863f) (q (ReplayFast.packedGroup 6 0x106c32b4021853a376c010829d008a2f3c70a429d853a37d414e802110ce38ba1b4c41f1d250a76a2a8021005e011423881eb1b7d0646104829c804306446a581911ac6064401083691a320df46954369809e11b4019836903d634421b4c46d20f90d060a282d083230644740802103220d0470a81e908760da471e92dd070239da1b4c04f1a1e2f3c6e34341804206441a08ddd1ce6013c5e78e16868300840c8834103d2192c21d8eb3094636ec70d853b23c6080c77a43419ce252a4110419180420d040c8836906de37921b9c47102a21504585919086df0dbc3328dcc86d336fc0468047083610846f3921302823acc3da83731bd506461a0802103220da41ae419180420d041b481531d2610ec0c883818c8e4aba0c8cfad0f6a1fb409d819125ba3a5a0c8c1911cad0df625e915a86d30234023841b27e638bc32584a30a76080c913434184c2008407681530171064625e916e822b1b5428840d586ea03d2054c15119e5008605480d51ac6008469d40d5822a02a406a8e811d1e134c218802108f6518c6fd40d5822a02a40c880d50066086495f87af0f7646441b440d59d1e134c218847b01a906460108e8f09a611ec218945528c636da08ac0a901de11ec219811503b608041a0822a822b045411e823726b6332a08ac0f5068203b2054c0a91f2a352c0548f951a3a3e5425e915b1a5d02a60778243117611ec01c805903c202a421991f90d3e038c08a83f325ca447c26984db09da0644098837d28f209821bed46303b50dee00b847708b60c242d4837798360dec15d43758c4e18dc03f43738fda5202128c5a104a10dbe6878dca86d338bc0108e0086c711c40f78d2486bf024c3d7435d9c5e387c6878e0086b7005c22d83090b520c941b585e686a3005c23b83090b520d44109832a86a3306c1bd91cc865b11c40da8d56812711c418487bb1076024c29b82170e3e0cb21a6c5a9002e11dc184924508b61adc1088eb9015a0cac3549184869716a400b84770612491411491dc8693092c51b4347896a158a1a1c47526b50cee0a0833a868308640a88471012641bc3de415b829600dca0f815b208d0cf65168a2504ae28a219dcf3701110ce60a7839e85cb34941728d28855b42fc0f6420582820e9410282ad26021edc3da87f70fb61a5219bc1cb1171087607f821d03f609aa162c47304465044101800300020b1219ac2232822080c001933926010cce09d829a8663144c28a92cd23790cbe82f90228013189c7b380088133451c04c40238a82008a0e1c14b03850b7623982dc8013090c00440ad88aa02b2196c2b92315015e161805686570af48e74329857a440a193c513243d03360668016864b2bbc00b431f857a146a18ec66f002d0c6e94b801686233b4c00b43098c86005a174c50f0e250b8e223849a85c3088c13542d99f76450a15ec45b002d0ae623b8016800b00142d242ab800a2f12150c005178d0a6e002913e852300147514287800a3a7a13ec0051ccd09e60028cc684ef0014715426f800a3392131c005198509860028dec84ab00146734253800a31f2126c0051d39091e0028d5c84830014746423d800a38a211bc0051bdd08be0028e4e8457001471f4227800a3522100c0051cf507b60028e6e83d3001473c41db800a384a0eac0051bb107060028c4e836700146f841af800a346a0d3c0051b7904f60028c4a825b00146e44113800a39f2080c0051d4903fe0028dfe81f7001471640f5800a3932077c0051ab503b60028e268187001475040bd800a378a05cc0051d1502c60028cc8813700147484095800a34b2041c0051b0501d60028da880c30014617402387b2484c19287ae800b008c2408075002e001403080831d0636c40298e3101363a5423e8033236a1ed43f6843325d232343ce8df6810703bc03a8481002e0184041809500a6406404d8e49086611f4974879d04c102560418023000a01846c68bf90186106c6d1802300c214f402c803307b211946c291b528f21ab43d78d75064a134c1ea879c8107018404190190179020e07a802380c2020c3ea80610902020c02c8433223e040c04a802300ea005c0d740958902008c04a4083813603ec011c0b10046020c00281e91c81008e03a820f00c20784046848101da011c20d80b927123c5400e92d71846008a05cc0ed010614e48fd80b90f5d03b603a820f00c20784041809b000a050407681d51ce23a149c4864f1bb600c407f40ed88ce088c420883f0f621eec757808481630f6404180ed0259020e030808300b210cc88f81170162295c6df40fb89020ae403a4095820201d609e811300ea0c9c0d38bf080eb01d472980610902025443e80751b5e0254030848110fa011c20d81e101f601d494980592712447c1158df48363052c18840db829602ac9ce80da827b0254030848110fa01d46d740fb812a0184240887d01f6011c03a92950faa295c6fa411380ea38ba07dc0751c05025603a80051d0101d607d809500c2120443e807502260164219911f022e4fcc6ba411381360254030848110fa01d46d140fb80c20254240887d00ea361204ac0b1012a18e49f280b1012a082498040f5800a366204ac00500c2120404a901904f902560028d9900eb119c0f78061012a016403a8e0108661f5488f822b1b9501d6030809501f607840d8938900c2) (ReplayFast.packedGroup 6 0xac04287b50fda148425a8b1d050638ba047c4771a22023c158922881c7008422c84770c96126c29d934f012600ac04287b50fda021c29040939a2234d4018815e809b002c01084350042192c23b915b009a12d43d79027005246d2047cd3118022ffc2d48228810f12d4039c041204d01363dd883b06ba512201fc03b06f641dc1a5400b81da002c00b8021007e132c0cc8541048e05bc3e7827c807f00840059079088e132c7d08439022e00fc04680ab0b62056406f827d0272064c78a804322320ec43de400b81da002c00b804d035e00ac7f487bd0f620a84043404d82a211c409d908501dd002e02681a70042051400b823d006231ec1298439007647f43db87af0f6a22143f6948101f6024c028847b01c6002c13e820b0e020b54a0c8627089201fc0eb80728017038c26d802108720fcc3dd8017047a11c463d825300760aac2d0819705a2500407f800b042e01cc784808f061e1c9c19c4093802e08f423883db05a10136199801701ce013411b815304810136049804c81cf008401d843922b612d41fb844328ca038a026d15b0a82054423880bd04f2098c01891fd179e12fc25c90950f5e002c02686f7107650f453d859d01d5024e0a88017009e03e45e782a0808f080c0ca40258f8a0d12010c025008e0084049842f08f6518470a409383b606947f493a90f7900860498047004a11ec01080b5044e34a42178151028215048ad946326b61f5c42b817302e2035e7f082e70d2e042a023c093004a011c21780e701ae11ec18881b508e2056c0fd821904d506d669e8d311102305206bc025008e039c21780d708e20c4402281b481af009402382430caa039c21780330126035c698806f063a0ca469a853b0a2a144c02a834d1a4d039e07381ed06be01148bb921283db011c04980e706c6009406bc42f01ad039e023864b004a11ec01983d90042039c23881ed1c16052416840e7804a11ec023864b01cd011e1b78093011a088420d804701ea2dac3d780ed1ea203ba110c0ed01ae0092100ca0b1e76287a06bc47b1102484a049c0250faa0082012c0931ce2024c01283091d02035c687864b1c81035e0f48093804a0c2431380930402191c749803301ae3a5a100c0b90127009404986270612192c32386651ca6395c01980d78df20942049c46d0719009606b8e710126035c012801708ee16a4188841b21da1ebc06dce15236e352a06bc0db004a0044049801708ee116c01083110636157c20d850309ea058c07380d682c7005c22d85a906a20c942f3835b2755035e6958c7701ae3822073c3d901cd036e01280db08360c4206dc01708ee16a41c34093804a005c23b85a9011a10ec9bb809305961a143ae4093804a005c21d847726ee507401080db02c638f47088e7702820ebc0494163802e10ec18e853b08b611dc9bb8021022e00dca0e85a9011a058c70d900b08ae0e9c70380ad0dfa0a720b1c6e5002e11dc21d9377283a00846fd8e570282402c1d3809281b7005c21d847726ee50741ec80db02c630543d7820103f638944a0900b1c11080600b847706e5058e00b847708764ddc33280db87b2036c6fe80e786e620ba06dc033009e11b40f58e00804b039c738802501ce036c0b18d4d00561182012c02501ce390206dc0e7004a036c70b8e730dca390a06dc02501b610ec0738163255e0e2a0b1c20101ce082470a814102c5080601280e71bf6050411041b580660c520adcd3d036a380a073c021004a036c1008e93040202340ad80e686e720ec3dd943d06bb16641b940e79c3e398c0738e48862b07ac71742018066102c1ae415b88ee0b8a06dc0250172093468780f4804b008406d802502b60df41008acd070a1ebc3dd918102a23852100c47703da00820adc477011a0f640238201071e0e64101815b24be166418a439986d235521c7c41f1ac634bc6a1820b1ac1080623b81ed811a0b8a0add25f0f5e1eec41d83731c3d00960468f43004a011c0ed81b5044d036e01080db22a209f40a4815b03b608040f6820b02c5056e0a48025011a00cc02392950416022c1c687b5279e014206dc021022e00dc046815b071e036c0ed4395896a33a21c7c025011a0f640198047252a0e34028814105a10e36019804f03d603b21c5ce111c7a4b7473b43859faa2a64044437d9c2206646a34025811a11b4012436f802e09320adc43b02b50b8e055803d02960a9464787cf0386089427c82e286bf01145eb8e00868b0f6441e429d802e11dc2d48309248a116c055851506be0dbc09c81f70a4621744088345052a037c266908d053a0e5a1b7c309064a3d241954093863a14ec0a8809320590d7e28a80ab26d643f41cb8717053b15642f34021853a376c14e8e1510ce0a74010801708ee0d7c68b941d08764ddc6dd94a91bc20c741b78dc686bf0a74010837d1a5205441af91fc86fb0a74010801708763854010831d070a47f21b7c37d0fae02a214ec29d06de11c40da8dbe87132bcc7f04331841e0cc21c3cae521da07dc40e86e706490a7614e8021070e0e221afc54106bd0e26688854102a20d7c90943878042005c21d831d1b7e484c1c2c7af06fb14ec0a8809286df00849eb801708b60c242d4831d0a7612f482e91fd028a158435e87b4853b008400b829d0622106c21d842f22e234aa14ec021002e11dc18485a90622))))) (q (q (q (ReplayFast.packedGroup 6 0x8160008d7e83f300046ba41ef800235e20f6c0011b2507ae0008d908107000404141e38002367a0f0c0011b39076e0008d8a83af00046d141d5800236020e1c0011b6106d60008d08835f00046cc41a58002309a030c00100c106660008c34832b000461e4193800230ea0c1c0011849044e0c98075032a044a0bfc70106ad044e03a901901ea064c074827d022605fc019818303f6022c3e7817082ff07ec2d381db1a0211bc3db87af0f3e1e649d14113832603a413e82771a021ed43f68193022609dc3e78c8d036503a603a806700a607e40cc827704aa09bc08983a50286340401987b50fb61fb42a0818b191a05d47fa84bb0366040c074814f0f3a02ac8fb817f254e17f4157419983320c5c0ed41998436169c03a80530a8200e468087af040a4d8421980b8832f4e6c3d78d00832b005c43e81e8832742d403a901901ea03b41268209028202243db88851f42158476c8075203242d407a8375049905c60a2829a82df150411e4169849a02e4a23828680eb000403a415fa73606ca05ec237017a005c03681b281b3006c00980d882b300046d941538002166ca23879f07b23652005c209001505460008dae827700046c2412d8002363207fc45b1edd03ee1ec90f281f30b648b740958a822972048c7350c521534153405990ae21fc8a18b0f1645013e22c946e804b18c46494021883e0fba005c0891d9248b2004cf3519e50006012800b00420a1c027800903c200840a9805908664e2488f829b034e040c0ac80012241013e02784730042054c05e8051022e0242027c02102a6013c0a08095066a45ac11b87bd08221ec48fd81d4812b045c23980210123088c2d3816903fe323c13e404f809e11cc0108153034e045c1118c8f04fa05240ff90bd0121008621d800b02a6025401087d508ea3a3ca328dc28043025400581531bee0254010843b00163ddc0218e831d2a38c401983bc812b008407c800902b6054c04a81b51b7e1f5470f40f98012056c0a9804f012a03e48a88dbe81f311cc0a89119260e0aa204ace851c6600cc0ac402182a64fa40b78dbe8013008402c84331eee0022010c0950013008400440b3852602cc1cb824480430fa401081531bee087c6e54095801203e410f81fb0cca02540cb40f9a01600241f480211c7603e470281ff012903e671d8c230011035e101822e812b497c3d787bb07d200846b091910432392a046ce15075e3a12004c1530016023404a80d703b6069c0fd827720f2318c21c811708ba010c0408009066d035e04a808d0016054c06b81b303aa14ac3de87b122b64c0425a8209216a08da06bc095011a0ecc0a087d5055902560468153025a0ecc115408d8016019c0a980f9012a054404693e91c8a05048ad854102b204ec00087d710ae4b8489080d702e503e607c815f27d2078c0ca40f983f6009407c800b02a6456c98084b50f5e158c09d8dde81f303ec9f4843b001607ec0a08151011203e43d783431ce903ee29592fb0f7902566db93e91bf502360a9816f1b8d011622087ac804b03fc1628095004a00ac02280ff08e60c52012c0fb15ee023404a802501fd057e0a98dbe811b025407f847305c2025401580ff02be03ec0a9808d0272064c6ed80ab007a0a9464787cf044a05c20c9c1ff012a0664703415fa35a021207dc095005603fc07d827d0292021416e87ae81f702540cc80ff08e6087404a819901fe17cc0a9815f029e064c07d87210a7e069c2a987a10e562aaa0c9c0ff02a6069c823844708aa0b1435b823c82bf025407f84731d621f0443282a901f61ef43d88fd50332094c15580250c9e09240ed40fb833203ea04ac15f01fe0b14123822302a606bc04a91910f7a1ec47bd9213044d057e0af803301fe05640af83e901fe0234172808d034a34c40c98d2b00de34d429f84750386057c019865100aa0b8c69341c382be00cc07f815302b234420dac72108e605442a381590a6e00048be415f82be4fa46a541a5858a03fa0c9c19306fe03fa0c9d16b01fd057e0a98d1c804b11cc2d38025214d03fe07f800b02bd05c60e184f916d9057e0228471005607ac718415382be054c217800b02e211d4018882c82e305c40c98e3082e3057c0b88af71c2905c671883e902be116c0a9821f1c0219440b88070832f002c7114195804238620b8c53b28f238520a9c00b02a638c40b883db209247f20c9c2c51c5d05c60a991fd0f5e002c16e8e2282b710ec759415382b6054a0acc159236905be9ce856282a7002c9f9815f02a639d48ad83470659057e005828701da056e7d681598f5e04ee3dd82232321042e020832f0986409a07fc00b1ac903ae21a902281cf0a44036824081c70c8c13b4093843618b444287f70f323b9412d8ee70ac22da2047c1fb005611bc87492bf001e4312026ca1d06d62ada01fd01723fa04b2005c02100164fa429c808f0042002c23b828527d210d422c803f0622127429d8e2f012600ac8ef9094807f023c010800b009a0a149f491dd0ac600fc2b084b501c638dca3b8dc081c7038c6e28db703f6220a071c471245214fc0f78e568153041c1d79002811f0134010800b050a10d423b84710332456c25a8563204e00a40f591b5009e1ebc3da935b0fb634e40548d58809b0134005802108b210d423b864b093614ec1218065269e0a149f480e3011e) (ReplayFast.packedGroup 6 0x1c68db8082809f049c0968075009e1ebc2378153010e078c2a88653022601c2043c7b50fda0924a40404f8f6a1fb43d7944727d2021c10e804f044e404c1104087886a1ebc3da87ed288e021c0a2937903aa013c13541278b3611bc09383448297054403a800f0386052c0eb846b024f1ee4093414b829610a423a808f26ee04b20a5c1af07b202fc3d78127a36e04ea077c45d042615e485a909b0bdd003e0da820d1a5e05040b080890f6a1fb4007814b024d011623c809d094a44b4119829a801f08340558195008a3284070828d001d011601e820c801f06540778479041a003c022815702aa02ac896805d094a00f4284404581560274050934b0026016c147839319421022007c045001e30743df8c050b42303c9b087af1a0234ba106c0ef041a352c22c8195086a01041fb420d9a3a0584697881721a5049e0a0800f024e3f820cbc46f0f49065669784b50329024e1528092832b062c0b0c045001e080c3704045801e01146b1405982c24d9a022c1b501de01649758d6508de01149b38d4b04f20f6416881411a5d01160da80ef00b24bac6b2865302c2359c0228d4a82c347a422c824f08520654462405980b206d40778479182e359460c8d530c9608c46978adf041a16846718d4280b305846a980ef086a03bc22c81b51dd201643298d6682c303bc6a587ad0882106c7598d6681cb0f1c16f40ad8b5a0a9a007cd2f01ae065c10780ad15ee352c69d821303ee116c0a08d01001e03943d781611a8a193403780fd083638846ab86f50ac230b49b0400f9a021edc3cc87af1dce003c05f41979a5e035c15580ad1a76116c117841b032e05040fd8d0101fa062c3d786f5096a42d42178d4b1aae44249b085612609065e69780d7032e2bdc6a54197855634ec0cb8d2e845f34bc06b82ab015a34ec1568161a07a352c69780d7045e05040fd8d0108f2150495187b5096a4dec3ed87ed282e00f46b58693219a05840818ce8855b34bc81e81811a950aae69780d708b6194415582ad1a960abc7748181045d0abe15582ad1a960f6469780d70ca2106c21782af0dea0ac40a090f2856334bc06b845b1aae050401985411fc2208c42b859926c10abe69781411a5e035c32885e90ac2106c15691091a950ab66978af701ad0aae69780ad01ad06160fd818481cb34bc69d82ad01c90aa642f81411fc903960568d651a7602b415480e508b60aac390810d15124c0c51142ab9a5e12442a382ae81cb0aac0728d6a855f29fc9818a1685570aac6b342ad875e359a155c6311ac90aa60568d3b0552359c6978d65075e18c454142a984260f42056c1b5063e0ae42d4830908b621347e8855f06ee0c942f3821301590a9e23c84568197032c0ab839301410a862a8856c84f300cc0158d4a84531a843894199803e202a0cad2b5282a138458e41938a7e0c2a09fc721027d060e1048541260223a40c7413f95562a5c24c8ab8826711e491c4059a88e016207ed30100cb3bcc7f04025a04a305200fc01f004a03f415e80650876320467692dd070233ea032c01f004a019407e82bd05960afc12181e70cee1a142be8cb7190207ec2a09227026503f601280fd087610bc20d8065196e00cc09f87b3257d04fe16582bf0486079c16482cd10421a942b08fb5190233348d281339582315207ec01f005a3b42032c01f005a116421a8ed0804b007c34282cb00ca326c32a8229046247a42c98c9b003e019432a8229046200b434182c920861874224855f0e5d007e45d82cb04860b2411c802d003e066496d82cb057e090c0f384790d0a19dc1468f6f08b6116404f857d24fd007e16486830e6600b415f855101fa064c0c181950e42007c114806504860ebc1e9802481fb19f416486830e6603f42a88cfa81fb04cc45d8c8b01fa31c2099c8910aa214ec01682c9057e0a3412183af07a6009465e8133027e12f46308839183e00bc801805502060374657413f997a0ebc0168ba1027e2e7a099ccbd0a7600b427b81d30dea04ca10dc45928e507fe0839002803f00b432a801f075e09e2045c435035d000620d84350001000e00184790a8204ea001c0030a82020a001c0030a7e11fc23e81ff05d9014604782868007022c358807508fa01441ed82b908be150413b81fb0436169c05f87ef0f5e000c95f40518a820142141c41f219d07fe2a080e2811714fc061828301de01d423e82b9089e110c35b827d005607fc0a4808b053b1ebc14391ef0171033e0678b530e922d9214dc0970eda047c0df802685270e6c15d41619a8a03f469f40ad8abe05842c980ac8507406403a42798c622ec2137c6ab05d103760a580dc84d7520410c42638daa4982124c1410409044e22c81ae81d3217c19f40d781de01d480c80e901ae044c25a818a81d303bc074827d0822402c1234143896a4de206bc1fb01ad03a607480ee81631efc05840e98286044c2658075203203d40748074828707fc18c8143029a091c03a90190632104445940e983d221f400b80e8848f09849f981e8848b1924118847f20a602848dd805b02ae09fa120c63704a105de2d983748193082404487b70f3245cc0bb88851db23bf42b080c8800300045fc422f80023432115c0011b0d08a60008c28844f00046bd4223800235da110c0011ad9087e0008d6e843b00046b9421980023622105c0011af9)) (q (ReplayFast.packedGroup 6 0x149a067c139248214e2048c85d110a172a044c00108f200d40458057003e0b6c02c8091010e0222048c0010116016c00e8479006a015c40a801f05b619c438986bf0e5e024413681288123000402c805b00ca11e401a8057003e022c16d80df093202249f48497094a004c81383f9096a15846428cf719fe14e407c4075800211e402b826d009240242524065800201d4313808b00b60194398856d00b2007c23c8035003a015c04482db012228248f4857f23ea085c133826d0cea19fc389941501f60f6409380cf032e3aaa067c6f9019d049e0f9926481f73a145888e148123000402c856d00b6019480c800f01f60244089d43f083e110474a40fb800201642b6805b00ca033600090190f5a024606d8e7123663a0a044c0012032003c3df8cb9291e334203ac0010ada0164251841b00ea1eb465c408382da283a03ac00100b60194251841b0ada016400e8083281e1eb403a8e8501223a0a041c00108f200d4045805701990196000864b25d6020a02dc001003e11e401a801d0116015c329855100b603ec072405b8ce219e4a09838323e10166000801f08f200d400e808b00ae406400780591d66194c2a882a119e2106c16d826300ea1bd48db814100c90166000801d0116406400780890c4e192c754873100b21654749853f1d4e11bc3908e2f00b646dc3d78ab310760ada02cc001003a192c7539019001e016471788a11d010226000801f08f200740458057011208fc217930900ee47a497584eb0a764ca475480012032003c01583b500aa0f0c7344089803a022c08980df000214ec0439019001e04cc7548e811d2638bc753836908de46dc044805a822700740458ea901063a9c39881928107000423c84a10892022c02b82310c42511404140fb8002154423c86530942112400f80350116015c11892451e1209fa072c2db1e121b5485940df800211e402b864b25d608c4050935f0b2619fc2d7937e810f000423c821a80b704fc75340358002016c0aa809c803b000423c845b0ca20074043821126ee3bbc02b9019003e213427484f5086a0c9c06f8035058e0f0c1798eb917de15ac091812b06d900d60008035001d037e000847900ae194422d884d1dde4ddc21a84f5003e00740439019001e121c01ad12d190a1f3c6688c59006a32e2056c00108b6145405640cb9c663aac07d8e84818f38cc9d38e84810f0004777847926ee14042a8865108b6022c04382c70ce219e41e7871701c9021e000820f1dde11e49bb84e909ea0c9c00f801d02aa194422d808b00ae0cc40ec82a7050216b402492cd03410076000808b08f2116c04e801b003a032c097813708aa1454000847902720274009801b26ee106c777865108b613d421a85510a0614040a680df159647ac2f685e7010e07dc2b080c6803b000423c809d00b6022c3288057003a0336910801f05b5024e28083b4803b000423c808b0ca2027402d809304220334050811319fe000435f847908b6043400e8013076a0d3c65f819e8227000435f84790116116c328809d00b6024c108801b0142203c872826901cb021c67f40938ffa077438783c703fa0762045c00108f208b40ab80a0811317d43d74083800208c4325861e80eb0ad470a407193f627d412b89ec809f00040d38237000e06ca005c00b1c6100ce45a93b10d7100060388159022601d49f481af0066020c0a8845b009e070c18485a90112000429d813b0282425402a86f5262607b2044c13b025a0224007811300ea4fa40d7807102b2020c0a8804f03861e0c0f6853f0612116c01983af01d2400c25a884d0206058a044c11300ea4fa40d7812d00e205643c181ed006600dc08b813b072a03a2027c07102b204ec02782990259013e03a85f3009e4544089408380e2056437c811300ea4fa40d78033055204ea038c07100ea15440a8831b0c9a51b4027400180ea090c0a88001063901c603a855102264fa400f80710486056c329800f009e04ec0008083028246dc3da87ed257a3f840f686f501c901c603a808b0876044c01b855127d2049c10281db0282082404487b7110a01c40f08ee3012607aa038c07508ee191c0384127806601d4045843b0226045c09d812d236a08243db87f707024abc0408627039608ec12d408b80ea154408993e9001e013c13c864707024c2420d808b027604b40eb8141236a082488493870f6e1ecc45a8561096a20443d581cb0d72040c93c8295054a05fc0f64113824e044c0d74127829601d4093804f061a075410e8075009e050c2b1414b82a6049e0a584b5032201d421a8075024e4d3c1059379043d049e03a8459001e049c015853b01d248a4110419180ea10d414284b50322089c9bc8218832314fc0c89229207a088a0c8d2dd032208820a9c1530295058629d80030939054e25a815302c20f6c2a08195245207ba0cac33f10ae15049de92290445058623483db044208ac018834082a701d422c843502a615e41fc41538076013a0a5c075086a01ca093c07508ee1272089c13b27e607e2043c2bb03a5020e0eb87f3035d01c6089849a80c30f74015806b0f2205b425492a2809f070c0a5859b001e00ac237804f202e08243168fc30f6e1ebc3dc86ff0dee22144469153068a171c30383df07ba158441a806101d60692027c00f0386052c093804f00e206bc8fe93e903f1) (q (ReplayFast.packedGroup 6 0x5ec05340f7a36e1ed43f687af07124d8206ad2692652027205ec0b90506028a05cc0bd000e02c2024c3090655011e02380b90092011c00681e901ea03dc39a815100fe184c215812a817303541264085854a0dc2023c047017200f400b8c9d0201012605c804781da035c01583ff008e01247bd91b502d21eba024c04701da035c01581e9236a1ebc9cd8286808f03b400b83db008e0932022c00d03d1001e22c8041086a0fdc25a80850092019400740018002001c0224159800e05da0abc25f00010556003876d0001054e504800081ff03fc0004151800e0bb201fc007007d035600380d481ef001c07b407f800e01fa0a5c0070bed050e11f8000827f001c578413b8fa20002099c007095d04c60038e56825f001ca06412da7ee0002079c0f3000104ae63a800082533eac0004127a2f6000208dc1790001044e8a480008217001c9e88000801b0004003800c8203001c63c800081f744b400040f99df2000207ad1e9000103be003930281d73f4400040e99132000204fc09f0001039e0ab800081cb001c635405d80ba0002071c47f0001037e0038e5281bb001c15940db800e372a068c0071889033e0038238819b08d40004097812e0002065c00707a102fe00383d2817b001c72040b1800e03d2052c0070429028e0038e488143001c0f3405380a6000204ec0a10001026e04e800081231294000408b88fa0002044c4790001017e02f8000810f27d453e80691465012621b8048810b001c7008af7000207ec043862705424fa407585610a7238cc5898e2e8107001c7004075800e36dc0478dc280e7000400394310f861db2036c00100ba06e42524059800e0b0c16783d280ab00040d1829301410126000803b00a611642b1920f09f201ea00eca17010627aa003c007003a030c000801d000e01240989019001e00ac02a827c80af22a400040498002012400e80172032003c003805701da0ccc061802b010a1ed43f694810499015e00080570092007400b9019035207a47a187ad00e5015e00092eb0091013e00084f52845012600e80070262012437a801d01da000480c811b001d012602c80010092007400381312032003c8db80650f5e12d43e7806d00ae090c45d804f02be01d2036c0012032003c8db87b50fb6071a024c001003a001c0988057048622ec80c800f01c601b403291b70282046c25a87b50dea1be43e787ed009202f41dc807581de07a2036c001000e0074036810080af015c000406d80da026a032c02b01d1016e4f589f902d627d2003c001000e193c324801d011201ca003c01d00b607a4003824d00020f6400e9019001e005c02c91b70f5e02fc1434059803a03b2003c05b0002007412188bb00b2001c0aa815703b2000480c800f003a07a401785b301da091c0a0854103622b8413e4007800207a480c80ed0f5a001c7a1828704623be2023c469008d016e000806500ea007402d407580020074048808b08fa017c21592e9051603b4000801d009e4064007802b0e6a0ccc7d687b70f5e1ed43cc883b0fda01d4148816f01d23f8423781ff097e06742d380bf014a085c0fa407580ea0002045c001003a022a048c001003a019402c82431176406400780910146038c14e91b68147000422e847d0856214c26b84e101460fd2048c001003a019402c845d048622ec048847d0856214c63a84db09ae06ac05190e307ea22a428a909902ae162c0724091850e000403680b88117038c03a804880cb193c324806500020074044c0ed00eb001c1434065803a0192039c01d04990196000829108de4064007823d009205bc8db885311521ebc269814f03c9016e02c82431176091202cc001016201b4068825480af02c403682548093039c000401d80020194024823f09c211e401a8057003e022c3df82db28b2000402d801d00922824975847900ae164433a867f0e2647a477f87bf00b201cca07829e80e7000423c803500ae007c04581f305b50126032805b00b2022c06f804900ea01cc06640758002016c03280890116037c024850109ee141418082f700ea0374065813900b24064007807301221be47f281131de6036a039c4f70a0201ca065c0012032003c29c80c79422057450240758112012417b80650a0a13dc02d8059003a503c38c8c4d053d01260328049092e1264313808900ea4fa429c8001058e019429d805b00b2007c23c803501160764020810b2046409c28a8561096a13e41538599018e2ff4a0740c78a4e3eec2e2407580020124045805b01be1cc4044805908f200d400e8091018e158403a81f30e320bba03ac2c700e9031e000804901120b1c23c80350116031c03ac27504e601d2063c05900b60244024808b01be1cc40638f3105dd031e02c805b01221be404580df0e62031c5d58bdd0e862f6a063c05b011200740f987188093000423c808b00ca016c06f8731011214ec02c8035003a021c02480910df2031c1da83c32869031e1da83c30e32077c2df86291d0625047354091800240640078e97291e3a12024c001010e488438c85610e624064007804903a63a5c742841f018d0126000808724421c64a0782c7003e07642b0873108f2015c02482fb012209940dd9009019e032c953803d0ab615f2048c0012442503c04384a504f6006c0fb80cf012212d47f180cb829a529c06540918122) (ReplayFast.packedGroup 6 0x22439a80f105de125402a40298e6a02a4014803786b2032a014c07908b61cd444a80a9011200a41b380f105de0c24086402980f2116c0448735015a015479782ee802b01e400080a901121cd400a81010052013428280fd006e128a026c00100f2022400a8735020200a4055804d02c6128c22d84f7156201e4000800f009e02a439a9327031a0492026c00100f2022400a8735020200a4054803701fa13dc44a8c4d000100de35085db052d00a639a8079000202a40448028802b01e400080a901121cd400a802980aa035422d81330e5e1e84052401580f2000405480890e6a005401480b7076a073c0e485db092e02ac137803d01c100a61b080ca802b01e4000800f0152007c0448735021e0bbc09d80cb00b202fc06d811100520c82007c179001d000600a80a901fe01e400f800701121cd4000804d0d82015406a8f2102661cbc0ca86810ce619fc3ba803701e212540c88497113900de22d8447000e0224077813f034a036c1ac82fb006e10bc24993b8806f031c01b857d0bf10136000801501521cd417780ef0a72280a014c06903622802000c015015203fc03c80890e6a1afc080804d019e04bc07e80dd0a0a140427b835306ca00040738127073e014c066804f017a021c1d7807501761cf454d932313fd000603c8089006a0d9400f80070e6a05fc16d805d00da02040438001009e0ebc014819b042601d405d873d155e2a6c54a83eb017102ee5398a0101762a72097c04d0e6a01e404486bf003e04ba067c04d0d7e01e400f80890e6a033c097c0d5026605fa067c0790d7e007c0ca8079011202a407f80350272013439a81010d7e005400f80cf00da063407d82db06e20e4c04e40cf809e01e439a80890202005407e85010a0a03fc09c804d0d7e021c1d780cf112a0dc2067c0790112007c187817f028a01d2026c53905ee0c0c18082c105861cd403c80890202005405480ff026a013407e85010102013c0928497025e0c242e78457019e048c04e412f8c4e0c04181808100f2013c39a80890202021c1d7802b1c5e477c128412582b60492026c2f70da60c0c18082c10e6a01e404481010d7e005405480ff003e001c02a80d50e5e116c33f857d032a49fc02780910c2e01342498087075e38bc01591df048101360278079000e1cd40b784a3009a0ebc20d9217025d04d639a83711e420372080c2fd0349005607f80a906aa0dac1b0807901121cd4080814d002a14e47e640158e6a01e40448101088e116c09a81b3000e0a2424b8495016e02f4114867f002a03cc1818066802b031c28580370036005404891f502a506ce03c801f0112014c050817901364bc403e414d80f202242878735015203fc1b081010126176c114836b0a7218f2049c079012605a207fc0a900f2022439a80cb029a03fc7a6871908b60404049c09302c505360a68735015206cc03c414d8e6a032c3d1814d01b906d607982ff00cd06ce044805508b602920b7c07901121cd453f80fd150e035430b8751150504960928a3d04ae2a1a0adc1250ea61ce454440ff9e9a03fc38c41358ce219e43894133873a033404e4101a63e212404e40fd81fa2a24543873b14fd03f607e8abf0eaa2aaa07ec73d0e922aa206eca23141e1cf45104037827204d2007c0fd006e003a05ec01f0d7e0c040cf8194815301e405e8a5501ba291c3a3873d0e921d0c5278a53149a29444458505093202a206ec0bd14aa01e40448735034a036c17d82fd0152294439f8741149e126452640bd80f2022439a805500f2022439a80bd149e125406e8a470202069417d80a881bb01e405e8a4f092e293422d875b0eaa037205ec07908b602f452387590ea60376528816f14a502f603c80890e6a04cc08081a505f62944054875709262932054c9ef145e2924034808080f31cd406e80790162056c0ae80bd015208f20adc0b102b64b7409e415b8df2065c29f8ef4811f023c0ad40a98a9a02a2026ca83009a1d5455240bf858e0b4c05f40b98172385c1208e1a83630c640d282fd06b20d844fe89f128a627fa0d7c19713dd06ae52689ef02da291a0d4c0071c29069e02e805323e61f0c179807a834b04ec05f40db8276036a0d1c1cb020648ca0cfc06d00f506761528032832f07ec10180de832b022402980a102f200e403e809a8327191c126419181ea184c0a9417f806a03ac16d417b86f2323c0be8110823b0b0c16080ce81430224029809e80fb01f4567800e80cf019c08e407b80ce0282007c07b001d01f603e800e8103020400741798876003a08bc439001d03f608b800e807700ec0074037806e003a01cc039001d014e029800e81ef050407b40c98272032204cd27f0131008e2378022811b050407e408b811a02e201fc047007d01de045807682ef07ec05c416f8ebe397a0b4c0890941058e044849e80f7014c03d407d80a601f20acc1590161057e023826082bb011c11b415b808e06ca09ec047034d04ae02381c08217011c09e41018722036e17c80be817b035c11e40a78f9e139c647404f8146017c0588089024e03d445d80a702a610bc05786130946013ca2c80b901064fcc06d40a7814602c4217810a8147028c05e8083009602e420f802f07b246dc0a087af0f661ed41389387221220a43d587ed096e12ec9fa86b905d6041423493611fc210142ab85b90dba)))) (q (q (ReplayFast.packedGroup 6 0x6aa006c001003a006400180b100fe189c00680d70072041c082815d041200cc0b6818b0ed62a9c99f8691005500ce00e83a10f1214ec01940398002000c00c80b1074a09f41d183ab13fa27fc34686cb1146202499589f306a606ba019c0010006006406b91b70f6a1fb43d780b1074a09f403f8627007a00341d183ab020e04140ae82090072062c7f0869700561b2c52888f5157a0d949de8a6f0e46120c97e402b803204ac085800301ae46dc3d987ab0f6e1fdc3d780b107460eac45188a510064a3c7ac81cd035a0184260401d8002006403f803d005600743be876b0eee00ca01ec019008e0ccc00140338002006400180b101ae0e8c1d588cd13d651fc5118a21020e228c0ae8f85007e063c8f3402b8006006406b80b1074a011c07980670daa0bd4100401d80060e8402d81670039006601980030032052c01e80010066000c00c814b054a04c40078007005646d43d987ab104201440218e8480a3000474b40438056009401086b9034641b201ec0a70285007e000842f1d2d006600380190c9a007c74080030c8e0604753401f803e085c0018033001e0064323804f074a189c2a883a1007a060c735403d801e082480b87b7007a1e6444285a103e2172406483070dea021200fc0030066003c00c864d009e15440038089003e027c07a804300a2000c01590170f661eac035824b012901467408cef19d60024749401f803e000c0b68033001e154452e819f0691007e081803307421b5400f82a30609007e36a8033001e0bcc0278033000605b42a880b5074a016200cc033001e20dc051855100321b54001854100ba00cc08c8003074a02d40288ac905e6007c562405d80060e9401980b502da01441798059954e007c53540198066003c00c807b00ba06dc1bc401f80022caa00cc033001e20dc05183a10aa2504c00f800300b21e3400c839b00a205ac0b6805f00de025c036807080df000c0b283a1067901b606281bf0221017e1d08adc80b300cc00788370146000c2a883a100a205b4957850700e1014651b8257154900661d0883701420064051404d81d202ba01cc6f70a4500ce0018033007201340288055a7e6315c62980091bc90146019808900be054c21780f5038a0e040aa404d809e001c2a880491bb63a040838209009a39c402b814f0a820cea026c04f000e15440248e811bb6469420d838103063a0a024c45b0c9a05a201cc033006f007c003855102f20654338867b09a20742019c033000600049f98df88067001c045402980023a12005c0510161000e07680071c2a002c014841b085e020c0fd90f90ac23e0425a8003242e497c3d987ab033a387a014c0830023000401b80111c620e04719401183f6497c3d783d9277a38ba005c1790112014c04d80a1003e00e4642807c8007020c07680030aa20012001c001000638ca002c0011c65000e1d080030052002c00281a9094638c420d81fb1f0212dc60a87af07b2454c20d81fb1f0243e434d80111906168a002c3a1000600a400584a3000a06a40fd841b21f215841928c150f661eac7c084b50b5203a403792171c3e00940e5803d0066046c0c387648017001c70a8e0b00520524024804d0e02002a026c0290092382c1ec802b113638d2024ce0b000a38bc0fd81491faa17cc3da87ed003e1c0406085251b7e12d4024841b083e04b470f844907e603a4088811500ed01260fd8fd50f6a1fb43db88110f5e43e402493091c3d0126414802508d21f9c9b081490e024e0406985248053189c32686471c1601240148e2e8093081c0038e171c323b8c44387b91fa900a601787df1c61001600086710cf21afc3608c91000a504c3c4864d0e35001600085511921000e0028003014a003c70580030292081c9ba40059c16000c103823d008a00ec380813d028e418c3db87b5110a1fb408b815905a9000e01481fb006e001409e90630f6a1fb402484430006489c29081e9096a00ec1fb404998f6094c029809b013e00e403e40378002116c0b1864d1c6500a60148179022e07a2014c1fb083619b40bc813c804b00949fa4009a36e1ecc4108065005612dc07b8020800301e402a802900260244004800103ee01e40448735032e116c0248037023a06941774029809a002400081f700f202240cb804900e601b40144055809a00040fb80790e6a02f444a81a0809b00040fb80790012022439a819708b601242bb803700ea0134009809102aa047402c87351ea6015203ac73500f200040cb845b006e00240fb8049011201b436b815500a6067c17c82ee809b01e40448009000207dc0cb804908b61cd402681552012225403a82f1034901d639a8079006e015600482ee809b01e40448001032e116c2b8857700ba0b5c0be80b3004d00a619281a702a900260008009002b07ec0274009800205dc03c8001003e00240fd80e50329002603c808900a6026c0a786f50a9a050400486030282007c3f68527097a003c06881948013050400491fa800302a403c87350002116c01b80150052176c0494029809a005639a80010152084c0654001805201e400080a9003e022439a801501de04ec0658059017e044406c817a802b00a400a800101521cd4026871906d600f40558224809b000400a8029009a13ec2838c4c806f022402a4029802a02a439a8895006e00a4993804d80f2) (q (ReplayFast.packedGroup 4 0x15448e4854108920194801804d096a040c08a4013801a0f64753801308de037c6778ceb1c5e30540a080650f5e1e7c08491088027002c001814309a6003423780df1c5e150460a900300461edc3d780690fee20ec0ab8a7a801b3a04003c00700170034005801303d2045c81e40138016011c006801701ae04f40588277006205c40c2400b801a005c005400d80060034076815f0a8207fa006c00102a2011402980e300fe00b404f809b0076035c08b825300f9000e00c80030162003400b80d7011e000c00c80d700ca006400684b5097a42d40f4400d800200640618001003200340718150801b000400c8151000200ac00680030032035c05883a504fa0114023801d006a019c17a82c7036a01fc313803d0026048c090811f032e006c1b58041004e027c93f856103263e9c0af40278742185c30780971f621bcc27684f9004e062404c401b8002000c00c80b1074a294479c8a428027006400180b1074a09f406b8047003a00d4015800d00ce0b1c1d0809d0136006c009819700663ec41b58a2702ca2932019c0010006006405883a504fa011403f802d09da13e4281832707f60fdc22381370626417a015c001003200d403f802d0d7e1b540a880eb022603ec094400d8002007400c800301620e9413e807f074200341b58777032e) (ReplayFast.packedGroup 3 0x43e43db80690009002e00085bd0119002600b8030800b1fdc00c4001801a00b40278013003e001460a81410f6a1f6c000800b00a200cc02b814f0005000600f800d002600ac00080090009007e00680230027004c01c400b803e002a007c00f001500e6024800a806f00dc00540118022002a01ac199032a002a019c161001500c6957800a805b116c0054003800605ca000c00119f100ae0008cfc800f001c7384029800605d2013c0071c29008e0038028803b000467f401b8006097200cc00304b1005e217800a80271544005400d802600347178cef19d60022009ce930002002c001819900263aa47178647085e))) (q (ReplayFast.packedGroup 2 0x4234936100c64aca002c0030146000480b87b50fda1f6c70f814100aa150495e80291cc6040c6474003809e000c00b8011004d000e00180010fb21ec480b4003802a0014000901702821edc3fb801b042e03e40a78541000500160a08627000a00240114005801600042a080290006053c07c8217202e) (q (ReplayFast.packedGroup 1 0xe00780018006028c00090170f5e001489c8006800b00bc00180a30002405c3d787b310420014012802120da073425b83d9005e012c0de841f1052) (ReplayFast.packedGroup 0 0x140008003006d0016000801d0069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34808 : (runProg 6 (evenMask 217) (s34808,get4 s34808 0) p34808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h46 h47 h52 h72 h77 h80 h82 h85 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),(R (R Z4750 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1773,(R Z5972 u80 80),Z1773,Z1773⟩,⟨Z2817,(R (R (R Z7430 u52 52) u80 80) u116 116),Z2817,Z2817⟩⟩,⟨⟨(R Z192 u72 72),Z3811,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1253 u72 72),(R (R Z4853 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2011,(R (R (R Z6334 u52 52) u80 80) u116 116),Z2011,Z2011⟩,⟨(R u121 Z2940 121),(R (R Z7763 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,⟨(R u91 Z1429 91),Z5163,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2266 108),Z6706,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u82 Z910 82),Z4527,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u27 Z1560 27),Z5586,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2615 u52 52),(R Z7073 u80 80),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1162 21),(R (R Z4766 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1825,Z6026,Z1825,Z1825⟩,⟨Z2856,(R Z7458 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3854,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1345,(R (R Z4883 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2061 u72 72),Z6489,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2973 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z647 77),Z4188,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1505,Z5327,Z1505,Z1505⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z6762,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,(R u47 Z3219 47)⟩,⟨⟨(R u82 Z931 82),Z4588,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1606,Z5724,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7137,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3341⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3690,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1200 u85 85),(R (R Z4799 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R Z6176 u80 80),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨Z2887,(R (R Z7648 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,⟨(R u91 Z1379 91),Z4910,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2141 u44 44),Z6568,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u46 (R u6 Z686 6) 46),Z4324,(R u46 (R u6 Z686 6) 46),(R u46 (R u6 Z686 6) 46)⟩,⟨Z1524,Z5431,Z1524,Z1524⟩,⟨(R u47 (R u46 Z2439 46) 47),Z6830,(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3270⟩,⟨⟨(R u91 Z977 91),Z4656,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1641,Z5808,Z1641,Z1641⟩,⟨Z2768,(R Z7199 u80 80),Z2768,Z2768⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1227 u8 8),(R (R Z4823 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1959 37),Z6226,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),Z7695,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z510,(R (R Z4008 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1397 27),Z5101,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2250 108),Z6618,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z783,Z4428,Z783,Z783⟩,⟨Z1541,Z5492,Z1541,Z1541⟩,⟨Z2541,Z6862,Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u82 Z1027 82),Z4716,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5868,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2797,Z7256,Z2797,Z2797⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u6 Z1111 6),(R (R Z4754 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2829,(R Z7435 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3820,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4858 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6340 u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),Z7768,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4096,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u21 Z1449 21),Z5177,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2270 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193⟩,⟨⟨(R u82 Z916 82),Z4540,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2633,(R Z7081 u80 80),Z2633,Z2633⟩,Z3313⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1180,(R (R Z4773 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1845,Z6130,Z1845,Z1845⟩,⟨Z2861,(R Z7465 u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R (R Z4887 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u57 Z2074 57),(R (R Z6519 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2977 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 Z657 77),Z4240,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1509,Z5338,Z1509,Z1509⟩,⟨(R u47 Z2388 47),(R Z6783 u80 80),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3252⟩,⟨⟨(R u82 Z935 82),Z4604,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1622,Z5737,Z1622,Z1622⟩,⟨(R u101 Z2729 101),(R (R Z7148 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1205,(R (R Z4803 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u101 Z1892 101),Z6198,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2894,(R (R Z7656 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨(R u91 Z1383 91),Z5039,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),Z6572,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z4360,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨(R u46 Z2449 46),Z6840,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3274⟩,⟨⟨Z985,Z4671,Z985,Z985⟩,⟨Z1650,Z5814,Z1650,Z1650⟩,⟨(R Z2777 u38 38),Z7230,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3415⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,⟨Z1232,(R (R Z4828 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u47 (R u37 Z1969 37) 47),(R Z6303 u80 80),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z2924 57),(R (R Z7727 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4023 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z5127,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2254 108),Z6625,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z790,Z4448,Z790,Z790⟩,⟨Z1545,Z5510,Z1545,Z1545⟩,⟨(R (R Z2564 u18 18) u52 52),Z6881,(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3297⟩,⟨⟨(R u21 Z1044 21),Z4732,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,⟨Z2801,Z7263,Z2801,Z2801⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3603,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1136,(R (R Z4758 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1812,Z5997,Z1812,Z1812⟩,⟨Z2837,(R Z7444 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3829,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4864 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2045,(R Z6348 u80 80),Z2045,Z2045⟩,⟨(R u57 Z2949 57),Z7775,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4116,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1477,Z5188,Z1477,Z1477⟩,⟨(R u108 Z2275 108),(R Z6749 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3202⟩,⟨⟨(R u82 Z922 82),Z4556,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1586 91),Z5677,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2642 u116 116),Z7118,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3658,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1184,(R (R Z4785 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1851,Z6138,Z1851,Z1851⟩,⟨Z2868,(R (R (R Z7484 u52 52) u80 80) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1363 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2106 121),Z6534,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4276,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1514,Z5385,Z1514,Z1514⟩,⟨(R u47 (R Z2403 u45 45) 47),(R Z6790 u80 80),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u27 Z945 27),Z4620,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1627,Z5749,Z1627,Z1627⟩,⟨(R u101 Z2740 101),(R (R Z7168 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3373⟩⟩,⟨⟨⟨Z113,Z3718,Z113,Z113⟩,⟨Z1212,(R (R Z4810 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z1898 101),Z6204,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2901,Z7665,Z2901,Z2901⟩⟩,⟨⟨Z498,(R (R Z3984 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1388 91),Z5086,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2168 u110 110),(R (R Z6588 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u47 Z733 47),Z4388,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1533,Z5457,Z1533,Z1533⟩,⟨(R u108 Z2478 108),Z6847,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3278⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z4684,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1656 u80 80),Z5848,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2784,Z7238,Z2784,Z2784⟩,Z3433⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3778,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1240,(R (R Z4836 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6310 u80 80),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2930 121),(R (R Z7737 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4035 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),(R (R Z6692 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z799 u8 8),Z4468,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,Z5529,Z1549,Z1549⟩,⟨(R u82 Z2574 82),Z7043,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3301⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4738 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1737 u38 38),Z5922,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2805,Z7270,Z2805,Z2805⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1151 21),(R (R Z4762 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1817,(R (R Z6016 u52 52) u116 116),Z1817,Z1817⟩,⟨Z2850,(R Z7451 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z346,Z3837,Z346,Z346⟩,⟨(R Z1329 u18 18),(R (R Z4869 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2054,(R (R Z6477 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u57 Z2953 57),Z7794,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4160,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨(R u46 Z2342 46),Z6755,(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u82 Z927 82),Z4572,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1596 91),Z5705,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,(R (R Z7133 u52 52) u116 116),Z2700,Z2700⟩,Z3326⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3666,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1196 u85 85),(R (R Z4795 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z1859 108),(R (R Z6156 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2875,Z7633,Z2875,Z2875⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨(R u27 Z1369 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 Z2124 46),(R (R Z6556 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨Z1518,Z5417,Z1518,Z1518⟩,⟨(R u47 (R Z2408 u45 45) 47),Z6820,(R u47 (R Z2408 u45 45) 47),(R u47 (R Z2408 u45 45) 47)⟩,Z3266⟩,⟨⟨(R u91 Z967 91),Z4640,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1631,Z5768,Z1631,Z1631⟩,⟨Z2758,(R Z7191 u80 80),Z2758,Z2758⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1222 u8 8),(R (R Z4815 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1932 101),(R (R Z6220 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2908 u116 116),Z7685,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z506,(R (R Z3995 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1392 91),Z5090,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2200 108),(R (R Z6613 u52 52) u116 116),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3105⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4408,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1537,Z5476,Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z6855,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3282⟩,⟨⟨(R u82 Z1016 82),Z4700,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5852,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2793,Z7249,Z2793,Z2793⟩,Z3470⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3786,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1249,(R (R Z4842 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z1988 101),(R Z6317 u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2935 121),(R (R Z7744 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4044 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5146,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),(R (R Z6697 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4500,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1553,Z5556,Z1553,Z1553⟩,⟨(R u82 Z2586 82),Z7051,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3305⟩,⟨⟨(R u21 Z1097 21),(R (R Z4744 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨Z2810,(R (R Z7289 u52 52) u116 116),Z2810,Z2810⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4751 u8 8) u72 72),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1774,Z5981,Z1774,Z1774⟩,⟨Z2821,(R Z7431 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R Z193 u72 72),Z3814,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1254,(R (R Z4855 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2017,(R (R (R Z6335 u52 52) u80 80) u116 116),Z2017,Z2017⟩,⟨(R u121 Z2941 121),(R (R Z7764 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,⟨(R u91 Z1430 91),Z5172,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),(R Z6733 u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3180⟩,⟨⟨(R u82 Z911 82),Z4528,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u52 52),(R Z7074 u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1164 21),(R (R Z4767 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1831,Z6102,Z1831,Z1831⟩,⟨Z2857,(R Z7459 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R Z352 u69 69),Z3858,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u82 Z1347 82),(R (R Z4884 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2062 u72 72),Z6498,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2974 121),Z7815,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u77 Z648 77),Z4216,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1506,Z5331,Z1506,Z1506⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z6763,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3233⟩,⟨⟨(R u82 Z932 82),Z4592,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1614,Z5734,Z1614,Z1614⟩,⟨(R u37 Z2712 37),(R (R Z7141 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3343⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1201,(R (R Z4800 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1889 101),Z6185,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2888,Z7649,Z2888,Z2888⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨(R u91 Z1380 91),Z4914,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z6569,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u46 Z687 46),Z4332,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1525,Z5432,Z1525,Z1525⟩,⟨(R u47 Z2443 47),(R (R Z6835 u52 52) u116 116),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3271⟩,⟨⟨(R u91 Z979 91),Z4660,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1643,Z5811,Z1643,Z1643⟩,⟨Z2771,(R Z7200 u80 80),Z2771,Z2771⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,(R (R Z4824 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6228,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2917 57),(R (R Z7701 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z511,(R (R Z4012 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1398 27),Z5112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z6621,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z784,Z4432,Z784,Z784⟩,⟨Z1542,Z5493,Z1542,Z1542⟩,⟨Z2547,(R (R Z6878 u52 52) u116 116),Z2547,Z2547⟩,Z3294⟩,⟨⟨(R u82 Z1029 82),Z4720,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5869,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2798,Z7257,Z2798,Z2798⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u6 Z1115 6),(R (R Z4755 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1789,Z5990,Z1789,Z1789⟩,⟨Z2830,(R (R (R Z7440 u52 52) u80 80) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3823,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4861 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6342 u80 80),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2946,(R (R Z7772 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z589 u44 44),Z4100,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1456 21),Z5184,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2271 108),Z6745,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3195⟩,⟨⟨(R u82 Z918 82),Z4544,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1580 91),Z5665,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2636,Z7108,Z2636,Z2636⟩,Z3314⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3644,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1181,(R (R Z4774 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z1846 108),Z6134,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2862,(R Z7466 u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3862,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u82 Z1353 82),(R (R Z4888 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u121 Z2093 121),(R (R Z6520 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2978 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 Z660 77),Z4244,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1511,Z5354,Z1511,Z1511⟩,⟨(R u47 Z2389 47),(R Z6784 u80 80),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R Z3258 u111 111)⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨Z1623,Z5741,Z1623,Z1623⟩,⟨(R u101 Z2732 101),Z7150,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1206,(R (R Z4804 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z1894 101),Z6201,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2895,Z7658,Z2895,Z2895⟩⟩,⟨⟨Z495,(R (R Z3976 u8 8) u72 72),Z495,Z495⟩,⟨(R u91 Z1384 91),Z5073,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2158 108),(R (R Z6585 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u77 Z703 77),Z4368,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨(R u46 Z2450 46),(R (R Z6844 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3275⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R Z1653 u80 80),Z5815,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2778 u38 38),(R (R Z7234 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3417⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1234,(R (R Z4831 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1970 37),(R Z6304 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2925 57),(R (R Z7728 u52 52) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4024 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z5129,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),(R (R Z6689 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z793,Z4456,Z793,Z793⟩,⟨Z1546,Z5518,Z1546,Z1546⟩,⟨(R (R Z2565 u18 18) u52 52),Z6883,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3298⟩,⟨⟨(R u21 Z1046 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1726,Z5874,Z1726,Z1726⟩,⟨Z2802,Z7264,Z2802,Z2802⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1139 82),(R (R Z4759 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1813,Z5998,Z1813,Z1813⟩,⟨Z2839,(R Z7445 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3830,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4865 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2048,Z6449,Z2048,Z2048⟩,⟨(R u57 Z2950 57),(R (R Z7791 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4120,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u77 Z1483 77),Z5189,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6752,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u82 Z924 82),Z4560,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1590 91),Z5678,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2644 u116 116),(R (R Z7124 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3661,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1193,(R (R Z4788 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u108 Z1853 108),(R (R Z6153 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2869,(R (R (R Z7485 u52 52) u80 80) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3868,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u27 Z1364 27),(R (R Z4897 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2112,Z6536,Z2112,Z2112⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4280,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1515,Z5387,Z1515,Z1515⟩,⟨(R u47 (R Z2404 u45 45) 47),(R Z6791 u80 80),(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u27 Z947 27),Z4624,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1628,Z5750,Z1628,Z1628⟩,⟨Z2753,(R (R Z7169 u52 52) u116 116),Z2753,Z2753⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1214,(R (R Z4811 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u101 Z1899 101),(R (R Z6217 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2905,(R (R Z7682 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z499,(R (R Z3988 u8 8) u72 72),Z499,Z499⟩,⟨(R u91 Z1389 91),Z5087,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,Z6590,Z2170,Z2170⟩,(R u108 Z3094 108)⟩,⟨⟨(R u47 Z742 47),Z4396,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1534,Z5462,Z1534,Z1534⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R Z6852 u52 52) u116 116),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,Z3279⟩,⟨⟨(R (R Z1013 u18 18) u52 52),Z4688,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1657 u80 80),Z5849,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2790,(R (R Z7244 u52 52) u116 116),Z2790,Z2790⟩,Z3436⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3780,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1242,(R (R Z4837 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u37 Z1974 37),(R Z6312 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),Z7738,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4036 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5137,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),(R (R Z6693 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3155⟩,⟨⟨(R Z801 u8 8),Z4476,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,Z5530,Z1550,Z1550⟩,⟨(R u82 Z2577 82),Z7044,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3302⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4739 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1755,(R (R Z5938 u52 52) u116 116),Z1755,Z1755⟩,⟨Z2806,Z7271,Z2806,Z2806⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1152 21),(R (R Z4763 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1818,Z6018,Z1818,Z1818⟩,⟨Z2853,(R Z7452 u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3839,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1330,(R (R Z4874 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2058,(R (R Z6478 u52 52) u116 116),Z2058,Z2058⟩,⟨(R u57 Z2954 57),Z7795,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4164,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1501,Z5317,Z1501,Z1501⟩,⟨(R u46 Z2345 46),Z6756,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u82 Z928 82),Z4576,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u91 Z1597 91),Z5707,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z7134,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u85 85),(R (R Z4796 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z1862 108),Z6162,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2879,(R (R Z7639 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z475,Z3876,Z475,Z475⟩,⟨(R u27 Z1376 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u46 Z2134 46),Z6558,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u6 Z682 6),Z4308,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1519,Z5420,Z1519,Z1519⟩,⟨Z2435,(R (R Z6825 u52 52) u116 116),Z2435,Z2435⟩,Z3267⟩,⟨⟨(R u91 Z970 91),Z4644,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1632,Z5770,Z1632,Z1632⟩,⟨Z2762,(R Z7192 u80 80),Z2762,Z2762⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1224 u8 8),(R (R Z4816 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1934 101),Z6222,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2910 u116 116),Z7688,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z507,(R (R Z3996 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1393 91),Z5097,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2205 108),(R (R Z6614 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z778,Z4412,Z778,Z778⟩,⟨Z1538,Z5478,Z1538,Z1538⟩,⟨(R u121 Z2523 121),(R (R Z6859 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩,⟨⟨(R u82 Z1018 82),Z4704,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5860,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2794,(R (R Z7253 u52 52) u116 116),Z2794,Z2794⟩,Z3472⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3787,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z4847 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1996 101),(R Z6318 u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),Z7745,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4048 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5147,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R (R Z6698 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3173⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4512,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1554 27),Z5578,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2587 82),Z7052,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3306⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4747 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1762,Z5962,Z1762,Z1762⟩,⟨Z2811,(R Z7424 u80 80),Z2811,Z2811⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u6 Z1109 6),(R (R Z4752 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1786,Z5984,Z1786,Z1786⟩,⟨Z2824,(R Z7432 u80 80),Z2824,Z2824⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3816,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4856 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2028,(R (R (R Z6336 u52 52) u80 80) u116 116),Z2028,Z2028⟩,⟨(R u121 Z2943 121),(R (R Z7765 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z570,Z4084,Z570,Z570⟩,⟨Z1446,Z5174,Z1446,Z1446⟩,⟨(R u108 Z2268 108),Z6737,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3186⟩,⟨⟨(R u82 Z913 82),Z4532,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u27 Z1566 27),Z5596,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2619 u52 52),(R (R (R Z7078 u52 52) u80 80) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,(R (R Z4768 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6110 u80 80),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2858,(R Z7460 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R u82 Z1350 82),(R (R Z4885 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2063 u72 72),(R (R Z6517 u52 52) u116 116),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2975 121),Z7817,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u77 Z654 77),Z4228,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1507,Z5333,Z1507,Z1507⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R Z6781 u80 80),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3239⟩,⟨⟨(R u82 Z933 82),Z4596,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1620,Z5735,Z1620,Z1620⟩,⟨(R u37 Z2714 37),Z7142,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3349⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,(R (R Z4801 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1890 101),Z6188,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2889,Z7650,Z2889,Z2889⟩⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,⟨(R u91 Z1381 91),Z4984,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z6570,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z4340,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨Z1526,Z5435,Z1526,Z1526⟩,⟨(R u47 Z2444 47),Z6837,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3272⟩,⟨⟨(R u91 Z980 91),Z4664,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1645,Z5812,Z1645,Z1645⟩,⟨(R Z2774 u38 38),(R Z7201 u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3754,Z139,Z139⟩,⟨Z1229,(R (R Z4826 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u37 Z1961 37),Z6229,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2918 57),Z7703,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,(R (R Z4016 u8 8) u72 72),Z512,Z512⟩,⟨(R u27 Z1399 27),Z5113,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2252 108),Z6622,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z787,Z4436,Z787,Z787⟩,⟨Z1543,Z5508,Z1543,Z1543⟩,⟨Z2558,(R (R Z6879 u52 52) u116 116),Z2558,Z2558⟩,Z3295⟩,⟨⟨Z1032,Z4724,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5870,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2799,(R (R Z7261 u52 52) u116 116),Z2799,Z2799⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1132 82),(R (R Z4756 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨Z2834,(R Z7441 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4862 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6344 u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),Z7773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4108,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1470 u13 13),Z5185,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u108 Z2272 108),Z6746,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3197⟩,⟨⟨(R u82 Z920 82),Z4548,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1584 91),Z5670,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R (R Z7114 u52 52) u116 116),Z2639,Z2639⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R (R Z4780 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨Z2863,(R Z7467 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z4891 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u121 Z2096 121),Z6525,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u77 Z663 77),Z4252,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1512,Z5361,Z1512,Z1512⟩,⟨(R u47 Z2392 47),(R Z6785 u80 80),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3259⟩,⟨⟨(R u27 Z938 27),Z4612,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1624,Z5747,Z1624,Z1624⟩,⟨(R u101 Z2734 101),Z7151,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1208,(R (R Z4806 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u101 Z1895 101),Z6202,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2899,(R (R Z7663 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨Z496,(R (R Z3979 u8 8) u72 72),Z496,Z496⟩,⟨(R u91 Z1385 91),Z5074,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2159 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z4372,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1530,Z5445,Z1530,Z1530⟩,⟨(R u46 Z2451 46),Z6845,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3276⟩,⟨⟨Z995,Z4676,Z995,Z995⟩,⟨Z1654,Z5816,Z1654,Z1654⟩,⟨(R Z2779 u38 38),Z7235,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3420⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3775,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1236,(R (R Z4833 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u37 Z1971 37),(R Z6305 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2928 57),(R (R Z7729 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4028 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z5134,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),(R (R Z6690 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z796,Z4460,Z796,Z796⟩,⟨Z1547,Z5519,Z1547,Z1547⟩,⟨(R (R Z2567 u18 18) u52 52),(R Z7038 u80 80),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3299⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4735 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1734 u38 38),Z5886,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2803,(R (R Z7268 u52 52) u116 116),Z2803,Z2803⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4760 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1814,(R (R Z6013 u52 52) u116 116),Z1814,Z1814⟩,⟨Z2840,(R (R (R Z7449 u52 52) u80 80) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R Z326 u5 5),Z3833,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1307,(R (R Z4866 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2049,Z6454,Z2049,Z2049⟩,⟨(R u57 Z2951 57),(R (R Z7792 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,Z4131,Z605,Z605⟩,⟨(R u77 Z1489 77),Z5190,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6753,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3206⟩,⟨⟨(R u82 Z925 82),Z4564,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u91 Z1591 91),Z5700,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2645 u116 116),Z7128,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1194,(R (R Z4789 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u108 Z1855 108),(R (R Z6154 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2873,(R Z7486 u80 80),Z2873,Z2873⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨(R u27 Z1367 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2117,Z6538,Z2117,Z2117⟩,Z2998⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4292,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1516,Z5388,Z1516,Z1516⟩,⟨(R u47 (R Z2405 u45 45) 47),(R Z6792 u80 80),(R u47 (R Z2405 u45 45) 47),(R u47 (R Z2405 u45 45) 47)⟩,Z3264⟩,⟨⟨(R u27 Z954 27),Z4628,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,Z5751,Z1629,Z1629⟩,⟨Z2754,Z7170,Z2754,Z2754⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1216,(R (R Z4812 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u101 Z1901 101),(R (R Z6218 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2906 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z501,(R (R Z3991 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1390 91),Z5088,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2194 u44 44),Z6594,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u77 Z761 77),Z4400,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1535,Z5466,Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z6853,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3280⟩,⟨⟨(R Z1014 u52 52),Z4692,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1658 u80 80),Z5850,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2791,Z7245,Z2791,Z2791⟩,Z3437⟩⟩,⟨⟨⟨Z175,Z3783,Z175,Z175⟩,⟨Z1245,(R (R Z4838 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u101 Z1985 101),(R Z6313 u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2932 121),Z7739,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4039 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z5141,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),(R (R Z6694 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3158⟩,⟨⟨(R Z803 u8 8),Z4480,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1551,Z5540,Z1551,Z1551⟩,⟨Z2584,(R (R Z7049 u52 52) u116 116),Z2584,Z2584⟩,Z3303⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4740 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1759,Z5946,Z1759,Z1759⟩,⟨Z2807,(R (R Z7287 u52 52) u116 116),Z2807,Z2807⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,(R (R Z4764 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1819,Z6020,Z1819,Z1819⟩,⟨Z2854,(R Z7453 u80 80),Z2854,Z2854⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3840,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1331 u18 18),(R (R Z4875 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2059 u72 72),Z6484,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u57 Z2955 57),(R (R Z7812 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4176,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1502,Z5318,Z1502,Z1502⟩,⟨(R u46 Z2348 46),(R (R Z6760 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u82 Z929 82),Z4580,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u91 Z1598 91),Z5710,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2706 37),Z7135,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3339⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1198 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1867 u116 116),Z6166,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2881 u52 52),Z7643,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z478,Z3877,Z478,Z478⟩,⟨(R u27 Z1377 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2135 46),Z6562,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u46 Z684 46),Z4312,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1520,Z5428,Z1520,Z1520⟩,⟨(R u47 (R u46 Z2437 46) 47),Z6826,(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3268⟩,⟨⟨(R u91 Z971 91),Z4648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z5771,Z1634,Z1634⟩,⟨Z2764,(R Z7194 u80 80),Z2764,Z2764⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1225 u8 8),(R (R Z4819 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1937 101),Z6224,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2911 u116 116),(R (R Z7693 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z508,(R (R Z4000 u8 8) u72 72),Z508,Z508⟩,⟨(R u27 Z1395 27),Z5099,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2211,(R (R Z6615 u52 52) u116 116),Z2211,Z2211⟩,(R u57 Z3110 57)⟩,⟨⟨Z780,Z4416,Z780,Z780⟩,⟨Z1539,Z5480,Z1539,Z1539⟩,⟨(R u121 Z2529 121),Z6860,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3284⟩,⟨⟨Z1021,Z4708,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5862,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2795,Z7254,Z2795,Z2795⟩,Z3508⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3789,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z4849 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1997 101),(R Z6320 u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2938 121),Z7746,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z5150,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),(R (R Z6699 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4516,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u27 Z1558 27),Z5579,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u116 116),(R Z7070 u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3307⟩,⟨⟨(R u21 Z1099 21),(R (R Z4748 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1763,Z5964,Z1763,Z1763⟩,⟨Z2813,(R Z7425 u80 80),Z2813,Z2813⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R (R Z4753 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1787,Z5985,Z1787,Z1787⟩,⟨Z2827,(R Z7434 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3817,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4857 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2032 u38 38),(R Z6338 u80 80),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2944 121),Z7766,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,⟨Z1447,Z5175,Z1447,Z1447⟩,⟨(R u108 Z2269 108),Z6738,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3188⟩,⟨⟨(R u82 Z914 82),Z4536,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u27 Z1570 27),Z5606,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,(R Z7079 u80 80),Z2632,Z2632⟩,Z3312⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1173,(R (R Z4769 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R Z1842 u44 44) u52 52),Z6129,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2859,(R (R (R Z7464 u52 52) u80 80) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z429 u13 13),Z3860,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u82 Z1351 82),(R (R Z4886 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u57 Z2067 57),(R (R Z6518 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z656 77),Z4232,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1508,Z5337,Z1508,Z1508⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6782 u80 80),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3246⟩,⟨⟨(R u82 Z934 82),Z4600,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1621,Z5736,Z1621,Z1621⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7144,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,(R (R Z4802 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 Z1891 101),Z6197,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2893,Z7652,Z2893,Z2893⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨(R u91 Z1382 91),Z5005,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2152,Z6571,Z2152,Z2152⟩,Z3052⟩,⟨⟨(R u46 Z690 46),Z4356,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1527,Z5439,Z1527,Z1527⟩,⟨(R u47 Z2445 47),Z6839,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3273⟩,⟨⟨(R u91 Z982 91),Z4668,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1647,Z5813,Z1647,Z1647⟩,⟨(R Z2776 u38 38),Z7228,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3408⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1231,(R (R Z4827 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u37 Z1962 37),(R Z6301 u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2923 57),(R (R Z7708 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4020 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1400 27),Z5115,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),Z6624,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z789,Z4444,Z789,Z789⟩,⟨Z1544,Z5509,Z1544,Z1544⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z6880 u52 52) u116 116),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3296⟩,⟨⟨(R Z1040 u116 116),Z4728,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5871,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2800,Z7262,Z2800,Z2800⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1134 82),(R (R Z4757 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1801,Z5996,Z1801,Z1801⟩,⟨Z2836,(R Z7442 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3828,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4863 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6345 u80 80),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2948 57),Z7774,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z593,Z4112,Z593,Z593⟩,⟨(R u77 Z1476 77),Z5187,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u108 Z2273 108),Z6747,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3199⟩,⟨⟨(R u82 Z921 82),Z4552,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u91 Z1585 91),Z5676,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2641 u116 116),Z7116,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1183,(R (R Z4784 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z1849 108),Z6137,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2867,(R (R (R Z7483 u52 52) u80 80) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3864,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u27 Z1362 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u121 Z2100 121),Z6526,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4272,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1513,Z5375,Z1513,Z1513⟩,⟨(R u47 Z2401 47),(R (R (R Z6789 u52 52) u80 80) u116 116),(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,Z5748,Z1626,Z1626⟩,⟨(R u101 Z2738 101),(R (R Z7167 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1210,(R (R Z4809 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u101 Z1896 101),Z6203,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2900,Z7664,Z2900,Z2900⟩⟩,⟨⟨Z497,(R (R Z3980 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2163,(R (R Z6587 u52 52) u116 116),Z2163,Z2163⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z724,Z4384,Z724,Z724⟩,⟨Z1531,Z5452,Z1531,Z1531⟩,⟨Z2455,Z6846,Z2455,Z2455⟩,Z3277⟩,⟨⟨(R Z1010 u18 18),Z4680,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1655 u80 80),Z5847,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2783,Z7236,Z2783,Z2783⟩,Z3432⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3776,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1238,(R (R Z4835 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z6308 u80 80),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2929 57),Z7733,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4032 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z5135,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),(R (R Z6691 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z798 u8 8),Z4464,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,Z5521,Z1548,Z1548⟩,⟨Z2573,Z7041,Z2573,Z2573⟩,Z3300⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4736 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1735 u38 38),Z5918,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2804,Z7269,Z2804,Z2804⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z4761 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1815,(R (R Z6014 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2841,(R Z7450 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z343,Z3835,Z343,Z343⟩,⟨(R Z1328 u18 18),(R (R Z4867 u8 8) u72 72),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2051,Z6461,Z2051,Z2051⟩,⟨(R u57 Z2952 57),(R (R Z7793 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4156,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1495 u85 85),Z5191,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2341 46),Z6754,(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u82 Z926 82),Z4568,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u91 Z1592 91),Z5703,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,Z7129,Z2646,Z2646⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1857,(R (R Z6155 u52 52) u116 116),Z1857,Z1857⟩,⟨Z2874,(R Z7487 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,⟨(R u27 Z1368 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 Z2122 46),(R (R Z6554 u52 52) u116 116),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4300,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1517,Z5389,Z1517,Z1517⟩,⟨(R u47 (R Z2406 u45 45) 47),Z6819,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3265⟩,⟨⟨(R u91 Z964 91),Z4636,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1630,Z5752,Z1630,Z1630⟩,⟨Z2755,(R Z7190 u80 80),Z2755,Z2755⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1219,(R (R Z4813 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6219 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2907 u116 116),(R (R Z7684 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z504,(R (R Z3992 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1391 91),Z5089,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2198 108),Z6596,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u77 Z764 77),Z4404,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1536,Z5470,Z1536,Z1536⟩,⟨(R u57 Z2493 57),Z6854,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3281⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4696,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1659,Z5851,Z1659,Z1659⟩,⟨Z2792,Z7248,Z2792,Z2792⟩,Z3469⟩⟩,⟨⟨⟨Z187,Z3784,Z187,Z187⟩,⟨(R Z1248 u72 72),(R (R Z4839 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1987 101),(R Z6315 u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2934 121),Z7740,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4040 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z5145,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),(R (R Z6696 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u46 Z3166 46)⟩,⟨⟨Z830,Z4492,Z830,Z830⟩,⟨Z1552,Z5544,Z1552,Z1552⟩,⟨(R u82 Z2585 82),Z7050,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3304⟩,⟨⟨Z1095,(R (R Z4741 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1760,Z5950,Z1760,Z1760⟩,⟨Z2808,(R (R Z7288 u52 52) u116 116),Z2808,Z2808⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1160 21),(R (R Z4765 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨Z2855,(R (R (R Z7457 u52 52) u80 80) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3841,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u82 Z1344 82),(R (R Z4876 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2060 u72 72),Z6485,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z2956 57),(R (R Z7813 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4180,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1504,Z5320,Z1504,Z1504⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6761,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3211⟩,⟨⟨(R u82 Z930 82),Z4584,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1603,Z5721,Z1603,Z1603⟩,⟨(R u37 Z2708 37),Z7136,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R (R Z4798 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u37 Z1880 37),(R Z6173 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2884 u52 52),Z7644,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,⟨(R u91 Z1378 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2136 46),Z6566,(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u6 Z685 6),Z4316,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1521,Z5430,Z1521,Z1521⟩,⟨(R u47 (R u46 Z2438 46) 47),Z6829,(R u47 (R u46 Z2438 46) 47),(R u47 (R u46 Z2438 46) 47)⟩,Z3269⟩,⟨⟨(R u91 Z973 91),Z4652,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1636,Z5772,Z1636,Z1636⟩,⟨Z2766,(R (R (R Z7198 u52 52) u80 80) u116 116),Z2766,Z2766⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1226 u8 8),(R (R Z4822 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1958,Z6225,Z1958,Z1958⟩,⟨(R u57 Z2915 57),Z7694,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z509,(R (R Z4004 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1396 27),Z5100,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2222 u111 111),(R (R Z6616 u52 52) u116 116),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u57 Z3112 57)⟩,⟨⟨Z781,Z4420,Z781,Z781⟩,⟨Z1540,Z5491,Z1540,Z1540⟩,⟨Z2537,Z6861,Z2537,Z2537⟩,Z3291⟩,⟨⟨(R u82 Z1026 82),Z4712,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5866,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2796,Z7255,Z2796,Z2796⟩,Z3509⟩⟩,⟨⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R Z1252 u72 72),(R (R Z4852 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2000 101),(R (R (R Z6333 u52 52) u80 80) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),Z7747,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4064,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z5162,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R (R Z6700 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4520,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u27 Z1559 27),Z5584,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R Z7072 u80 80),Z2594,Z2594⟩,Z3308⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4749 u8 8) u72 72),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1765,(R Z5970 u80 80),Z1765,Z1765⟩,⟨Z2815,(R Z7426 u80 80),Z2815,Z2815⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34808 ok34808)
