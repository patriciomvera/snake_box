import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 1144046260170244168) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595480224) (lf 7231817308207136849932) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507057823917)) (node (node (lf 221195) (lf 864783497096069160) (lf 221195) (lf 221195)) (node (lf 11745419407) (lf 806241099852414990) (lf 11745419407) (lf 11745419407)) (node (lf 1513262256791076936) (lf 8191075022739054264334) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2039929)) (node (node (lf 88520954929289) (lf 9150593952646429409308) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 882808893070671932) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 122058944790596) (lf 14832853147) (lf 14832853147)) (lf 70927023841401)) (node (node (lf 105014166282395) (lf 8412499018511429255212) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 693629114774667272) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212065) (lf 9445723845626832846880) (lf 123710025212065) (lf 123710025212065)) (lf 3211553))) (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 1144052859924365436) (lf 101166882300070) (lf 101166882300070)) (node (lf 1026937276964839556) (lf 7231916387398939181068) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13503584176538181550126)) (node (node (lf 9961593105864873598986) (lf 1135009370343440442) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783081) (lf 11812134960) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 990869989521752078) (lf 14832804051) (lf 14832804051)) (lf 16846119099)) (node (node (lf 87421711769747) (lf 6641602572536254922782) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416524441) (lf 135804584968272) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 7231844337501482516506) (lf 139103322218715) (lf 139103322218715)) (lf 141304224751857)) (node (node (lf 8191210140077751713934) (lf 1080987067414741036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 8707655911099364409352) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 8191345257408394657840) (lf 7852630117) (lf 7852630117)) (lf 3424565))) (node (node (node (lf 1105927) (lf 16107307019) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 990890333439754248) (lf 4094042157) (lf 4094042157)) (node (lf 1646729) (lf 999876089399083020) (lf 1646729) (lf 1646729)) (lf 2023603)) (node (node (lf 88520417992841) (lf 1080950782188306456) (lf 88520417992841) (lf 88520417992841)) (node (lf 8855301943827497320592) (lf 1466478) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255893) (lf 107762474844186) (lf 15101255893) (lf 15101255893)) (lf 139105067049149)) (node (node (lf 51131384569883) (lf 8264916056523206393896) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 7231754255613330292744) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 999883785980477466) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 106113677910173) (lf 8265006135112823734324) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 8191345235418162102280) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040457) (lf 990899677543759940) (lf 6913040457) (lf 6913040457)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 810733704497758236) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511117) (lf 98415686582284) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 103363622961166) (lf 15906480325) (lf 15906480325)) (lf 16712114389)) (node (node (lf 14161240211) (lf 9371702679952213475356) (lf 14161240211) (lf 14161240211)) (node (lf 134153036538034) (lf 135800424103968) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950537) (lf 107763951239216) (lf 16711950537) (lf 16711950537)) (lf 9445872510601273245884)) (node (node (lf 990879889489084556) (lf 1080980470076440616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311901) (lf 639585921259388936) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 8117414157129253093408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 1135039059975962682) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 8190993956846249820172) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 999920070938050652) (lf 16846266603) (lf 16846266603)) (lf 3293521)))) (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 1144046261109768278) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 8707556834106585333772) (lf 680003) (lf 680003)) (lf 139104127393965)) (node (node (lf 1206988891270258698) (lf 1134999474738790440) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941189365801) (lf 882783600276701198) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 8117360104038119899150) (lf 5839167571) (lf 5839167571)) (lf 1153058410315284664)) (node (node (lf 10805780617) (lf 1117024659453181980) (lf 10805780617) (lf 10805780617)) (node (lf 4362543145) (lf 103362079866940) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 14898937936) (lf 14698569883) (lf 14698569883)) (lf 70927023808577)) (node (node (lf 105014166282383) (lf 9297969755648862617644) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 6493974564656153624584) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821469) (lf 1062937480372518944) (lf 17248821469) (lf 17248821469)) (lf 3227941))) (node (node (node (lf 89070240841860) (lf 3449251) (lf 89070240841860) (lf 89070240841860)) (node (lf 101166882300040) (lf 9127223304) (lf 101166882300040) (lf 101166882300040)) (node (lf 117661570236550) (lf 8707655913298387664908) (lf 117661570236550) (lf 117661570236550)) (lf 16175169712)) (node (node (lf 96217938927759) (lf 1135012668878323776) (lf 96217938927759) (lf 96217938927759)) (node (lf 132504104607919) (lf 655411) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 8191345238716696985614) (lf 16443482325) (lf 16443482325)) (lf 70926889492573)) (node (node (lf 120409073901723) (lf 1080962877219045406) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 140749501890640) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 8191147086930162090010) (lf 139103322218709) (lf 139103322218709)) (lf 141303956250817)) (node (node (lf 35736342749209) (lf 1080989266438029356) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 846751504118808584) (lf 12953575611) (lf 12953575611)) (node (lf 7315693637) (lf 1062946276465541168) (lf 7315693637) (lf 7315693637)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 900825483422752832) (lf 1543626759) (lf 1543626759)) (node (lf 59927477755949) (lf 1062947927477813256) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 8191345237617185357836) (lf 876623) (lf 876623)) (lf 1859795)) (node (node (lf 97316510998665) (lf 1080989265095852056) (lf 97316510998665) (lf 97316510998665)) (node (lf 483379) (lf 882803943590625306) (lf 483379) (lf 483379)) (node (lf 15101255881) (lf 129752707727386) (lf 15101255881) (lf 15101255881)) (lf 141304224653533)) (node (node (lf 51131384569869) (lf 7084360464600666636328) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 8707493781512778776584) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 8707854079378573721626) (lf 69825364418591) (lf 69825364418591)) (lf 3383707)) (node (node (lf 123705863954577) (lf 1080980470881746996) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221944865) (lf 8707863076682223829000) (lf 35738221944865) (lf 35738221944865)) (node (lf 6912811049) (lf 9445732872617296904260) (lf 6912811049) (lf 6912811049)) (lf 3293509))) (node (node (node (lf 9740205152083657170950) (lf 131951865495580) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877965025420) (lf 999876089398845452) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480269) (lf 122055320911886) (lf 15906480269) (lf 15906480269)) (lf 16980549813)) (node (node (lf 5838725143) (lf 7084360458003596869660) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 87968312614944) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227672) (lf 129754184122416) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023726655)) (node (node (lf 990895282853224588) (lf 9298167911833444024360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570745373) (lf 103363220307976) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051105) (lf 8191237162221244547104) (lf 53332690051105) (lf 53332690051105)) (lf 3326223)) (node (node (lf 1368227) (lf 1080987068756918336) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 84671790792716) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941613) (lf 1062971565232980062) (lf 1941613) (lf 1941613)) (lf 3424599)))) (node (node (node (node (lf 548871) (lf 3195245) (lf 548871) (lf 548871)) (node (lf 3288670217) (lf 1135039062526099552) (lf 3288670217) (lf 3288670217)) (node (lf 11953868501719538221060) (lf 6936696424625011425292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9298240007368015970476)) (node (node (lf 918820095555379332) (lf 131952939237420) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681343016) (lf 10335182874) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 8117414147233648443406) (lf 14698602707) (lf 14698602707)) (lf 8523833435)) (node (node (lf 1269787) (lf 9372062967922403770396) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 999906877402497092) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 122060555403356) (lf 68725987057749) (lf 68725987057749)) (lf 70926889394241)) (node (node (lf 122606218076303) (lf 8265006130714777223212) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 8191075019440519381000) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564941984) (lf 8117450194722365145136) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 12550774947) (lf 806232303356608520) (lf 12550774947) (lf 12550774947)) (node (lf 1646665) (lf 846753703142064140) (lf 1646665) (lf 1646665)) (lf 111830139851395718072385586)) (node (node (lf 783713206245908614) (lf 1035951069262037088) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132503030833321) (lf 14764703795) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 8707863079980758712334) (lf 1761367) (lf 1761367)) (lf 68726792364093)) (node (node (lf 981886983818403986) (lf 1080987066475216926) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819341499) (lf 122053173428275) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344076) (lf 8707709964190497603610) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9482770506747171569856)) (node (node (lf 53328528777241) (lf 1144046258291195948) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 8707745983091911983112) (lf 12819325103) (lf 12819325103)) (node (lf 129757741859012) (lf 990895279497248828) (lf 129757741859012) (lf 129757741859012)) (lf 3440955))) (node (node (node (lf 11208302727) (lf 1135017065582231619) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 1112467182681440268) (lf 7315234829) (lf 7315234829)) (node (lf 1695949) (lf 8707863078881247084556) (lf 1695949) (lf 1695949)) (lf 2007157)) (node (node (lf 792713258540826760) (lf 1080950782456741916) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1532083) (lf 999897533902471194) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 103364830920736) (lf 14430052505) (lf 14430052505)) (lf 139104664527037)) (node (node (lf 103914386186381) (lf 9297996775047603634216) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 5682236760618164142088) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424395685918) (lf 1062934181837635610) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326217)) (node (node (lf 106113677893777) (lf 1135039059573309492) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862469153) (lf 9445795890026731372552) (lf 70922862469153) (lf 70922862469153)) (node (lf 8120770601) (lf 120953661784144) (lf 8120770601) (lf 8120770601)) (lf 3195211))) (node (node (node (lf 6198790635083801870468) (lf 810734804009386014) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 98415686828044) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 693632413309550606) (lf 5436465167) (lf 5436465167)) (lf 991351)) (node (node (lf 14429642899) (lf 7084387479601361141788) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 882803945067020336) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 12617121852) (lf 1794139) (lf 1794139)) (lf 141304358985951)) (node (node (lf 18144022421519) (lf 1080990365681238056) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 122054918258696) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010313297) (lf 990879885126402080) (lf 70925010313297) (lf 70925010313297)) (lf 3424537)) (node (node (lf 6778363945) (lf 1117024661869101120) (lf 6778363945) (lf 6778363945)) (node (lf 141300197728417) (lf 107761535320076) (lf 141300197728417) (lf 141300197728417)) (lf 1639370194860933164) (lf 3277149)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 1135039062794535012) (lf 3288670217) (lf 3288670217)) (node (lf 1026937276964864197) (lf 8191075021639542636556) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 69826438324271)) (node (node (lf 1171471) (lf 131953476108340) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430824) (lf 12013797408) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 8191237152325639897102) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 85232590831888008332066826) (lf 8412471989217083588638) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 120958292295760) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 129757271130206) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304359002361)) (node (node (lf 8191075032088930599054) (lf 9371810775139363586092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 7231916385199915925512) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 990888681219424304) (lf 15772475619) (lf 15772475619)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3211649) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124076) (lf 846775145363636232) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436416009) (lf 8707745985290935238668) (lf 5436416009) (lf 5436416009)) (lf 2007219)) (node (node (lf 927837191354310790) (lf 136355549151352) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030800529) (lf 15838576691) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827031) (lf 1152999578523254798) (lf 1827031) (lf 1827031)) (lf 141304224768221)) (node (node (lf 33537319477275) (lf 1117024659587399710) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 76974940848136) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 8191237158922709663770) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162371)) (node (node (lf 10625756967207516225564) (lf 7084387492795500675124) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 999873890375827464) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 107759522152516) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1171591) (lf 864774701003046936) (lf 1171591) (lf 1171591)) (node (lf 15906250925) (lf 806232303625043980) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 1152998479011627020) (lf 1925327) (lf 1925327)) (lf 7852564533)) (node (node (lf 1204243) (lf 7379454319987958022172) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966136882) (lf 882793492458659872) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101239449) (lf 122056528871456) (lf 15101239449) (lf 15101239449)) (lf 9445872513900345131196)) (node (node (lf 121506840682637) (lf 9371810772940340330536) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 7231763262812585050120) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 8191147090228696973344) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260685)) (node (node (lf 123705863905425) (lf 9298023806540972556346) (lf 123705863905425) (lf 123705863905425)) (node (lf 96718788228421268019740704) (lf 6493893502061884063756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 129749754937424) (lf 1925227) (lf 1925227)) (lf 3178833))) (node (node (node (lf 7379454317793767399558) (lf 774711504548495400) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243183) (lf 1153057303689166860) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 6936696425724523053070) (lf 1827023) (lf 1827023)) (lf 2040055)) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 135801497845808) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 12617367612) (lf 6376087579) (lf 6376087579)) (lf 9445881521099733975230)) (node (node (lf 52228882882575) (lf 1144046258022760488) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 5903651732698609958920) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695200) (lf 1153009474127659040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195163)) (node (node (lf 10773348923201055637508) (lf 1080989268317077576) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 141300197630113) (lf 129751768203276) (lf 141300197630113) (lf 141300197630113)) (lf 132507057873125) (lf 3211615))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 11745435815) (lf 1080987070099095636) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 693631313797922828) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104396091565)) (node (node (lf 1155085) (lf 900812294115098664) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 846775145766289422) (lf 12819226767) (lf 12819226767)) (node (lf 184723389923400) (lf 8707583856803861233678) (lf 184723389923400) (lf 184723389923400)) (lf 13872528070710259515448)) (node (node (lf 10805780631) (lf 9298167905236374257692) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 990895278289027123) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 129755526299716) (lf 14967070931) (lf 14967070931)) (lf 70927023841377)) (node (node (lf 122606352326811) (lf 6862999537914772619308) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 8117261021547782684680) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821471) (lf 8707863089876363362336) (lf 17248821471) (lf 17248821471)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 96768366002312) (lf 806221308240166920) (lf 96768366002312) (lf 96768366002312)) (node (lf 15503909065) (lf 792710505600253964) (lf 15503909065) (lf 15503909065)) (lf 141303419347121)) (node (node (lf 81605370723245044522893318) (lf 900825488254632000) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524493969) (lf 12616958003) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 999877188910710798) (lf 14295916741) (lf 14295916741)) (lf 9372081034554964132026)) (node (node (lf 102815008792731) (lf 7084324430306089467934) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 135805524607056) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 8707583863400931000346) (lf 123709890977949) (lf 123709890977949)) (lf 141304224751809)) (node (node (lf 1318945) (lf 9298167914032467279916) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 792708308590264328) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 8707854091473201627184) (lf 7315693637) (lf 7315693637)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 16107307075) (lf 1006706695) (lf 1006706695)) (node (lf 3288702989) (lf 999873890375589896) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 1062926485121794060) (lf 13490495625) (lf 13490495625)) (lf 2056419)) (node (node (lf 97316511015049) (lf 8412490000317058220056) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855301943827497287824) (lf 2023534) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150857) (lf 10335420442) (lf 14430150857) (lf 14430150857)) (lf 141304224719085)) (node (node (lf 33537319477261) (lf 8412490009113151242280) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 630578719991365640) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 1062934181703188506) (lf 53332690001951) (lf 53332690001951)) (lf 3416479)) (node (node (lf 123705863954589) (lf 1080969475765305396) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862583841) (lf 8707854069482969071624) (lf 70922862583841) (lf 70922862583841)) (node (lf 6913040425) (lf 9445723865418042146884) (lf 6913040425) (lf 6913040425)) (lf 3178821))) (node (node (node (lf 9740061028098481635332) (lf 837755302262030364) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 135799081926668) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 107761669537806) (lf 13758931085) (lf 13758931085)) (lf 16712114357)) (node (node (lf 945853788618670227) (lf 1080958479038251036) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516153) (lf 990879885126164512) (lf 516153) (lf 516153)) (node (lf 16711950489) (lf 11811815472) (lf 16711950489) (lf 16711950489)) (lf 2089087)) (node (node (lf 990895282853224602) (lf 1080981569588084776) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33538661785629) (lf 84671522357256) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 8707709967489032486944) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 1144046259230720058) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744817) (lf 8707502790911056789516) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941739) (lf 9445732885811436437596) (lf 1941739) (lf 1941739)) (lf 3342673)))) (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1080989269927690336) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 693631315811188748) (lf 811075) (lf 811075)) (lf 9298240007368016167116)) (node (node (lf 9887652997285959254020) (lf 864785696119324716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 990890333842407438) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 8191147080333092323342) (lf 14430150867) (lf 14430150867)) (lf 2056315)) (node (node (lf 12416458905) (lf 1135039057962696732) (lf 12416458905) (lf 12416458905)) (node (lf 4362543129) (lf 107764152664132) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 15838576720) (lf 16846119067) (lf 16846119067)) (lf 70927023611969)) (node (node (lf 122606352326799) (lf 7084387488397454164012) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905906333) (lf 6936696422425988169736) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101304993) (lf 7231970450385677025328) (lf 15101304993) (lf 15101304993)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 11745468579) (lf 12013600776) (lf 11745468579) (lf 11745468579)) (node (lf 126457663258758) (lf 792710507613519884) (lf 126457663258758) (lf 126457663258758)) (lf 140753663525040)) (node (node (lf 113810124972175) (lf 131954818285640) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030849681) (lf 1466448) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 8707854072781503954958) (lf 16443416773) (lf 16443416773)) (lf 70926889492541)) (node (node (lf 837756402579759250) (lf 8265006123018195828766) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051482) (lf 999920069864292403) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218701) (lf 8707655920994969059354) (lf 139103322218701) (lf 139103322218701)) (lf 141303419248833)) (node (node (lf 53328528793625) (lf 9150611975841031946284) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 882780299124572168) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 1153018270220927024) (lf 130307497681093) (lf 130307497681093)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 1008916274136809483) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 74774173081608) (lf 59926672416781) (lf 59926672416781)) (node (lf 876611) (lf 8707854071681992327180) (lf 876611) (lf 876611)) (lf 1859763)) (node (node (lf 97317584773261) (lf 1144046256949018648) (lf 97317584773261) (lf 97317584773261)) (node (lf 417827) (lf 84667764465690) (lf 417827) (lf 417827)) (node (lf 16711950551) (lf 10335666202) (lf 16711950551) (lf 16711950551)) (lf 141304224653501)) (node (node (lf 88521223397517) (lf 9297969753449839362088) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504365) (lf 630578722004631560) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 990876587799576602) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178761)) (node (node (lf 123708011454623) (lf 1080987067951611956) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 999873891449683976) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121000009) (lf 1153029265337204804) (lf 8121000009) (lf 8121000009)) (lf 3342661))) (node (node (node (lf 9740205152083657170948) (lf 1134992877669023772) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1433647) (lf 999897532962947084) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 129751902421006) (lf 1695823) (lf 1695823)) (lf 16443547861)) (node (node (lf 10671562903) (lf 1080962877084827676) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 98417029005344) (lf 1515687) (lf 1515687)) (node (lf 1117010369560772760) (lf 11812061232) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 69827243663455)) (node (node (lf 1302559) (lf 9371954888128416448552) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 107761266884616) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329681) (lf 8707745996286051516448) (lf 70925010329681) (lf 70925010329681)) (lf 3391763)) (node (node (lf 1859747) (lf 9298167925027583557696) (lf 1859747) (lf 1859747)) (node (lf 141300197728441) (lf 87970325725196) (lf 141300197728441) (lf 141300197728441)) (node (lf 68726792478821) (lf 1153043558988365918) (lf 68726792478821) (lf 68726792478821)) (lf 3539287)))) (node (node (node (node (lf 286731) (lf 3244397) (lf 286731) (lf 286731)) (node (lf 401449) (lf 1144046261780856928) (lf 401449) (lf 401449)) (node (lf 11953940559313576148996) (lf 7231844329804901122060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9298226494919463764140)) (node (node (lf 918828891648401540) (lf 131953073455150) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215908654132681343016) (lf 12013748250) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 846754802653691918) (lf 14430134419) (lf 14430134419)) (lf 17114833147)) (node (node (lf 32437673631771) (lf 9372080982320913285148) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 107764152909892) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 129757136912476) (lf 53332555767837) (lf 53332555767837)) (lf 70926620958785)) (node (node (lf 122606218043535) (lf 8412580083304722071596) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 8707583853505326350344) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 8191237171017337569328) (lf 15504023779) (lf 15504023779)) (lf 3211569))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 15772115117) (lf 1112477078017802248) (lf 15772115117) (lf 15772115117)) (node (lf 5436416069) (lf 882782498147827724) (lf 5436416069) (lf 5436416069)) (lf 2056437)) (node (node (lf 927828394321764486) (lf 131956428898400) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751766673) (lf 14765416540) (lf 106114751766673) (lf 106114751766673)) (node (lf 1540295949585891350) (lf 999877189984567310) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 114852675792889672658419772)) (node (node (lf 981886983952621714) (lf 9371954882630858309662) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559963) (lf 122053777539166) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 846761399723458586) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482770506746634698944)) (node (node (lf 53330676293661) (lf 1080969475362652206) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 882780301137838088) (lf 12819325087) (lf 12819325087)) (node (lf 134155788370116) (lf 990899676335702084) (lf 134155788370116) (lf 134155788370116)) (lf 3522875))) (node (node (node (lf 1122439) (lf 131956428505099) (lf 1122439) (lf 1122439)) (node (lf 59927477723149) (lf 12013633548) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 999876090472939532) (lf 1794253) (lf 1794253)) (lf 8389599349)) (node (node (lf 792721505079378060) (lf 9371657643955939688476) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1466531) (lf 1062947928685772826) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 107762877497376) (lf 16711868569) (lf 16711868569)) (lf 139104664395965)) (node (node (lf 121506572230797) (lf 8265006128515753967656) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 5903597689503081414664) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 7231916398394055458848) (lf 140202833862815) (lf 140202833862815)) (lf 3178765)) (node (node (lf 123705863938193) (lf 1144046258828066868) (lf 123705863938193) (lf 123705863938193)) (node (lf 96716463925156082222497824) (lf 1152996279988371464) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1621361843396968488) (lf 1153042459476590672) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3260747))) (node (node (node (lf 7379382255801213173892) (lf 837756401773658142) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123585039) (lf 76973800800268) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449862223) (lf 8191048001141289992206) (lf 7449862223) (lf 7449862223)) (lf 1040503)) (node (node (lf 10671546503) (lf 1080966175619760156) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 1112496871911751728) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 120958896275516) (lf 6376104027) (lf 6376104027)) (lf 141304358756543)) (node (node (lf 52229017165839) (lf 9298194933431208296488) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 129751499767816) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555735073) (lf 999887084515360800) (lf 53332555735073) (lf 53332555735073)) (lf 3473689)) (node (node (lf 6778429481) (lf 1135039060378615872) (lf 6778429481) (lf 6778429481)) (node (lf 106115288670369) (lf 9395896332) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399517228) (lf 3293533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 1117024664419237990) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284611965060) (lf 8707583855704349605900) (lf 954875284611965060) (lf 954875284611965060)) (lf 13503584176538450182222)) (node (node (lf 9961448981879698046982) (lf 1135006071808557108) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369129474381414440) (lf 16577200160) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 51132995625029) (lf 8707745986390446866446) (lf 51132995625029) (lf 51132995625029)) (lf 17114816747)) (node (node (lf 85232590957989897477251082) (lf 8486258965512056012830) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 135804450734160) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 14899069022) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304359002305)) (node (node (lf 8191210140627843104918) (lf 1080973873275011116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 792708306576998408) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 999895880608383024) (lf 15504007331) (lf 15504007331)) (lf 3326257))) (node (node (node (lf 13221568645) (lf 3277185) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107682) (lf 882803942382665736) (lf 128655344107682) (lf 128655344107682)) (node (lf 1477224663142137864) (lf 882782500161093644) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2056439)) (node (node (lf 79724190736521) (lf 138554572406908) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607889) (lf 15839158380) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038103) (lf 87971265249306) (lf 14967038103) (lf 14967038103)) (lf 141304224768189)) (node (node (lf 51129505521691) (lf 1144046257351671838) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 5682227753418909384712) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976408625308) (lf 882790196742488090) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195139)) (node (node (lf 10625756967207516225560) (lf 8264979113515059462196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 1062924286098538504) (lf 17114325151) (lf 17114325151)) (node (lf 15504007335) (lf 1153029265336959044) (lf 15504007335) (lf 15504007335)) (lf 3440961))) (node (node (node (lf 1237127) (lf 131951597060120) (lf 1237127) (lf 1237127)) (node (lf 12684992653) (lf 806241099718197260) (lf 12684992653) (lf 12684992653)) (node (lf 1925339) (lf 84671925010446) (lf 1925339) (lf 1925339)) (lf 7852433461)) (node (node (lf 1812127763) (lf 8264898035527627112476) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675520925874) (lf 1112496870838009888) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852233) (lf 129753110380576) (lf 16711852233) (lf 16711852233)) (lf 9445872513900345000124)) (node (node (lf 121508719763613) (lf 8412616109902717845544) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 8117206978352254140424) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 8707655924293503942688) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293453)) (node (node (lf 123708011454609) (lf 1080987068354265146) (lf 123708011454609) (lf 123708011454609)) (node (lf 96718788228420168508112928) (lf 7231763265011608305676) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449976939) (lf 1153051255569743952) (lf 7449976939) (lf 7449976939)) (lf 3211601))) (node (node (node (lf 7379454317793767399556) (lf 783718703803252776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702671) (lf 9529876494) (lf 11879702671) (lf 11879702671)) (node (lf 1695887) (lf 7231844330904412749838) (lf 1695887) (lf 1695887)) (lf 2089207)) (node (node (lf 1261038684137005078) (lf 9371810766343270563868) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023615) (lf 990888681219186736) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 140750105870396) (lf 14967087323) (lf 14967087323)) (lf 1153061708849987774)) (node (node (lf 52231030431759) (lf 9298275998224501112872) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399599773) (lf 6493947543058389352456) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976450596896) (lf 8191345248612301635616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3277083)) (node (node (lf 10773348927599370584068) (lf 1080990367828721736) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 7121298999747529801888) (lf 9396142092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139104396091627) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 1144046260975550548) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 8117261023746805940236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104127590605)) (node (node (lf 1206980094170578948) (lf 1026913083681701928) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 855780697969049742) (lf 882783596854009870) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 720654013087088654) (lf 184724396580942) (lf 184724396580942)) (lf 17249018101)) (node (node (lf 10268893321) (lf 9371954881531346681884) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 1062952878165819452) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 13154238532) (lf 16846151899) (lf 16846151899)) (lf 70927023841345)) (node (node (lf 88521357582479) (lf 7084360466799689891884) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472877) (lf 8191047997842755108872) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321377) (lf 999887085589217312) (lf 15101321377) (lf 15101321377)) (lf 3326241))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 1112466082901360648) (lf 101166412513416) (lf 101166412513416)) (node (lf 15503909071) (lf 8117360102938608271372) (lf 15503909071) (lf 15503909071)) (lf 17181843692)) (node (node (lf 87420906365063) (lf 1026926277821235264) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030849705) (lf 12617932860) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785989) (lf 78072708202510) (lf 121510330785989) (lf 121510330785989)) (lf 2072701)) (node (node (lf 120407194837147) (lf 8412490003615593103390) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 12013387856) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 7231916395095520575514) (lf 121510733455517) (lf 121510733455517)) (lf 141304224686305)) (node (node (lf 18144022470681) (lf 9371954890327439704108) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 7231970428395444469768) (lf 8523341871) (lf 8523341871)) (node (lf 893029) (lf 990888682427482160) (lf 893029) (lf 893029)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 131952938418187) (lf 1543577607) (lf 1543577607)) (node (lf 7315267629) (lf 999897532694511624) (lf 7315267629) (lf 7315267629)) (node (lf 647235) (lf 76973196574732) (lf 647235) (lf 647235)) (lf 2056403)) (node (node (lf 97317584773263) (lf 1080962876816392216) (lf 97317584773263) (lf 97317584773263)) (node (lf 8855301943827363070096) (lf 846761396367941658) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868629) (lf 120956614574106) (lf 16711868629) (lf 16711868629)) (lf 141304224719069)) (node (node (lf 51129505521677) (lf 1080958479843557416) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026797) (lf 8117197971152999383048) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 84669777969178) (lf 69825498701855) (lf 69825498701855)) (lf 3514795)) (node (node (lf 106113677910169) (lf 9298023803242437673012) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222010417) (lf 990866692194926600) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121016393) (lf 8707863109667572662340) (lf 8121016393) (lf 8121016393)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 864776900026302492) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 990890333708189708) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 9530114062) (lf 15906611405) (lf 15906611405)) (lf 16980549861)) (node (node (lf 2080579607) (lf 1080959578549895196) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 999887084515123232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253227720) (lf 120958090969136) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023824991)) (node (node (lf 8117414157133615939724) (lf 1080987067146305576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 87970057289736) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 846764698258341920) (lf 53332690051153) (lf 53332690051153)) (lf 3260687)) (node (node (lf 8265006124671490523280) (lf 1080973874617188416) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744801) (lf 639588120282644492) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925347) (lf 1062970465721352284) (lf 1925347) (lf 1925347)) (lf 3539285)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 1080990369439334496) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 9445426597056309575692) (lf 1613893) (lf 1613893)) (lf 9298240007368016167084)) (node (node (lf 95118293082253) (lf 1008900884195442732) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 1062947927880466446) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 792711607125147662) (lf 14698586323) (lf 14698586323)) (lf 8523849851)) (node (node (lf 12416393353) (lf 1144046257217454108) (lf 12416393353) (lf 12416393353)) (node (lf 8120705081) (lf 1112510067393658948) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 901200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889590881)) (node (node (lf 122608365609119) (lf 1080966176693501996) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 7231844327605877866504) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474209) (lf 846773494351364144) (lf 141302345474209) (lf 141302345474209)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 12550791341) (lf 16577003528) (lf 12550791341) (lf 12550791341)) (node (lf 126458200129670) (lf 7231970430594467725324) (lf 126458200129670) (lf 126458200129670)) (lf 17181843632)) (node (node (lf 113811198713999) (lf 131955757809750) (lf 113811198713999) (lf 113811198713999)) (node (lf 106114751766697) (lf 974928) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206597) (lf 990869990729809934) (lf 134705007206597) (lf 134705007206597)) (lf 70926889361469)) (node (node (lf 981871590655615122) (lf 1080969474288910366) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751533025091634) (lf 999920075568562268) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218653) (lf 792718204194914330) (lf 139103322218653) (lf 139103322218653)) (lf 9482770506747171700960)) (node (node (lf 53330676293663) (lf 1117024660526923820) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 8117450172732132589576) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 8117450201319434911804) (lf 134706081079493) (lf 134706081079493)) (lf 3522871))) (node (node (node (lf 9597689991) (lf 1008916274136809539) (lf 9597689991) (lf 9597689991)) (node (lf 4094009357) (lf 98415418392584) (lf 4094009357) (lf 4094009357)) (node (lf 876635) (lf 990868891218182156) (lf 876635) (lf 876635)) (lf 1728691)) (node (node (lf 97317584773257) (lf 6198817663272125448220) (lf 97317584773257) (lf 97317584773257)) (node (lf 417811) (lf 98416626106394) (lf 417811) (lf 417811)) (node (lf 15101255833) (lf 140747824168986) (lf 15101255833) (lf 15101255833)) (lf 141304224522429)) (node (node (lf 103914654638235) (lf 7084387486198430908456) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 9445363544462503018504) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 8707863086577828479002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211529)) (node (node (lf 88521223381137) (lf 9298167918430513791028) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862567457) (lf 9445732839631948070920) (lf 70922862567457) (lf 70922862567457)) (node (lf 8120999977) (lf 999920069864292432) (lf 8120999977) (lf 8120999977)) (lf 3457353))) (node (node (node (lf 84122371432581) (lf 756691608480841758) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189316623) (lf 1112511163147206668) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376005711) (lf 9530359822) (lf 6376005711) (lf 6376005711)) (lf 16443547829)) (node (node (lf 10268893319) (lf 9150395794262824747036) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 87968917078048) (lf 1515671) (lf 1515671)) (node (lf 1117015867253129368) (lf 140749300564016) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 115457138711704186634747966)) (node (node (lf 18144022454287) (lf 1080989266169593896) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 9127460872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332689952801) (lf 882793495277371424) (lf 53332689952801) (lf 53332689952801)) (lf 3375385)) (node (node (lf 6778331171) (lf 9371954901322555981888) (lf 6778331171) (lf 6778331171)) (node (lf 106115557105825) (lf 96766418878476) (lf 106115557105825) (lf 106115557105825)) (lf 68726792478765) (lf 3178845)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 3825541129) (lf 1080990369707769956) (lf 3825541129) (lf 3825541129)) (node (lf 11953940565910645915652) (lf 720652911562194956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9298240007367613317292)) (node (node (lf 918828892453732493) (lf 837768496401563700) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1369121227842879528) (lf 16577151002) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569875) (lf 882783597659455502) (lf 14698569875) (lf 14698569875)) (lf 16980599019)) (node (node (lf 32437673615379) (lf 6346436652957855711262) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622761) (lf 107760126378052) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 14764851292) (lf 68725718556701) (lf 68725718556701)) (lf 14167680482238421467232)) (node (node (lf 122608365592719) (lf 1080969475228434476) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 720650714552205320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 8707746005082144538672) (lf 15772459235) (lf 15772459235)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 102266259734690) (lf 806241099449761800) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535120437257) (lf 8117450174931155845132) (lf 44535120437257) (lf 44535120437257)) (lf 2007267)) (node (node (lf 927837190414786694) (lf 1144037460319125600) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030833297) (lf 14898937907) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038163) (lf 9445732842930482954254) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 1080989265498505246) (lf 1286173) (lf 1286173)) (node (lf 12685107355) (lf 129754385465452) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344028) (lf 882790194729222170) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9482770504547611443392)) (node (node (lf 53330676293657) (lf 1080987067548958766) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 9445615746041636225032) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 999906875724660804) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277117))) (node (node (node (lf 10134610055) (lf 131956428505155) (lf 10134610055) (lf 10134610055)) (node (lf 12685025453) (lf 806229005090111500) (lf 12685025453) (lf 12685025453)) (node (lf 1925325) (lf 9445732841830971326476) (lf 1925325) (lf 1925325)) (lf 8121131061)) (node (node (lf 792721505079378056) (lf 6346436651858344083484) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1466515) (lf 84669777731610) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 10738073632) (lf 15101239497) (lf 15101239497)) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 1080969474959999016) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 6493893499862860808200) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 792721500716531744) (lf 122610245099679) (lf 122610245099679)) (lf 3195149)) (node (node (lf 123708011454621) (lf 8265006138411358617658) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241696) (lf 78074720927756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621351947657871400) (lf 1062971565098647632) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3293515))) (node (node (node (lf 7379454313395251101828) (lf 1026907586123563038) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567594819598) (lf 135799082172428) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989263) (lf 693632415322816526) (lf 6375989263) (lf 6375989263)) (lf 974951)) (node (node (lf 14429708439) (lf 9297996768450533867548) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 96762392371248) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 122058407919676) (lf 6241869851) (lf 6241869851)) (lf 1153061709118619870)) (node (node (lf 17044242358287) (lf 1117024660258488360) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187741) (lf 9127706632) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313249) (lf 1062937480238071840) (lf 70925010313249) (lf 70925010313249)) (lf 3490073)) (node (node (lf 10773132750418941853700) (lf 1144046259633373248) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 141300197695665) (lf 120955675049996) (lf 141300197695665) (lf 141300197695665)) (lf 13429788191944845590572) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 1135043461646352504) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026932878649892996) (lf 720652913575460876) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13503516619794991923246)) (node (node (lf 9961593097067773902854) (lf 864793392700719162) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524526761) (lf 11811577904) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531274456545771588) (lf 882783599672721422) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 17114816731)) (node (node (lf 85232590957988797898440714) (lf 1080956280149180446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 122052099571763) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 15838593132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358969585)) (node (node (lf 8191210140627843104910) (lf 1080980470344876076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 8117360100739585015816) (lf 4362592287) (lf 4362592287)) (node (lf 1053968771944571042) (lf 1062946276331094064) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3309953) (lf 13221601413) (lf 13221601413)) (node (lf 128655344124066) (lf 98415418146824) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646789) (lf 9445615748240659480588) (lf 1646789) (lf 1646789)) (lf 2023651)) (node (node (lf 88520417992845) (lf 139654084034686) (lf 88520417992845) (lf 88520417992845)) (node (lf 8855301943827497320616) (lf 16577822828) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761431) (lf 96767358402586) (lf 1761431) (lf 1761431)) (lf 139105067180253)) (node (node (lf 33537051025421) (lf 7084324435803647606824) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845856923) (lf 5903588682303826657288) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 9445615755937240875034) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 10625756967207516209176) (lf 1080966177230372916) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 74774173319176) (lf 1581121) (lf 1581121)) (node (lf 135255434215590) (lf 8191345268403510935620) (lf 135255434215590) (lf 135255434215590)) (lf 3506497))) (node (node (node (lf 1368199) (lf 756690508969213980) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 846775145632071692) (lf 15906349229) (lf 15906349229)) (node (lf 128657491869900) (lf 87970459942926) (lf 128657491869900) (lf 128657491869900)) (lf 16980582645)) (node (node (lf 10109185075051814371347) (lf 1080956280014962716) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1098981675520925874) (lf 87966299349024) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14295834777) (lf 10738319392) (lf 14295834777) (lf 14295834777)) (lf 9445872513899808129212)) (node (node (lf 121508719730829) (lf 1080973873006575656) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 8190993954647226564616) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 792721502729797664) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326221)) (node (node (lf 7084274890716363292816) (lf 9298167921729048674362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691421873) (lf 639588118269378572) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255283307) (lf 140746079191120) (lf 8255283307) (lf 8255283307)) (lf 3244369))) (node (node (node (lf 106507) (lf 810740301567524904) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 12013649934) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 720654011073822734) (lf 14966972559) (lf 14966972559)) (lf 2023655)) (node (node (lf 1261038683667218440) (lf 1080973872201269276) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1368215) (lf 98418102747184) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 13153992772) (lf 14832853203) (lf 14832853203)) (lf 1148555360443547838)) (node (node (lf 88521357615255) (lf 9372062974519473537064) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 6936669400828223897608) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976316379168) (lf 8707854082677108604960) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3326235)) (node (node (lf 10773348927599370633220) (lf 1117024662405972040) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 9445602264933595545776) (lf 140746884644876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127639781) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 1080987070233313366) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 8191048000041778364428) (lf 565315) (lf 565315)) (lf 139104127590573)) (node (node (lf 1206988890263601156) (lf 131952670801960) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1450033) (lf 882803942785318926) (lf 1450033) (lf 1450033)) (node (lf 184724396580936) (lf 7231916388498450808846) (lf 184724396580936) (lf 184724396580936)) (lf 17249018041)) (node (node (lf 101715631349897) (lf 1080989265364287516) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 103366106398780) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 14764703824) (lf 14967070875) (lf 14967070875)) (lf 70927023808609)) (node (node (lf 122606352326807) (lf 1080962878158569516) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472861) (lf 8707556831907562078216) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490593) (lf 9445732852826087604256) (lf 141302345490593) (lf 141302345490593)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 828759099802173576) (lf 806222407751811080) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 126458200178888) (lf 8191147079233580695564) (lf 126458200178888) (lf 126458200178888)) (lf 140753663525040)) (node (node (lf 96216999387271) (lf 131954281414720) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783057) (lf 13154803780) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804037) (lf 1152999578523009038) (lf 14832804037) (lf 14832804037)) (lf 68727732019293)) (node (node (lf 120409073885339) (lf 1080958479172468766) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405299277976) (lf 16576790608) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 8117360110635189665818) (lf 139103053766813) (lf 139103053766813)) (lf 141304224686273)) (node (node (lf 53328528793629) (lf 8486529189186280128556) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341855) (lf 8117414143935113560072) (lf 8523341855) (lf 8523341855)) (node (lf 827461) (lf 999895881682239536) (lf 827461) (lf 827461)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 131952938606636) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 1112511162878771208) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 1152998479011381260) (lf 745551) (lf 745551)) (lf 2056371)) (node (node (lf 88520417976457) (lf 1080987066072563736) (lf 88520417976457) (lf 88520417976457)) (node (lf 434227) (lf 846775146571595802) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 122056126218266) (lf 14430150809) (lf 14430150809)) (lf 141304224719037)) (node (node (lf 51131384602653) (lf 6862999535715749363752) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 8190984947447971807240) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451359) (lf 8191345245313766752282) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 106113677910161) (lf 9371810779537410097204) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738222010401) (lf 9445723832432693313544) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121016361) (lf 999906876798517316) (lf 8121016361) (lf 8121016361)) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 1008892088102420508) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884109) (lf 1112510063635562508) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 120955809267726) (lf 14832738445) (lf 14832738445)) (lf 16980549845)) (node (node (lf 5838675991) (lf 6862999529118679597084) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 1112511164489383968) (lf 1515699) (lf 1515699)) (node (lf 1008923978503880856) (lf 122057602613296) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023726687)) (node (node (lf 990895282651873420) (lf 9150593959243499175976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810909) (lf 96766150443016) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 8117450185926272122912) (lf 70925010329693) (lf 70925010329693)) (lf 3293455)) (node (node (lf 1335331) (lf 1080980471687053376) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 9445372553860781031436) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056427) (lf 1153042459476738140) (lf 2056427) (lf 2056427)) (lf 3359063)))) (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 1117024664016584800) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 6493974566855176880140) (lf 55531042054213) (lf 55531042054213)) (lf 8855504637150434525356)) (node (node (lf 774704907479523460) (lf 1026915282704957484) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416605737) (lf 98415821045774) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 7231970431693979353102) (lf 14295916691) (lf 14295916691)) (lf 8389615675)) (node (node (lf 828750302635278472) (lf 9298275991627431346204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 999906875724562483) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 17180917840) (lf 1810525) (lf 1810525)) (lf 70926889590849)) (node (node (lf 105014032031887) (lf 9297996777246626889772) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 8117288043145546956808) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821409) (lf 882802289357127728) (lf 17248821409) (lf 17248821409)) (lf 3440943))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 15772016813) (lf 806229004821676040) (lf 15772016813) (lf 15772016813)) (node (lf 126458200178822) (lf 8117414146134136815628) (lf 126458200178822) (lf 126458200178822)) (lf 958547)) (node (node (lf 113811198828687) (lf 1026943870007279712) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390276241) (lf 2023504) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098999269653364932) (lf 9445723835731228196878) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727329366109)) (node (node (lf 981886983952629915) (lf 1080973872335487006) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665754) (lf 120958292443228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 7231970438291049119770) (lf 139103053717661) (lf 139103053717661)) (lf 9482770506747171700928)) (node (node (lf 35736342732825) (lf 1135039059036438572) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 8191237149027105013768) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156770) (lf 882808888440160316) (lf 134156258156770) (lf 134156258156770)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 131954817695811) (lf 10134560903) (lf 10134560903)) (node (lf 7315365933) (lf 806222408020246540) (lf 7315365933) (lf 7315365933)) (node (lf 12175328519692063621130) (lf 9445723834631716569100) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9224480056518695862450)) (node (node (lf 720655664502898824) (lf 8412426952121298173980) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1482931) (lf 990890334647713818) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 96767761055776) (lf 16711868617) (lf 16711868617)) (lf 139104664527069)) (node (node (lf 121506840682651) (lf 1080966176425066536) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 78074452492296) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 999883787054333978) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227913)) (node (node (lf 106113677893785) (lf 1080989266974900276) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862534689) (lf 1062924286232985608) (lf 70922862534689) (lf 70922862534689)) (node (lf 6778593321) (lf 1062970465587003472) (lf 6778593321) (lf 6778593321)) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 774706006990356510) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 1062947927746248716) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747535) (lf 7231817309306648477710) (lf 7449747535) (lf 7449747535)) (lf 16443416757)) (node (node (lf 10671546515) (lf 9297969746852769595420) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 846775148047990832) (lf 2023609) (lf 2023609)) (node (lf 1117015867118911640) (lf 107764756545596) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 115457138711704186634616894)) (node (node (lf 52229017165851) (lf 9298185926231953539112) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714816837451367415836) (lf 120955406614536) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329633) (lf 9445615759235775758368) (lf 70925010329633) (lf 70925010329633)) (lf 3408153)) (node (node (lf 3557138473) (lf 1080989267780206656) (lf 3557138473) (lf 3557138473)) (node (lf 141300197728433) (lf 103363488743436) (lf 141300197728433) (lf 141300197728433)) (lf 1639378441399517284) (lf 3195229)))) (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (node (lf 335881) (lf 1117024664285020260) (lf 335881) (lf 335881)) (node (lf 125908377215173) (lf 8117288045344570212364) (lf 125908377215173) (lf 125908377215173)) (lf 69826438324327)) (node (node (lf 918828892453707908) (lf 864790094165835828) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474381430828) (lf 10737836064) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 981902380739747986) (lf 8117450176030667472910) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980599003)) (node (node (lf 85231410240267290920763402) (lf 7084306415907579953182) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 1153029265336860723) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 140752253354076) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14167680482238421270592)) (node (node (lf 7010483411371519295630) (lf 9298023798844391161900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9445453616455050592264) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 882802291370393648) (lf 15369789603) (lf 15369789603)) (lf 3260721))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 128654538801314) (lf 846751500763291656) (lf 128654538801314) (lf 128654538801314)) (node (lf 4899512329) (lf 8191237151226128269324) (lf 4899512329) (lf 4899512329)) (lf 2007251)) (node (node (lf 927837191354318991) (lf 131956697333860) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751733905) (lf 14899634270) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761491) (lf 1062927584767868942) (lf 1761491) (lf 1761491)) (lf 141304224768237)) (node (node (lf 18143888236557) (lf 1080990365010149406) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845873339) (lf 5239505895649074839560) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811278492) (lf 8117450182627737239578) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9482761497348356702400)) (node (node (lf 10625756950164884652056) (lf 1144046258425413678) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 990866690986868744) (lf 12819226783) (lf 12819226783)) (node (lf 134156258156740) (lf 1062957271447371844) (lf 134156258156740) (lf 134156258156740)) (lf 3309885))) (node (node (node (lf 11208351879) (lf 702645114417414168) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 1112473779751305228) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 1062926485256241164) (lf 1794255) (lf 1794255)) (lf 8389566517)) (node (node (lf 792721505079361672) (lf 7084306414808068325404) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1482805) (lf 98416626352154) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 120957017227296) (lf 16711950549) (lf 16711950549)) (lf 9445872513900345131228)) (node (node (lf 103914654638221) (lf 9298023796645367906344) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 6936615357632695353352) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 8117360113933724549152) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244301)) (node (node (lf 106113677861009) (lf 1080969476167958586) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228421268288176160) (lf 5903597691702104670220) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621361843262521384) (lf 122053173428304) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3342667))) (node (node (node (lf 7379454317793297612932) (lf 131951999713310) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702695) (lf 1153019920293822476) (lf 11879702695) (lf 11879702695)) (node (lf 7449731087) (lf 6493974567954688507918) (lf 7449731087) (lf 7449731087)) (lf 974935)) (node (node (lf 7895918115861830975622) (lf 1080969474154692636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 98418102501424) (lf 1564839) (lf 1564839)) (node (lf 6376087635) (lf 129754989428796) (lf 6376087635) (lf 6376087635)) (lf 1153061709118619838)) (node (node (lf 52228882915343) (lf 1135039058768003112) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 140746616209416) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010214945) (lf 87968312852512) (lf 70925010214945) (lf 70925010214945)) (lf 3162395)) (node (node (lf 10773348927599370633250) (lf 1080987069293789256) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 141300197695649) (lf 122055186694156) (lf 141300197695649) (lf 141300197695649)) (lf 1639378441399468076) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 1144050660901109880) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1026937276696404100) (lf 9445453618654073847820) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13503584176538449985582)) (node (node (lf 9961593105863866925062) (lf 131953878761530) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524526737) (lf 12013928496) (lf 97318524526737) (lf 97318524526737)) (node (lf 1531287651155091524) (lf 9445615749340171108366) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 17114816699)) (node (node (lf 85232590957989897410068490) (lf 9371702681051725103134) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 122057803939920) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 140753327095916) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358904001)) (node (node (lf 8191210140627843072142) (lf 8412724198492798189612) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 8191147077034557440008) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 96764405874736) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 107761535877253) (lf 123154966773827) (lf 107761535877253) (lf 107761535877253)) (node (lf 1417261) (lf 990866690986631176) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 990868890010124300) (lf 13490495625) (lf 13490495625)) (lf 2023635)) (node (node (lf 97316511015053) (lf 6198808653873847435288) (lf 97316511015053) (lf 97316511015053)) (node (lf 8855234388183685070992) (lf 901171) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038163) (lf 103364428267546) (lf 14967038163) (lf 14967038163)) (lf 139105067180221)) (node (node (lf 51129237069837) (lf 7379472340983537303592) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 6936606350433440595976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 990876586591518746) (lf 53332690034719) (lf 53332690034719)) (lf 3252619)) (node (node (lf 88521357631633) (lf 9297996781644673400884) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356260913) (lf 1152996279988125704) (lf 35738356260913) (lf 35738356260913)) (node (lf 8121016421) (lf 8707854102468317904964) (lf 8121016421) (lf 8121016421)) (lf 3522881))) (node (node (node (lf 1122313) (lf 774704907478728732) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 882803942651101196) (lf 15906218125) (lf 15906218125)) (node (lf 14832738501) (lf 96766553096206) (lf 14832738501) (lf 14832738501)) (lf 16712114405)) (node (node (lf 10403111059) (lf 9297915703657241051164) (lf 10403111059) (lf 10403111059)) (node (lf 134152768102578) (lf 98417028759584) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711852185) (lf 103365904662576) (lf 16711852185) (lf 16711852185)) (lf 9335178535360133824700)) (node (node (lf 846764701413228684) (lf 9371846801737359360040) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311917) (lf 8707502788712033533960) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 7231970441589584003104) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 1080989267377553466) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421857) (lf 8117206980551277395980) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726115) (lf 8707863122861712195676) (lf 15906726115) (lf 15906726115)) (lf 3260753))) (node (node (node (lf 122891) (lf 837761899331797032) (lf 122891) (lf 122891)) (node (lf 105015240155279) (lf 806232303759261710) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513262256791076936) (lf 8117288046444081840142) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2023639)) (node (node (lf 10330428900450345598984) (lf 1080987066340999196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023591) (lf 135801498091568) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 120959433146436) (lf 16846135515) (lf 16846135515)) (lf 2105473)) (node (node (lf 88521357615247) (lf 9372080988917983051816) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 7231817306008113594376) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 990879886334459936) (lf 15101321437) (lf 15101321437)) (lf 3178785)) (node (node (lf 3154452519) (lf 1135039060915486792) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 6493947545257412608012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104396091621) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p31680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d660278f589eb7032c233815904ae02527a9c0c71ea53d6602883029eaf104c7aace330be13d4e23381591ea300e404847518f721d4271cc45f1c7101ee0a786dc80f301e400e807a9e9f1ac428d4f4d89fa193a3d6c2e50f821eb23bcc82d0ef13d2e18d83fa9dfb179477e4f498606015c14080b89e87141c0c88f429e8f08640344f458e9a1d5641687549e8704b47a0c02301653cfe79f8c490282301a79fc13d0292351a79ec69d0df13cee35885f29e7300b410c80871c4e0a6a3bbc02d0eed3cde4bd89690e0e25fa79ace27052d3cce14183029e530eb4794819e867f0b441d9833e9e630bb40cd4f2f842607e2796c5750a353cae168833e9e530bb41fd4f2787920a5a792c5e70c9d3c8e5f98f218292341a3cdc7b90f353c7e245864e8f1f1a1c398427585ca1e3c13a4f1d9e1e193a78dc13919853c6601a873f8b461cfa78bc5191e2b1fbc3ed481182c602423cbc811105a1f6a035c7970f063c1a034c06b000201a2789c26b1c553c4617c83fa9ce3387c2d18e708fd320a43f44f0f8bca1172786c5e70bca193a76dc02504691e663fe87991db53c2e02680bb01693a3627d8e8c8f0b1ee43c24f0988723b02783c3c90371205601a8815010d3c1626287309e0700ec221841c9e030a5c0dc826b02d602e240ac75b0ffa205470f4ed783063b5a77fc507025d3bf60f5823c9de718d432186de92a3052c7798090929725441a1894a9df70c741fd4ef98ace146a77bc31b07f93bd675481e29de7114c0964ef1803e04c2777c45b0479388e1358e229ddb141c09947b5903a1ed23aec7b90eb93bae25385329dd3009405a4783903a1e0a3f7c82d0fdd3b9e05e8ed5003a02ca772c0b9009a035a771c6670db13b8602680bb01653b7e0a3851a9dbb10e42434edb84320a6a76cc04d018202ca76bc50702593b5623380bd02b20242769c02d010d3b4675087e09d9f11247574ecd8cfe19ec2b04ecb8cfe19ec2ab4ec9832a0ee405c4ec785e6192c2de4ec58062169c10b880d901a104a3bbc0850ea61d54415882d0eee1d3408c800d00cd3b0e0ad81e49d8308440334ebf805a019a75ec335025d1dee40e877a9d7712e42ab4eb980b210a275bc03b00ed1aee35d86c70c9d3ad6029843f08553ace1098e2c9d631a1c2764eaf9d4a021a756c6b104a605242f98df901113aae74a87f29d530f941fb83029d4f0b5416980289d4b37e42f94e2b805a08647154ea384160a6a750c7fd0f3139b601a8e6c9d3f007c74ec469012d3a6e2328e169d3306140c483029d2f15cc2434e958ffa20522afc463012d156e2af84570ab53a4e22c845b0ab11e9633d83b50f491be633d86f89d2300ec221841e8ebf1d7c415874a9d1f0bb417481a09d1b160429b47d78fae113a745c7c50fb53a2601a8e87810e3a162408e838eba1ee43f1474f904a1d3a740c7611cff20b4408432f8592044c1974e7d85920cba41ac2ed05d2065a419c83510651a2633c83230d1139ee27c8177023139e617c84029cef07542004e7583a21002739ce6b010d1f1641687c49ce338cc2094e6f9bfa1d4a736c085082239ae3ae87b90f9539a63fb882b0fb11efe3df87c110611e8641487a08f5f20d43d74e67827e33025bcc13f16f1399617c810e9cc7334c5f8879f826e33023a1c7430f3e0b62074c0e9091212ca725ce4b05b1398633c86889cbf04240394e478cf2391a72ec4b90ab1396e250864e9cb30eb42014e578cf20c8c7234e558c8a1b6a3d1c66905bd1d1e3a387a285b30b1c16c43138cf61a4c37a42dd859e0e04189866905b9209e3dd8829104d0b8633286da833b0b3c170419983320be40ce4e538eaa20b43c04cbf997e04fc6794e518e8e1efa724ce4901fd1dc641487709c9f19e433183190d11392e72580fa9c9b1db407d47e78fce1db2725c76f105e1e7a3d2c69f0df11d263a487a505c9381607d82e51c0a1db2724c77110521eea723c65d0d1139160a28cba9c8719b416f4e41821201da3bac13f026e335a3a2c7450ee90b6e16782da85bf0b3c16f4e3f8d1e0cb6164832c8fcf20d43f346e18d261bda36ec501025916de37086330db916c646b8949069a25322cdc6430b5d081e33e82070b3616f2202c5b10c6a16da200c40505d2100271ec2e905ee089271dc9f1143a1c1450f4e3982b238de01e809087eb0fd41f183029c6b12e4214480d8f9217543a0c741101938ce40987c7904a1f1a113c31b044e38c617b83fc9be700f46f9478f8f1e20a43d44229807a118c049422384460bac1144e2f8412164c2de4e2d8066090c715c0871c530a54713c755105a1e4a712c0b3016a01d403980f5076e0c846fa4e2384320a52710c4070b4600c4209473f810e1d5c39f87c70825387e2d185f09c3b1d643f8c81d0fe1386e20385a9006e104a70cc02f042e019a70bc5e308b938560f5864e9c27097c3074e118f921e2e3fe878a86670ccc0c0812a9c1f09c404f4e0d8bc6097c308420184020882705c20b1bef00cc6fb808780fa021a04fc07f013d382601b82130b4e07e2703c27b0169381641a87a49c071d4c700c82b0ebd37fe08083029bfb20ac3bb4dfb8ef220b43b04df9902a1ff43ad4df783f21d5c3c4c8250f11201e2d285f0900b201c4024df58cfa08141814df388c610726f8ca1b0b8625d26f7c2050b7937b6157808d04d1) (ReplayFast.packedGroup 6 0x42562ed908920b1384670881f8a12302fc12b9090a1271d440334193832602ca848c27b012602d422a908f804a08da846c5930c9d41962829064a11714142819066a1133a543d45087806e16a420a5085897a10a2196c7af0659420e77083b71e15420613880a0a0ff110440ec47b00a610ac40e8428a0fb014c2208682a0b700e482d4e0f88ee383a83dc6a90aea147a83cc0a304d608e2086c10d1e6541de2cc842ea0eb12e42de842ea0e714dc29986670d2a193a1dac69f076a1bda838c4310d0541be064906d84ca024a835c5e71f9541a6285850920cf16ac2d6864ea0cb179c22e5063903e1d9a830c16d1cd9417e253843d0835417612b8096a0b7032412b8092a0b316a482850578afe14c282ac4650c1d382612180850eb61e2c704505385ae07d2828c5db0be1030e02680c2a08f00ec2308ec7083616ac80590471f95413e0868105060540ee27d84650afe14cc25484a12075413633285aea09713ec74d504988e61e9a7b2c0b31eca02d2799c2811e653d961db8f649bff15a46ff50478a161172061c0c31c0d41160b784f90231410e2c48530a083081c217503f80aa015c181503d88f63a6a81dd01108b940e627a816d1f62046281bc7830ec940d602e8302a06711d40b9809ca06312d424b4e03813a380c042406580860192817ce6b010940b611b823b040640ae1d88284a053159c28b502388d2408a813c2370042025a812c039018e0242811c25f012d408623480cb04ca025280fc243010d40760f5859c84ef09dc11b501b88ea05dc05050198d320cfa80bc18b08fa3b6280ac58d0a6d404e01a82430b4e021c735ce6b082540462f085df0c9d400e2329002a01f07ac2d9500d8c461b24308500b8bc2177c7e550098302193c2f0845ca00f167c209500588c21172801c60f2003184c364862c9fff142c19e81309ffb11d471a4ffb886e3db27fcc2590c1d3fde26f81e49fd311d47f44ff589fe14047954ff39da63d1475f4ff18bc6096411b4fef821607927b6c02d042e3efc7b68ebe9fdb05fc05c4feb8a12193a7f4c17701393f9e2348039018e3f9612f80929fbf107420d8fdf08b93ede01d8fb68d871b0c3274fe38b4e104a7f0c0cd007604247db4fdf8a0a16ac7e54fdd81963f6e13282289fb33c4c7eb46938e6e1cd434986fc9faf02d40df80b89fab0ed434f86fc9fa7164c2de4fd188a211643074fcf816601541814fcd83d608ea7c5c4771f15113e3bd844e9f97128c255864e823b13d408e4dff89e61462083c1071bfd3f2679586330c861a647e3c5b30c253f163e58fc38eba02127e0c4bd01ed3efe2d38437082507c60f884129f7b00ec21f80531f6e107420d80750b5637bc263842c9c2b0ec47954127824e14242858e1504753eee23085ad0c26199c2104fb9891e038a7dbc43f00a601ca7dac6a1067d03ce07780f300513ece700809c9f631dec3b2809c9f5f162c29b4fad8f0e07e27d5c6a90bed3ea601180729f4f07e43c488130be117562d285d49f4b027c7d1c7671d420a527d0c41b1f3f19ac2d74f9d80a600a27cdc6a90be53e6626384289f2f12e42134f95821201e27c9c58f03c13e460658f8e9c6f118c71b4f8f84ae08a27c6c3f903c13e2e0218e0e9f130fe406681e29f0f16142ac4f8584f20c0a7c1c4f30fad3e0623d805904d602e27bfc4f502353df62f98f7b889a146a7bcc021046d3dde32f85930b5d18c67288630820304044144f75903e187278ccdfd09ea3c6408c4f438ed620da78cc0170f4d3b162c7862487e70f841f94e7b805a0212736c043013939761258ed29c6b010c04f4e2588b208da41ec47b00b202e241dc0870002027a417c1770f8220b6006809c9057176c138861e9053086c10e8302904b11ec02c80b29047010c3a98e01013d208623c84fb1cb92036203880c903b0134712481980fa39b23fec4371d891fde2038f188e7f101c39f40e98cee03a23e0c0811cf51a0e23c8e348823101c2084415880e1052209c40708250cae164832a8ce319c434144b38cee12ca377c6730ddd1bb633986ec823f020408f41178102045a08ec0810239046e040811a8233020408c40a180fe028204dc07f0135028e03f80a2813b01fc04e408580fa0212044c07d0111022e03e808a8f7311f47a147b38f821eca3b5c8290ed51e363dc878c8efb1ee43be47698f721da23d5c82d0f55006e416801a8f0f20b43c347cd90421f3206ec82f01b91f563fe883c8f6f1ff43db47d3903a20ea39ec8250e791e9e41587a68e7320ac39c47d1905620623e7c82b0fed18c64118630889f1f4c22747ab8fa2113a3d4c7d5089d1e9e3e7844e85cb1eac172476b8f520b9239dc7a705c903763b580dc80371cec00d473d8e7a006a39cc73900353d5e20384370b4600c47ab4ec780761072370c67b0dc138be33e8e2e9c4310dc71046f58cf61bd237ec67b0df91bde33d86f68df719ec37d40e385aa038a6f7c67d1bdd16f633e85bc8c8319047634f73818a3dc602c847b1c0d1fee40e87fa8463009c11881309edf11040394f6d8f8a1d327a6c58b1dd5060627f8f4c82fb087410d818102fa0c0a775c45f1dd53dae2cb80289ed311e472e4f6788a2115c2994f6584fa0c0a40fc7fd103d3d8e373861e9ec300ec22f84a71ebf110c20d43f387e63d6239fc03504a21cfa7aec6990475)) (q (ReplayFast.packedGroup 6 0x2094214816b096215323a1c47d03163b9a32cc6590e85471e02c87e1238e207c226861a9f2f11e47cb51e5a3ca027a8c8c4b923213e560668f94a3db0cec11a51eb88aa08ea78acf150a35389612b8e2482e301240b8809ca3d309fc85e51e781f2077a8f2c767103e187a8f1c025040e10aa8f0c0530855477e11a91dd804e04c28edc43901bb11c4021848301ba019a75fc4390906037475f51d988a2024a8ebc4f502da046a8eac133004e08d28e9c2711c520222761c3ed1d85474623381531ea1026e0b681b90f021dfc3bc8e010142026c22391cf801a04628e6c25b011f055c04751cb828e3c1a8e4c573218a1d543ed91c1090e41c468051c788f61f843ec881f0f9e153c2a5816b096202e4217826b0b7218820e1c1d3038620928e2c0b9039202d28e1c6e30c4147062b291bf88da12128dec3f107da18b28ddc46f08da371a867c453219d46e601d841e9d4b1ac42ed8ea4a36f11bc2425137866a08e241bc8370ddd4246219913722b9389605f827b2122024c00e80211c4a02d2848c27b08a211547bc90909f93095c11484690bc6024c0108237047609e47e451b588d2099c04a51b387920a6a8d8c4f5027604628d7c03908c63d7a7a7c1470ad213cc7a751ad806210d420850839e16420c88c51ab806a10427b6c43700863db28d4c46508b617ec29c4445888a34328d3c24b010d46962d585ad030214c28d1c24b1d9d468631a84aea33338bc20c4fc3828a127e28d8fc30fe911162388c6d00b211b424f91a1233211c4636805908da127c23584b9088946863178d04a33f02f43fec18b104918be21e8682888b10bc2dc862f088a1ff28cec3e70579466e365860ca247448c04450d989f6119486c50ad88ca42b28ccc46d20fa127a317cb6d08de2dd224fcd0908de346a24ec49f0c5e127281ac05b2069465e231841aa197054c8655195905e1d4a8c9c1910265464627d84790aad3bde15b8ef6a31f0934043518d827a20ba8c5c03d084146268588484a30f0eb40cd82ed07fd461609b90faa307016423d8428a3031d3c3ee84869ccb10f420c4481886a120218ec31d1cca0ffa8bfc47122f13efe01b8fbea2fb00ec210517b8eaa1f6c8bcc433090545de2388480a2eb05dc7365173849a022a64dc45f0831265e23381590129154e2a9898f87761bea4c5c5a70b4a326a4c4c46702ba025a4c2c899114e0d0c44f49839306265c4c48343131d260e4c1898b069e26124c1c34906b6260a8b8c6c50b5d45be7458480a2db00d4043516b88e2027a8b4c433087228ea8a8c63905ce0b440ad9150a2cf056c3668534a2cb084c4b651638fb21212417cdfd1c0211d441751618eaa457e3ed8482a2bb168c2198412a2b719fc33c84e8a05f00d4817515985a607ac0c05157880e1ff28aac66f05bd454e0c086c5095214d28a8c3f10d9a0b7c1c8483389520602400c8331001453e23880a0a29b36d40bb8c94a29711c424151379d16120a89ad137226945266748d0320262fe28a3c0351ce610428a2c02f2287010c033514188b6114c04b913f804208ea89ec05b0855277e2d18a1913be0d3c4e7513b8866168c4fc5139921623ac1a788f29bf7406c3e0cdfb0f8144de89b89750b9e285a89bc5d10b9625b27accf5900ed44d64ae89f90b9a27f207bc01f003a03da211c42309dd44ce2ed846f0f4d3ece0218fb30ea544c624385f10862167c20f512f829a4412896c16b09621542895c24b0be544a64168118a24f04fc27a8118a24b00e40638072a247387428c512189e611b43d5511f898a10a229dc4711cd914d629a84530a75447609b824b0111441e3aa8e01220e021288dc0352185446603980750406413a30ac0390c29445e373854ea22b05741308094a227007c0484ea59d4a022a888c3ed0581207601d843f1039443e12f910d8bc608ea885ce83090944263ad8767010e441e000809ca20b11542298335220704c4880c027047543fe7458410a1fb04fc87dc035010943e600e80230a02054c22e81310466025a837c33502611856234906e8c1b183422a8614a1ef08242de50f58406088234ac6950d2e1172376c3a50dd943ce22f845ca1e3119c0ac8532a14f00cc2d290a6a1df0ea479550ed80b211ec05a44cd80a610a42668072904f0e741ea412382460cfa338c70f061a19c441383d4a1d711243ee8482a1d311c424190b1013d3be62798ef8a13701fc0bb84f921360272873c0cb012943960c086bd0a61438e0198251010d43862378482a1bf16946fb50dd8aca11fa86dc3bb0df943662c490aca1af17643528610a1ab1e9c869c80f0be5434622c8e930aae0eec37b50a989f642a2867c45b0c1d43360a790cb8a0214ca864c4a109524042863d0c51d061e32862c02d2187051404250c182b2408285fc501026142f6085810306051cf639e8756a17711f40c580b2a173060c0f050b78a6242d62f085df095a129432750b39f661f62858c7690fc542be0b6809c8f1b15cc240473b8f1a205a06ec7510fc5006e00d80dd0e7542b63648530a1573a0c04250a988fa1562853c5f11bf2021a852ce83010d428e27a87aaa1430a5405087919c021e4284fc47502e60282738c4071ce14276283819ea1371da43eb4f758cda0b6a3d4cf750f51426620987c90f961e2c3a881f9212f003c0335095848a42527f2c4691fc9) (ReplayFast.packedGroup 6 0x28a616a82d102611cf623784448d6715b42bb8de283f7178c305411da4fe2a7412c81fb023a29ea166c0351c110b2e2858fea823b04742cf82cd203e2a72164c23b1c2a08da08ec2cd023a0b2423285e320010b1e2b691be823b0b2c35982cd006a2a74558811d058e2b1412380870eaa1f6c5658ad4858f101c03e817f1546091c0a482c70e7a1a94020927701723b641358e2b14511ed63aa8b0285971acc1668afb152e2bd46788add22361ed41654a97859a1acc54b8afa952310cc24346b38d662a4255ace8b090d2a4655a929b15620474548529b829a05fc92ec5e324b94a66013812a956b2ad4359c4650d654a5e2f18612956b2ad4554528788a6116c3094ab595622a5e203807d152e446c0a287550e7a1f6c02091c11d2e41c455a4b038fb647021b7c56d08da442a164c2cd0c1a1a94943905515622a7455182c785920b1c01a824702920dba57dc03516062bec571824705961ed404352878c1a0b3454e824305920b1c4c3837913190b361669286a52b158c949d10b01094a4625b864ea51b11f40c580b6a4ef114422c8612a4ab18cc32185b29f9f3a647e74b3181de125a58ec4a10a71292e33f80f506050b367b885e304f608dc012928d006a031458e82cd24ee2cc404287570eaa1f1c3ed8a4b24c64952525cfbf14952cc60a18aa2963b2b749428ae8859b0b341648035026e02143a987551bfa1f6c08b904502d602e423e8b3124c62c7215fc2bf05820c6c112528f8bc6403c11d4f6388e63d8a946c1fb018629ea92ad25519e14a2e37388bc818711ec061527784f644dc56a85a724ed4a262098e8b21b94a1e0fd8a7aa50b169c9354acba4c62b2a926ce8323e139a62248e6880a303340284e11806e3842752c2531d49426e23a909aa07304ec81c412788b6049a78cc0811e311ad618986b4907711c441d47af83521eba186c70f061943e623390f8899b110426650a784a2429a83ac47920e93ab603e8eaca3af04ec8eb524984ba49328cbc4692491024605e8090a2cf16348b3511588ce4452818c50320613d567aa84129d9311f4764518b807a465a8aac463231540762f2901c862f0c5c8aa528388b21842940c4131d16452a93fc5a7203f00d480f527d886649ee93a848292a311944a85279819a0fb41625277a4d62b2a93ace8b082549562d38035049a4954043527388f2412a938c501029e14da937c6a50a7149b61e8829695730eac14247398daa041a359c5e30daa184a1b5c471212107ee01a81fb157216a412886b306d507ee01a87391546093435981fa8e73178c39c8ab108ca1b5412e86130b3e49b280fd01f048649563ad878b24a949b601a8abf155249ae219841324d33a2c870526788ca1b54932c5e30c21498e21990e0a4c313cc2a6525f8c32153a92ec335220204aa734c4f30aca18648e08e690a9d46ae2b3911686d7094492a42cb848e0daa0fdc03505960b1c2d3824d03f51ce65548739006a46ac0298683156a39be21990dd0fb61f147f14739955228a42388035080e01fc16682cb00861ce439e87c30fb246b42898480823b04fc87e8e6f023946ae92f8441086200d4203807f059a0b2c92e87390f861f648d5851322ee2aa292fc40700fe110439e925d808628a208ec2cd0592047239ec2cd059600d439e90faa4b7164c6f7525984d644da92bc5710909495616582c7006607ea40cc4071031157e01e855e86d70b24163814306d5494e2638eb6a4a313fc833436b87920daa82bc24520b10cce27d9056820f14040aa853882030534199405180a201cc080807480a301440278107105201e2927c255066209e411a524d8bc6492e1988238a493099c049524784e238b2922d1f11d06482a72fc04d0182397a921c47908b94906096845701651ea623987a8a47f3d14034523d8a42117286ec46d21b941562f19054a477010c819523989e6146a3fbc24b0fed209e21b8219104e388291bc439115548d602c862ea0d71174787906aa46714040a78f4ca46315b4243522f818a1ff2916c5e3046d3d7e01d8f5ea197085c8fa505f88be417a849c46721953ed60948fb49c2338442095049807a129c8cb478d88e21e32724c475013938fe0a98e9f0db9209e84987ca8f7f13cc82447a58b6611842d746b58df61e941d783928d1f1a3c35a47af81ca0c2c72488268d671e2c3ad80868caf1ebc71f46538cae0b62186c30d0ca60d2434783d50f7e1aca915c66905b548a61dc86faa44f1a34377522588e23ece7d98e7aa3cb11dc8f25223a162406a338c6530ce148862cf84990829487e366853680930124025876aa43b0eb41ff521b8632198c16d436f81160dbc3dac7b50eb1486631186cb0c21485e3a7806292a31b54308409182fe052c4a88091004611440595119876e446290ac29b1c4e0222909c2090509484632f86888fff1da43ff4205840a0882907c38308011e460508791052d48361e586ad0e2d482e0a28088811f00e4063808e86130a541848296a413096c4c4520784823c9a902c153012d480e123814901114806019901e9d7f11c402182191d7d41be280906ea3ff10bc261842aa3fb1b4c3274ebd8a02055475e51fb86063ccc1988234a3f30844121829aa3ef09048d94fa39f1609c47d1517588ea45d28fac02f23b547ce21c8482a3e315cc24251ef877a0e3a773c47b00b2))) (q (q (ReplayFast.packedGroup 6 0x10c465e80bd00aa101c7388119003a42ec23d842b21da16e41358d0d0bb61ea4684411988621a7c3a18789017a101c8e68cf10492016423d919f0856209487685b902d609ac68685db0f52373427a81411e760844407873b1bfa005408c47a9810213e43d447898102024405e8407177a2edc27a8ed5239a007485d87889dab33c412486b121aa11cc8cf8bb88e87020405e899708ce1d0c23d90ed045e11742788ed48f132ef43c48bb89db311ec76c4091a4820242565c47315953bd674a905095ff1d4465e80bd104a1d4402a8aff02fe330a57fc751031639c402a8ef5080e2bfa77ad2db1a192bfe6cd8d9f08e62bfa76acd091a1a11cc84a4e7180aa342a6d5c7c71f7d363623e818b0171349e0a6845b025d32f65f98055886601525d0c5db0c391a7e01c8e5e80ab1d4497b8ba1006202f420392e125e2015400e92412176349c236869f0aca33ac2ed8cbd08fd1a7e34f85db19d51a7e0188d2708da101c6c693130d3d36360188e71132d349e2038da71a52386c2d485db0f863d54974823f132e368202ad2f125c202f420380911daa015429e846d239a349c6c685db21ba32f665e87d89b1b13cc2b28d2d1b1a1ac40a0851b0fe21f7c86e4d27880e36946938aff8bb62b2c34fc7c31c35015676a92f125c200c405e91cd264a01542ed8ce71ce21a7a02acafd15fe369c6c6847d0316161485d8055251a1ac402b8f3302163bd43158dab0b6e15c450853259daa36846d2869f0bb639c611f8e70a5e343ac97052ef896205ac93052e1817a4b8400e90bb25e211b49778482a483007400f80bd02fe052c92052f1a5e237a2970c0bd25c211b424187db0fb21f143e791ad264a159424d929f104a43b40b58189030a498431493292657016475353298502068c79990bd060a216c07380fb0fce12ca992ced51a254b868cf8d189deb163c77a4ba18ea24bdc9928ba1017a4b82993c5a3080a22da5d0d32717414c96994932726494ca65b993278072110472f5325a5b62dd234fc0bd012611448e680910316161485d80250126114c22a855d04761a7c16453238cfe19ec2ad50978492425a97bc43325ee2fb2990c17f1d794c7e2b884868e8b1d1407d531d8d62050428d531b8fb61f14969471b8e361b82980c17f00f54b1e1ca822d0721420e33c84ec8ea3420c96393010ea1425e35885f68ea31d446714e11879635e23e5c6a50a691d465b68d0b0062386c2d4824504221f2c7088751212d4c661d786faa6034b1c841873d26014c5e7788d2ca62736845658d26a6034c4c9809316997b339c5658cbca62f4bd45b34e978fb63a5a98ac05926194c4e9808ce8a62311b4848530f80b211ec986c4b9085e16e48ab5301a1d64c0497790e11a394c2e976874ca613425c0fa5307849246ca982c42f0b722032981c6ad13e54ba604092e8972315945c85301a1d62dca97ec05925f94bfe870844509054bf625c842ea5f7092435892f98bb617ca7bec2490d62051c7be52f7a1d62fe297ac03121214bce018846f21214bc687092ef8fb64bb63e28fbea5d715b462852e38fb61f1470d52c7a5d64b8c9638bf2a5d74b1c68552e989ea44ca96dc5db25b54b9e3e492e59d2a17da971c0bb25c3103420286290b4622da96fd16f1c354b2e2d492caa5bb037c01452db806e16a41228f54a5b315cc6d052d789064b567688294a5a700dc7f152d185ee066a793c2491e4d4b3e01b9090a59b064460c52c982de4b12963c04d258e02ec01c8ea720fd4b1e84192c7183600dc2d38ad520fa3142963d0832592303c9638e1aa1d7386c01b85a9048a1f1c8758f54a597176c7aa52c988f601348418441085616e42d1803704262032963c7c70fba48c483e8c269f0305ac7c052c582723c1a841d083253f11ec94f4f3b84923cea7a0c47d03223d0409952c3886e2e6a95dc4f525754b0613590eca107420c2198aaaa20b0f448828faaa57f3a547d550d58bb64352813c46702ba096c81352bda20a17da95dc13b0a3148162339204a12b101c84a51418afe119c27d815d0a651cee01b85a920ae1cec0fc4b8182de13e42a6478988e6176c2038b8120ae2b2c40740138f12004c0fc5105a5720a6a778c25b066a054488291411de2025a95cce7f0f254ade37389f4a56b054c280812ea56716244194acb81022b2a958c33507254abe2d482450be14aae73f9056a10711ec206843321061014111843725562e6c2d182130c5225b2841c43308622fcc02680bb0072420a4cec9a109822672956c8330a661b4c0c048338a6e20cc29a52ab88662eea954c14303714a9e1e681b89c8b050c66a47758eea391466252a58aaa10ba0c9ce1d0115015602a8192a547050c94d52a188a6116c3084f65818a016441281851ec94a7e33e867f00b210ba94ec17f025d34ce699813d0292352a699cd33027e36c28d4c4650c1a46a4309529b99ae052466852839aca05246bf527f827a2d8a8dfc0c504fe062405850a589ea13cc5c2501f88de11b46f04bcd8aca15c45e6500984c61b543065001806a3fe685284829fd72e5c2b88b8e9d17178c7fc4d878aca15c46c34e158cfa10ba704c26312a1378e232900895f705146ff4af588ca182c22d853095bb11449414ad5a4ea48c2565c4f90f4d2b1627a84f31a812ac627c816f02352a8e2f1827b04712a5e2f1827b226d) (ReplayFast.packedGroup 6 0x1e7a9f1c7550fb647ca9f0d2f327bf030c5b68bf3266633f29eec27b27b709547a151ed896e47b29ecc3f50d254f5e0169094a7ab094484a53d3826e34da9e8c4570a711f4e3e987de889f13e42278ab0a79f44843ed90dca3db03848f653cd832202e29cbd3970ead4f1e31193c6a7971a9428f53c98b121b242328af52192182a9c2c4652709494627e9250a78f1b243064f798832107c22a8f789db711f40c88edaa78b09ec12a833504694f0e2f19004a78311f48255379a6f214d2774c335226e08d422c8ee8a77f00cc9d2c25101161d6c74a93a49db709ec12a83351db602e2836c46920d92a5e1318a96a77b22f42a98876a7771aa47a253b984aa44da9dbc33502d1477e358851e9e8714040aa91de878f0f1c7a14e5f8076110c72f53b5901e4142773c4311dcd4ece7128c1ca76300ec75353af8b4a22da551c25915454eb609e93ab806645ca85dd0bb058d014601d844300a14ea62bb8484a74f00ec22193a6a01b1164228900ca74f413c03953a58b4a41429d1c90711ba07cc47553a18c8a1b629cfc03317e14e763cb9050957b2af455d8302a50b00dc942480d8b4e2032934d2691c354e6e13d8ff0a73311342a753978f8e10524d5c5730aca30624d3c46f08da314a4a1c9a71286171c4d553958c2218342ef85b283bb05fc0ee4e558c6e39529c9c58b14254e461fc858d03c932fe65f813d029233128d4c6d508ca4e42208c0350eaa1f140428413082204d48d45391820e13549c2538f82c2217a9c6ce43071d4e2e2c486c90e654e2607a842ea70f115c0578132a3fb19f48fe53858daa45228fec641209d1b0636091fc8d6715cc35953838aea37329c0c1451a0d4dfe12a8236a6fb442c043537b8bfa14c29bcc50102bd2de65bc8145026e2e0a93fc9fd13f6171c4ae4d31a4fe2da234fc69f1a62050c6915377a13a04c29baccdb028633da8f6c4a1092d46c68d8873f25a61f1c3ee914b1a1546c639f8c6aa25f09e48f6482d82da20b48d84f5da25e3d743075373849a33c29b8c413082246a62cf849923514dbe0708130a00f00d480351df866a477a9aec16b1d793d762f1935c874704fc417430f9eba0b220ffc30f008638d404e81ff07454db65e68bc10ad62f1a9b5c2590c214da62cf9354832700d40a4819326cf1ab477c4c7182de31c29b2c2590589466e131919aa6c7116c29c536188de32ca1d1c0e5074638129afc1e904794d7619a86110da24a3a9adc59f1d154d660b691b0a6af09e49244ab5956a104a803d0071d15477670091dca6ab119474553538daa119430953518d4a0e4a9a7c32907252de65bc8b8ea69b380471a511788ee13e40bb91169c8b3914678534b88fa064405951dd84d60282837c15520dd45de19a9137046a116c8ee44e7810e1d543ed87531c0211c42738e6d035645da803d0070fb54d2613d883ca00f1f1480353478a0e160c7b4534581d6043a9a1c437177d07760a681dca6830b44169823c9a7f052409e8d3ea67f2bfc99ec81f26771f8487053398ad611fa99bc1831ed11e8e1c987a307194cd635492f8902b0ac445b43d9a51a343499b8255251a33c41ec873f04a2205421885e9006a10342ed85a3266a2db40848625080a01e42f882ad043a205c4f7875d01160d641b089cf24562862972d2e50eb5205621a88151a194cde12883d90bd2103431284050b4626a299ac0cd010e2ef477acef50eb54cce21b873ea66300940108072a65f014c216532d8d821b4c0c0864f094212dc7b38497004610a2994c6650dad4c962c58109019a3b0a7c4c8f70e1e24227a2c5db0bdd267e27985169327162c40d49818292345a461c44d0a2d201635588ba8f7b16a49738e1a89cf3b4c7a2806487b3094439f843125e203341fc86ff03460a1c2f48035081a139c2d184330b1e042403c81e505620a9409a84051302264c461899f01160e6c18583d90eb61d5c3de8e950f8e20142fb84150a2215f2273c431019a0fe401a85a30866163c084931303ca3e2409a808b0eae1f1c20a849909de1a140848035082a126427380cd00f2087410d8053096e01cc0108aab149609e41d98f24a62719e433d8734a5ef11c47fc52f1a51a1cfc21b8251177a20562ed8814a5c3060c0a683351dfd4b6e81a8682a587176c7ab52ab806a0daa946c4330e7d49061658132a1ff126487f84829d4b0524752523fa1b6077a91cc1e7047945ee2d485f4966303d45984f2d8a62396e2548e5a8ceb05143548f2c8ce719cc33a861aa29314040aa85369e4b08f477e8f24a1ab3a0c73d50bb826e42aa84ac46f1ff14116108923f24013d562b492389ac709ac716469f827a04dc6b140558d3e01546714f138b1e1cca76acf1321d939c60a78501253912ee82888170eba469a00ac0150975015602a869f1a1638a601a91a70eb63a5412585a320a23432705c1e70042382c03b4d418a0204ca25dc137208903de25d80f68d3f10cc34f4cbd8cca16d2377c6ef100215e25d0ce29234d2bfe2378ba09037056c29a47a988da37a23c4c4830ea31f6c3a1c75524011a7e02a869f0e7e33a239dc03521211a7e02a87f700aa020c2069148823345ec04340558ea232f457f843100aa1a7c961875115fe10c465e8091017a015408c8d431a8a176c02c847b233e10ac8768d410b7209ac239861d2556206a08cc75115fe)) (q (ReplayFast.packedGroup 6 0x2a644608287160e2acc053823f0149029e46082d305a208a411a80a701a9029603680a504e2016454140a580da010414382f305ce28e410f8211005e029414a87950e9e01640318a83035211c485048d785a60b4488740a585e20b9c1fd82d105aa24f4440894d011a035405288d70256245c0898ac68b630b44167893d0b6202344404871910207cc44b47f986b60d244de406d953e1fe454c93f500da21c44318a871566293c21991b0918300f4753487180da2a345138871150e00c42d1926b151d21c6513843910e2293c16982d5007a00a40208a8f21c21f743a78e1890e321c42378a8e90e3289c437c25109cd187e2b991b689cf00b421c8ff880db11c430f84e702da04dc036823f05a60b4401980850ea6477411a406f8fb6441c3ec406d8c3e139c09b8089145e11c40b687531c02027402087550fb60bc417a8111032e3a9c01d8ea700da01bc43782b110ed01b632586390b6a0b3c036887110ea07cc436406d8c9618e42da82cf00da249449081f3122901b6753806d056a0acc4608485036a24b2517c4e702da187c09b875308e2380404e8041105e4894a008a44945311c4514813501121d4c3aa8e010fb60274819816b1a8247c456744e78c3e2a4c5208ad3145e09442734a419526187c238864b05e60bc417a8a29154a1d4c3aa8e010fb62b242738ad10082290483a819e948335048f88a4095a30b4416a8b2c89cf00b421c84e6959308fc515847105a60b4471a826b04692a9609a8e7b14552a4e30f8a930ea62a94514813500660212552d0e315a52a4e2388e0115262a9404e903302d6350483e8ad0954b00045528d4110c62b241b58ad29a830b4416a8d40954b0bc417a907d033d2a4e30f808305e20b4c17a82d105aa2a4c514816920fa067c099845b04aa08ea30fca5315662a94238861f1dde010c5154eef9c020b4c16882d5013a027c0b5826b1dde04ca30fc61f14a64274a038aa51c0211c416982d1145e010c04f826b02c6098411a540794522a4a552d09d15494fe61148e3704c2058a84eca530c3e4fe454948cf88ce416a30fc4710c3e233c532909d08e221ca559c0391f39233e0b6847105a60b5446780390052010404e8e01154b1f64559847123e1233e5598a2b08e205b47368e0110e71f648f8461f85e20bd408881970c3e05b4467887305a60b441678257046a0a9c1558aa5124e24b41ab892890e70b44167887310e22a941a5825710dd233e16982d1059e44540ae8261071a0a9c11a461f85e20bd408881970c3e297409c8a6f02da0444238864b0c7229c4a039061013a288c02093b10b6a057c52f85a9119d501e7008a6b28071f648db4a6b8ac615b44108a6a8c3f0bc417a8111032e05b423882d305a2095411a823b14e209ac22c85d908b602843b38e01103e1f6430f8485058e1b8c2b1855d14d54fd67428a9ea13b38046fe882c9ddb05ac16882d5149e29540b981330a0e29aa514c2f105ea0b4416a812b213a28a2596d033013a4fd45224acf85a20b545678eed16593a1616982d104b2443255bc7570f8e10cc96947f995321fe474280590c5e2ada742ce8528062a7aa02c60d0d4a146aa01d403154e4ff455d873f14a5500e0619168a803192c1799074a7fb0b4c9cd4e859c4a2a7a3fcca9f05e20bd429e8e8503364fec3fc82f105ea14f40cd80c305a60b54549940127fa01640158028a80305bc9ff8a650a7a191c1788825249a20f415386fd14e21e7c5379401271629daa00c6e712754ffe09b836f1cf54ff685d8a228ff30bd4178853d03361fe49fdc0bf10491fe6061856d08da4fec3ed87f9246210c49fe816f15254fee3aa93ff14a53a1654f80c31d0a2acc9fd90dd0fb61d549ff8e2514a54ffe8628a2aa7f7030c9fd53fda4c212c48c14e8581864fbc09a81531d0a4fee21c8a2a9d0b15b42368a2b14a63a1473d4f9d85a60b547ce53f982a64fba7a0c5071e814fde02693b0a7eb05ac77648f191f20d3c47853f382aa4fba431c0532761218616882cf10c621841a18864a7e3099c74e53ef8a0228a29f6c08d02d14fae7da883ca7d310cc5d7400b8016004489953e7886a1cfa9f2c77f036d477e0a391de853f0a7c41e53c583224d22926d3c5104945c692690c49d731f6c3aa90e28f3f1e7c02c862f22e24f943cf80c3087a2ce45b8856d058e3ae42798b6f20be00ac9f34eb980b211ec21585b91d7212c423787e10fb2207c3e78aff1f0215328b8c0590f3e18bc8b853c5855620f28b8d3e50f3e016423d846f0bd210f475c842b096216e49e28bf70ada0b1c8e386e70fc21f645fe881f0f9e2bfc135883d02d6153493084f117ea43cc22f84a70b12166464d91710a614f1623d843d018600b48f193e727d246dc3ed8755218a39ec0a18775278a33ca9f3c47b087a3ae425e8059085617a422f84a727ce326c07c8fd31c5e164c2d782f7107a197c332819b09de14042b18539236e04d485553e98ae615b468853e780b211ec21e842b0b723ae425e85e908be129c64d8fd31c5e164c2d782eb05ee20f432f8665021e066c27785010ac614e409a91b70fc21f8c3c2881f036e3e0457f53e597e64f862ed90a6a7bf14dc2608538a39316642de479f81864f7c3cf8b6b01864a3459c479fa7be11bc9f08bf100b200b48e4843921c233fc7fc87db04a61d546778e7b27ba) (q (ReplayFast.packedGroup 6 0x3b060178ec09d2f1d5474b4dab9b561d5a8a2c2112289477623892f4a2ff1d543ed926283e300c43a787c703e2450a895c25f0bc6024c22e80211f6a08ea88fc30f0c2542262ed908920a1447632485aea21f09140fc510d826a147a883c4c1230543d61e88cfaa13b176c895508184e23aca812c4a308353f26810814b1f91405623b90809e8f10dc7a34fdf8076110c0394fa9803e3ea27e2c14927553ee601980869f3b084c8e94f7d87721bda1d8c3b104753d9671d8f351ec93dee1db82849e6b1c2479a4f658e0227ca79ac70f14413bbe1db8a4a935f26544d7870513611e8e17483df07621e8a776c035272e022a0ffc0351f8a1052033c2a521e9019603381ff00c93a9e02e91c89c9308248e44e3984b6157a70cc0bd1c71358e05d91d09a831b2480a4b359eea182a597c56509e614643f887df23812cb60a590249627167c8aa4b07a2aa157c3038538960b419c6f94afda54214da578c05315df164c2154ab780763b1c20d866b156d2bae2c98fca95af01540684a6f8bc211640298f5f14de122c2144ad3803a3f7a568c50724852b3e1338988959349543054ac78ef238044164abd809a4d2a55dc0530856496c03a4ab78bca16ba552c62f003a417a54cc09300420b22549c57323e21f6c3f78e7f1ef919d6125920b0eb61d6474a87f11f36113433a4a8d9e063e7c7af4a8b827e39ea541c02d011517d67bd85f495031ca47304a7f848609346c54a7d827a316a076c0eb01da02ca2cec5df0b39136e26d911e824303bc0908fb894df419c7814a6b816a0edc0594a6588f63d92249c13f010903c624980f101c529760218e4894b701b45854a5980664bda52ac609148300cc12890a708923fe2438c05908f610aa304c609157621c452088d7122e229452f4a419d0a2bc2438cabb1d0a21c2490c50705a20b54520481b8daa206a438c8711576182401b88d722d2029c48b823f04d624845118a5b04220a545388a459d424cea490cff908de2bf44908e2c946b055c8da4a2b886a43848588f8a92b700c451548719576182446b8f9d0056291451a895b10e2292604387550fb645fa4adc8d714b6192c31c82f305ce10cc22085b30442169c109895a948b192c31c85b3153e0bcc173822100da03042d38213110928d65408a4f145f2adc90048c18186015244ec2d1059e098446046099576182444e8a2f008611c45224a2f9d0a235c48b8a35114a288a44ec4431d0a0bcc173822100da014c0848eb68c1328bc3048a8d1502235c44e8a4e85eb0bcc17882e705ea2af2517ca2f0c1318249954a2f9d0a2a32304c60905e60bc417382f50b622af2460c3ed071918264608609007a28bc527804308e229bc522ca290e97027c700874b146128be3048a2f14f929060c18132945f00ac51780870eae1d3c4608043146310e470c4a2f848609345778e85160928a613589178bc64d02460c03b1455182601d803d0c12288c52493fd146a22762f188a526811d9e16882d502fe05340954609807a294c55d82d32736178c54f93410422358a036c60900da2aea052c4a70a6101b60368767014a0a1c460889d01ae43b244ec89d00da0a1c304876700aa4fdc9f08b12918301b444e88a584d63aca44ec06d050e18243b38055014a0bcc1738a5f27ee035c511821f042218a44434767814a01b43b3889d149e09c4538489d80da182444e8a8d049629fc3b3826b151e4d04237845508b622943ad87551d2a1f6c82892f923e212143528a8b0ac614c425385a9150d2296900806c913b1d9c135860900da09c459a824b26822bac2ec845508b62274043911d000228a456b489d88e21d6c3aa8e950fb617c42f991f1090a1a9459785630a62129c2d48b1290771f6c3ec87551c0220ea3b3ca9900da0a1c517823f113a29f42388767107602843ad87551d421f6c14b81ad09091d9e3b087671c021d5475087d901120a5c0d98484913b01b41438a2f047e029417882f514b2293c23888a50f2202841e48e0114ba1f648f8848514ca227453548a5949e05b4776489da7e6065a304c5b10c11225e768926c8c13029403682d305a2178c11e826b0c123acc52e488b88de2c1a430cf35011118260368a990792029c16985e305a208f414382f105ce0fec05288a510c202a4304888b112e057c6a08168912f0b4416788f111d1222e16882d5026a050c09c812b14a91826052806d050e0bc417383fb0bc6029c54c83c9114a218416982d1047a02a423d82d50c06182422e888b025623dc0a1813917d1218623d82d1059e245c44b889d104a18241a6845d10c2149c0928164914b0b4c2f182d1047a0bc417982849117149c0b44871847e029a2d8c25d014f0b4c168910c814b2acc052825b014d029605280a780da0a1c0538a2e814b01b405288c110e20a1c17882e707f60bcc10f823f04be222c10c82d1059e21f443f83430b61222e5808b05086a43aa438c28705e20b9c1fd82f3043e192c31c82cf146228e412083c9111621c448b88a50c0e16d2460c06d050e0354053c8d700da0a1c0528055154d02960368287014a230412d80a7009a28be17982f105a60b441428234922f0b4416788a9912e22741a788a8814b01b454c828705e20b9c1fd80a5156601b41438917014d24861088a4c922f01b41e4823f05ce0bcc143821f0b62084451540a580da) (ReplayFast.packedGroup 6 0xbd49f0862a906f1a4431581fd106e298474293e105e9208e4118ed2906f20dc0fe825703fa0b4c1688229055608d241bc691161619040fe864b0c720bcc17387291cc216cc112883704ca169c4a148378e520bd42f486248e5318ac0fe8623147a4b0c17a46918c561824348872922d220dc4ad92ca906f28ec8658a868e5318ac30485db214e01b40fe8f910d22288c8658a4e8d23218c559862b0c12176c0fe86910d1b1824346806c8d23429c52f468d87b2294a315c1fd0c9618e4592806d0c1217a43468a4d019a18ac15885af272d1a36592868d14e210e452a468d83fa1a347128a8e8d1b432c592462b964a07f43158ab314e118ae036926b14a916fe77a8ed2873f09c423b8fa483fb07f417982e704410d9e21a80dc809311bc2ed880f0fa219cc40b879b1c0209c44158e0f01420a5c184839f0016151c0248691106d0a4e23785db0ce63804138882b1c1e028414b83090d1a0e7c0058547009220da0fec293042607f4149c29315ed07f60fe82938c1217a431441fd8c5218ac17982f10c82235c2d88917014e33c413582850c0618044a482930b7e07f4218887083fb1e4c3e281fd27ee4b4c58541fd8f261d545308033147a022c1b381fc8b7f255c4b789730e5216fc4bd494985a20b3c4a5894785a20b3c1a4835b128d18ae31585e90c122ca457b82f105ce0b4416785b1014e0ff46788603079625244a6834f12ad2c06257842294b7296c44e8b00a8bf055c71b545d8422464e2388fa485ab0b4416a84f109ea464c56648a1805a3fe244dc89b06862282a1dc79709091f2e3ad84151d2a12643e585f69ce73564a1d8d56882b00d473984149be323fc6f88908a72b4e542024a9b85ee086c2014a95952a04dc54d545ba4fe25429e9d3d31869514ea298bf0a8ab1dd4a2a8bf4a8b3334c09d8cc0a8af16946df545597d604ec5f4545399fe0514669545181ae2304069544f80be043aa26c243048a312aa25c0391311512601c8e9ca87f50fc46d53d3a7a6359a9c0d38119a9511e2369242a88b345c09f8bfca00335ec62481371a8d1bbe2308420874f10d480043a18d1a15141d386ee865f0e8419752278a8a0e9c913544386aa1a3aa20c04d016150fe4708545119924463868703122150f6013823ca87715a42b28d54a87311c454953d18a0214c26a4c45127a11a7e34f8cf69a47352467b81470282348a6a4ccf71afa04e46a4537799e20504661536399be05240a08bfe8abb1144229855c9e7f3cfc67a491399f633d42b58cf0920b0eb40cd49038e0e244a480c90112061c044824df18e1a242a690c143027a348234fc69f1be1285e65f8a1717dd49fe22a93629437081c99749718cf219ec39645d1943649fc2e285d112e1286e93f8a1b0b9225d26f8cc090272306a50bccbf17d205045fa49fb8e0225aa4c0c98117f9173e9bb812a8b8f171c6f88a168b83173c4b885c112b9173e2e185cf13f5015e02b827d016143be34c90ee9d5b176c7565437817620727b7c05302123dba892c10900a6110489253e582da20bc9f2537b8d523be285ac467216a4dec8aa5419a832502aa1acf0f20e53a5e74b911aa86715b467a4e6b806239ac7695431807202ec049542f82e64052a16c69b0de92b4e23c862f087a2b4c02e91c91f2d4c2609a90228f2b080c14243f38b1a061e364853481ef3bd4044407382123e5410e821b00e606340c38a4b210620a2039cf950212033499181e307e60f8403980f7105107f601787930f2a1e1c3a7930883ef178c11c4063805e018a003c1fd000e07daa15c6a1059127ae10982171739166e319859a939b27341a189eaa8531924321850c8beb1fbc73f85f48b9b38f416145c78b8e25b42df89708b8f17342e38a14a84f16942d38d6aa84b0bdc174821e904f00c44135423a116433aa10c471158e1e32a0fc5731db9507609a855ea0ff02ec83f541b88c23d7aa0bc137282d50660009090a80744cca015417905e1d4c8c254158a0e3da299bc5850a0e4cda9ced39d236d4c2e2548332a457009c0995195892604fc8ca4f7da616450a777c315245526e61018eee87b70b3c18a830287af0eb40e5819e85c70f6c17183d68e3b1c747be435386ca0d4c4dc5413867a3c9279ac45708b21a8a4dfc70912e90d161a2835f06ae26fa71dcf651c763cd44fa541180a610fc01d8fb700ea131ca07d25b265d44ae234912aa81b00f412f90230452056406a540ba06642c41634d8d80b243b46c680d6a54700ec21f805300ed33ce0a28cf29fdf163c7f74f658dc63d926a0c4651a8141fe995907ea4bb097492e4d878ae6361a532d29f14c90e661a092a2861b0e64186482b88ee20aa9fac58127e92a0618f8a80913b055c44e51ed8a1247b240ed3f71039466e311919a95bf01b456f477781021dda8e3c473238d41ce22d9072a8131a6c22e51b1886e46c2a03c9b52452284a90bc211005a48046fb8757001e485a729ce5321f550060bf80c510494ff601e905ea7eb13ec87853f382da42ce2388043216612029cbc5a5111d4cee23a807f1c021e9c00890329fdf0fdc7f7531b8bb611cc30e526d827e11dc0b68f190ea6430c0008005207144c6891875b0eaa126474a87db22613c4e1fc8f129f333c0c8dc84511f312b1e3ed8ac70fb149ae2188f94a48710cc98d9178a44b00dc21985a71569))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec1358949085d526e21f9182a5330cd40a692990479403e8078236a9330fc439b53ed83a24fb2553c24f154d525e0a18253011152562ed895b0be151d60a2947489cb19fc272482b978a2f0c4158b9ca7db0e0c9f654939de20662788c2ed1e2150865c38bc3172650845af54918272331a1fdc2e7059e0a1c1fd548f82a24fc2957d0871c664abaa46c2ef05f60fea48bc9170169522e1018ab89ef7080c7bd40eb81d63c5a608cc170d623042868c45b21a1440e2f19102a43f056c90f521984c6486254dc2eb15350d4e1af8352a44f1c0c91348218afe2082391c65d0e451c6e1d7871aa91300847f2444f8102113a58ec4fd163929be22a8a6ea08f110c823507388aa41ca583c45f160d521e23793a8a7ab00cc9ea479f83461e7a3d0c17719750cbe19787a10f6152160ed8402998333bc660813d17e1520e019937ca903399c2c58e62a8ff197c331547d850a08daa3dc3bb0dc1362ea3d8d8b07a2357aa3dc3cb079a354aa3cc0b5038e02e2718c2eb1c6151de53f8c2d04823082a3ac1731c051e863d082d8958f15cc5634e79806239e27bec471006a3c762d3927a80e3082c07c80708ebf08643af4e79842e10dc7be48f585da39e2478c8f106860d6c47a4ab788aa2ada256c45f094e3992252c4fb095a129478e53a18c6e4e82a39c16b1d7551c62f1833504ba48ac11d546f829a05fc92e5103866a09748814eff83063bfa783d0371e0d51b60a39366a8d700c421a9288a8d305a4434533988da4ce2a33cd0728cb343c2b38d089a2f345c2b58d109ccf2fc4679ce6719fd2fae5f58cf3287b050c0a38bf4a877007400f84b7092e115c21452f98602067a272c67909c928564d689b10e0e26822e0c5c113f225b42e48a14a53750f40984ef984f63be25d0c24b073e09c40008ba09f3739fc3f785710d52230c7cd4efb83ae3bea024c04925f12fae94d8bea99e75194679943b185d519694d8c10a5bb013c96e43ab875a0eac05b474981ca0e743a44a5f8542297a391c7230cc50ab618d82ad07f9518e908860c9503197c5405461894e14d28b0c4431d6d195e8b080888ca7195c329545ba06a10ba81fc6610cc5392e81f80b88ca70c1c329479d8caa392a32bc6570f3950ee0a38beea31f00cc8c74f1da0ca3c729fcc46108352b1e2388ac70909468e3548571234548561e481432429420e33f90829f5715c4a1d8faaa447488c8e053d784ba18429cbc4ff0a714df6238937ca347468c9615301941e284438789e8a5e7129c4c9521f8b1a487a969d10b24014b2e236856b2587442c8d352ad9c02176c3d380111c1d4a5e41992ad09421b02935c5e304ba2542928c67f0cfa109a91ed251250d290621c8a40a42f090c90b50ffa1fe264a8f5c2ed05d2067a8edc321064613b28b7c5fd0c0a11728b4c213110d446636a945aa1af00c493d50d5889a17ba814c4f30d5240a284cc4350062426282dc1e9050248b27a5d4251e95403605e8a349eaf0544130855e9dc71a54771409788ce025a100c201046d3c5e1d6819e8ce30e6c3384ef9818a4c040bf802301613bd61e58241052d3aee0a6925c9d5f1b9c7b18621089a16e42a584b1265d2ca61bd929696271fbc3d590d70a352bf61328e9c80e7110c2c2807295ef092c828880f102e38043ae8e0f0002469a560c259201a3a6a553c24519bd2a3e12289de950f0c3c3084a718bc611a422e4a5f8636080c10f47c18f8245d252dc21923b52956238924294a738bc4384a4f846e08e40f583371f9528ee02a80d494731fbc77c49df84323e8a4cbca6b033525ee78b847e92e7097c91647f788661fda4b7c46904be50c23afc04322861d7c707495b84e2203c40b8e9500921f443cd87e110560a5c38591b68977167c25d494d81924fe24a5c2511da5245e88c80b28fcf45bc71043a18a2206ac38183a08a5714ac91e4663863e398207fc3ff243a0ea409740e781ce03fa18cc66306320b7a244c0e7091212cc3f380fc913b50b418986108faf10e4870473f88de495a36fc49916251a36133815d0daa2bf2323c15d236918e6238846f17c918ae3488aa7059f0b3c3158a9e8b6b176c23b87d6859f2aac5608a9f00da0f6416982cf25e6288a167c06d0bd20b4c3488a9f0c96191c31c80cb04ae22742da89970dbe4bcc0fe82d1059e277c51c42d3953e0b4c168868d04ae1cfa346cac1153e3a1417a85db122e252c3468a609297429c17a4917954e1a4654f829d122d18ae74282f4853b1a4455580cd08863e54315864b0c7218242f485af04a23b1c22a81fd11220a749a049498b722bfa48bc917153d250e2c18eba922f18ac74282f5122e295421c90a70bb6293248bc2f305ce08940fe864b0c7228f410b8e8505ea16bc445c5a512d9218e86a91f285ab0b542798b1e8d2301b4555462b955601b47c88a5283fb07f411f80a70c523a140fe88631556020c17a823f00da2274348862b049e00dc445909090c707f417a825114a51cfe8f5905a8d23032c114462b94be093c52d41fd83fa18ac34882d327360bd2394c02d1d5d18ae2f481fd0d22030c315862510c61ca471291690bb6245c39f8f571445245e52f93d714751ca60fe869101861ca458548638d22190441bc43d10e11a4634881fd10c6298412b81fd106e1a444318a61019200e416982d123d6024a431c1fd1d0a) (ReplayFast.packedGroup 6 0x8567418edc841b098c8ce41ed808651d20bdc1770aca42ca00dc435080e00bc021807f0aca437485987db0fba05e40bd87c50e9e46b420991430936085410681ed0035005600a82cc862b0c54110559188da0462406c0371019265e4cb80b2ab1f10c486e4ee79dce4372780c5731e0156366b4958b8f6a4802894c16d02e6331a79dc08d12492b5621980370b4e3f8c1098ad50f923cec67a47818ae648923bfc7810efe1de47009128ab13090c9be5587806a55bc88d5585806e39baac1c0370b4e10cc56a558180664a4aabfc0e3005155f68f5921c912f225c92b4fad80023eb2abdc039291d55e65ed8be117ce55de01b92758b4e10cc93a9338aaeb10cc8098c5ea9af09aca6b557382924a4a524c03514913df62198f7caae329545ea4ed188e23b42ab7c7570f8e3f8aab6c24d0486337aab5c033048615949be55698076110c25193f8a2fb1b54979466f88c2067433785ad22f929f653e8c60a99f0974a6755678e122432543c46904be2a1c0a58094950f11a454352a78ade4a9aab2c1411805558e232819d0cde1b3c29c55619ea62fcaaafc15929e955761338950a9eb119412f9023004253d2aadc15917e50fee17883fa8f4305cc3d05559827a330aa5dce272975555e5578aab0c9d55564b995538042408aaa8c14d2205553e2b38c46aa9b124c8618cbaaa97052c7e35197965203548cb5549827e330a780c14524161d6c3ac8ea10f060f4478045158a2a144446a81d31281551e92a94290a1a18dc2d95545a8521172aa1d06908b955061098cde9c2333c487a8e111aa954fe92a82e0aa7b085c1098b9a90ff0d3c43f449580521254071553b88d250c2a9ccb6902922dbaa8cc5892a3154de2f08e5a8caf092c32b55358b164e12a99c23f20ab167c82a5531828a344aa97c14319f154b60a28d14aa5705140a18db0aa530524677552780aa31aa86cc6b920851ce623287388d5f128486c45ef8d5e16842f7499f8aca267a98ec4f526390ce60a68339025d4f362f093cca26f178c89b55258b1e259289bc25d226d548e8338418aa431184781551f97be3d845ed551d9696030c5f2550f989a543c61d551b827a33d285bc4610d9216349508971216e1842649cba90186324a0c3c589030d54663669460a1ab43546564d959b2a538c6925517819a04247ef4f138de21adc78940b584b202d2028c2870d220142888c26322210b0654b8dac816b0314551939b04f6009416080b501620fb456e817f203154568908b028a2f1a943f78516a2a701f43df91528207042c0818f48aa2715cca88c1452525543e7b08b4aaa1b0a0c0c49440aa1705ac75e8c00aa1305249b354a7848600cc2b8937c9f3715c424287db1f563e6c2cf94a6aa0f09a444855059f961062a81d4130c9d3c5627985651e2a4702a80c0bd045153fe0a580cb1c6d2dee7a9815916f640845c354fd9ec23382a7dc05519c153e69428c8ca9ef169c56a54f58bc62544a6154f38c1e53c630986cb0c593f1e836802104ca178c7e38a98a9df38945ab54d7865207da71cc1571c712ca60ab93f086fb0df45944811807202ec2349197102153563e294d4a23f097c2f19489223d2a1e12f85e329122a1a76bc14b1dad3cee75091f691871ac44618f3aa79b141422e51df88fa4f3276fcedf0dbe477a5bfd4d716fd53b60188ad4a9d7141c9e150d581862f1276fc6b121aa3b7a766c30105f6065c76654e38a02538aa74c5011d35539e2cf9352a9cb15dc2b68c54a6a7178c12e9352a9c7055488154e1a61206e2a6fc23f13122a9aa6ec25b28954f263648971279143d687a8ced079a337aa6dc70511794dc68648530a6174604760522b8d9e4c2a8eac6d504ce2b3c0ae802b26e117d612786b1028e17d2785c255066a4752770c335226e08ec054922a80e300e405d804d1e163b84135816b052a01c40db4917809a245aa6ccef119e93d5e7ab815101aa38da76fc6b11dbd535e7788ba4a063126481854d58826534e2cf8e12a797178c9e54e1388d2178c70950f5879243d2706c6a51c1953460a3813b16f9428e04090a29fc710cc7f14119806a046279ac3391e69533e19b823aa56715c494951638d2a14328a9c7d923810cc6198828304711e5e99a87970e7d36066c38d809f8f0c3c31986431f8d25ee279897aa1d34acc8a986b91cb614ca7d3c27121d13b46417856b22c5256e2b58ef51da21212225cad91ada256ca139050803300642258fa6a99b0914a4a54cba5f609244ad54c98c2e1eaaa63c73f0d5a15c478a542ba4aa49da7d8d42b04753dfe7d88f7e800f16941098006a98b13cc2b2851a8bab084c2ea54c38bc62a1aa60c261131152fe4d58c16a97b1d3c51854bb87960a6a9e5c25f22aa1264234855f0c2604d49e540078bee001c1ad829a89db13bc78f84eca9731d543ed87d6a96f081c9cd529d829a0cd494e54b58bc608f2a20c0c1288152ce337831505bd52c61dc86e0a95f3d8464c4fa19f423b1a701c17708ea04fc70154ad848645b278fc66b1e3d52ae3ed941ea953096c11454a7893246e298fc433263d52966c994a380aa322aa50d1330ea542c6858942ea15742aca434ee59dca034a718ce3115711c6638c86e09e970bdc37e4f3d856e3d2a726c5d11c5e44d237ccf3d28121be23a4c30b0e923932a4fc65f095646e2a4ec05921da)) (q (ReplayFast.packedGroup 6 0x8361f6826303aa395c93c82c5041a104c0e481d3134749747018cfc88270754106826307da395c93c8e47064a393c4768e1508260e340ef83351d1d104e4e281350b4e2762106c26307da395c93c8e47041a09ac1628e4f131a23b427084cb0392074c92e84131fa24e8ca408f370e7a27542139467090a01042dc87e10fb2207c700862122d61b9cabc8ffb16b9104e352859f2a8e45bc2358413090a1f6c3aa87ef0866435a4c6d36d282615ac2b88e79195123b64d083a1939607bc4b241d583aa099c56e92a114e107564c69319074223cc4d189cd038a27840ea81db038e075c47689832a42110c6dd85ab210641a419c84ec838b071433149cd81a226f6111953d110d268e98c89a313c2076c4c18d3f0ad615c46f08ca9210231224d1c4610cc640fc2d68e64931b0e844798987279226ec068867908c255a40e2901127ad261e43f8e3b01a21bec01d82f705d2088472048f388c2098c93244af93fe27943828a00874312bc1d085b390fe4c644f044af8742097430692a124aa554437a8e3b03aa076c4768dbb13050e861d0825d0c1a197c2d98e610b2e165417582e928f90e8613183ed0c1a167c92a86f51c76393c32f9211072a16cc7359279026a51940e981cd029a192425783a111e62fcc01980850ea627444a981ef134523ce4e689dc91d732d42b28cae881f284c4988549140d0d464f7840f13cd0d2e4ed834b13950d361a888e3130e0d344c6435191d60d8c1a889bc91d723cc1a588eaaa570c4c44454ed86a653b4389870b143d53b61a989f50e0e27c29b7c14d26dd533e0a6812e882711fc3ed87550fde1f1486b8f3708250de634c83790db54ace0168035175527f62b889fd093e111c95949fd805a00d45d290a5298e2eca384c9e513fa1c24500435791220d5c453549f857a43dc2e350d79cce39cca628cfe939b15c480f89cd26da435ca09548b9ba2159c6eb546797f64a4ca22cd15027e332aa09c5710ad636f2948c8e9252210ba484c9092ace23da146c887114e0a3444943558ff20d529e4c6fb0dea0ba43198e6093ab132c270842883ab07440ea89d4917322cc45c870711793fae2878fea901b10cc4064aa7850e2a9a789c6231e254e0e21a94eca50716249e446538c8a194a7e0d52b2505269623e89a49b0f1bfc6c3405b80b63f024a1c47912852a1e51a8a86a1b313fc86c4f1f8cfe3c7a7d8c45b1f61460623d9180a683179ca67522b88ca48aa0e2c443293d03ae0e280ea85430a84a4550ef86ee43ba757c4731d5d4ab603f92ac949f4d0452744a588be129290ac24724290df61be8f2a8fcf10dc3f350b588b642d2329c63b28250d3e1a7865289130c1c24445b580fe16d2537c43f14dd360667a8d8119e14d0e0a4849e9f0f18d432186da86cf00c41b34f598a5a16424ebc0d3116526960c58f8687cb0f941fb81091eb10d564f988f706aa275a4d1c9a513221c144d152d98796243a246c67b0d3a193c248848d09d539ae33192110589390602984411c8127064e08d871cd64e0c6b94c718f4231c463e5085a10a32646b4816d1a7142163d08c7b02de31ba4c1ca0f1306284279bc031006a2ce2791d251139125f679b87030e1a25f2739cbaf1cf630da735c56f0ace35c26c3c5771b0e15ac6bd4e039c0631940218b6c9c2b36cc2b38db49c072fcc63280351a12330c7018d069b77519c68bcccd0ae2345a69fcd3f0ace15c46cd4d3f9b4215ac6cc4ccda88a33324fdce730ada4b624eac9d51165278645c88bd0e0222ea4eeca1314221c144f449d5917a1c0c45d49d193b232546da882f1a69273621c856b27d1272681a9085060527063598d0e9377229ca6d88ba93071c045094981886e39aa1abc3571131222644488a692cf3c8c678488991721c2445e487f917622e438788a690fb21f443f88889253260467d491199be08645c5490f93ae270c1a789f2920700d424f490191ee23cc1a188ea91e3260c67848e581e200a2462c8f711ba0a3447243a193a224a44e489d3118a0e844e5436586ca4d0c6dd48ef9e6e27ec4b348ed92022444481890e91d319fc70a48a9879627a21adc35b139a27721adc8a906b60d3c4ea48a993760d244e0489b80b256a443847f98ff227441a189e0912b22a444d834906b62252473cd3f19e10c3647888ed11d223bc18688e6a8cb06fc0e082c49a7f34fcab28c3e93b340bca328437176d271661f954f188104b6165812c930710e42198ba48c0b181434a82e086a7284c507870913d10d161a2898306a627141a589d886cb10e42198bb486bf0d941af89c0868b0ef41a28982971f15b45c74d818ada15946b046b38d663602ad5ce9f00f556a6261842eab4f00c452d55a58932426621e918a9fd715cc7f5417b8b4e08441209098803705ec00d518180b221c4264842e92d310cc5cc495392d2254a518d1811461568e114855f02960352ad0d0cb18c52ad655a927b0aca15c42388cb4972315cc5c8474b80861d2a4b5c1a90e9125a64b4870512d5567e02c90ed1fda035aacec17302864a9aaccc4ff09fa5662acdc6d52479566683384acab2f088c10c843923594d461de9350ab2b3a0c545558980665622ac9c4f50eed541623095430a165412a3ac4b10a9546b621e8882a33b09742308a4f245a1e76010841a8f13432c5ed449b860e1e72166c4390f11) (ReplayFast.packedGroup 6 0x256e935846d0ad609c44e884850fb2380480a901b02d6256c7a9815916fa097cad549d1a3123e2a3e9c1930f4a3d4c09887d3190e2d5401b8435267253543ed47d383261e9410689d102b21b9c236856b08d21bfc2f484850fb21f3c88b89d90fa62dea4e8c1310dfe064c3d28f5302b20834373856b08d22e642e38d250fa7097c54389d11d3e072403d47a5841a1b9c2b581930dfe04c43d28b0915921b9c236856b08d21f4c24287e10faa2cb41e58e0d0e2d2cb66488e13224a167ca358b568fa715ac64b87d3191d2b262348a3504ce2b2444e8a131362076c14589f496131b9c236856b08d21bfc1388ac9248609c4236895b04e236b491191c11a5e1f645968e011f162e923e9d1c10fa64832564c469146a099c0ab889d142626c44db81db0f4627d43ca828f12f11e960988c5f0262064c10687a513b22a1c0638b6693b311b42eb43d387a61eec3b880fa8f4b11b42b584690dfe36448e087d91c021f3c88b8d25165a2e64021809f04d63bc44ff420d88da064c09887a51ea6083464e8b610baf00dc4ec420d9ea608342eb8f530ad62ecc02184392615276621a94d324f508366cb8c8d041a2e8a3d2c19302621e94abb8c9c8f4b33ac55f846d0dfe34143d289d912b609ac4ffc46904be178c709861103ee1a6417049d99b622c2400d912517511e9651a80c70baf08345ba41938bae064c61b8a5517c1064e09881930bae1e944ec89ff250a32624ffc46f0dfe09c490092d30eb63a8477a926b122527669428d9286e31c2c38183708f4b371c52a8cb28baf064c37f81310ad611b42eb87a525a62764abc49e794264c644f449d994aa09c42b5846d25a6256c2428c2d0fb2380480a901b2a151e9609881930bae11943d28bd90dce11b42b586ff090a1f643e7911717fe162c4e8ca13062649c23d2c131032611b42b587a5190e12143ed8755231e45b466f823f24cd1e96019937d047e499cab645d788da15ac2eb856b0f4a562452a8c3a8f4b55dc6cb41938262064c3d292850f912426654857125a51f266d38c531bc2529c65947a5aaee064a2ebcc8d25a62f92106c56b086a010c9858cea832704c4a0991bb090a1f6c3aa81931b26480461b4193a37604c4a098193090a1f843ea87db0eaa1b9c10694771f7230d4616920d18410836a0991bb273e11fc733820d25263b445ed447f84ba178c7ae420d9cce4a4c60041939b2e30ec64e94a71b8104c609880cb150d04c60c98bf3032604c41068037134e119437f9579137e55dc21985a721963f8c5a387c90f8e1d043ee847f08823e54500820b0e0e175a106cc370ad630dc61d86e708ca1bfc4df93928327064c68486ff0262064c38a8cf11a1a093423289bf0dce09644d8419382621c540c987a5019a083448447a58262064c38a820d19ea09343d2846f074e4fa452c8b5c8f4b2f2c8658cb2841b119421990072671064e38a8193019a24240c987150ad608343d249bfa85a1bd41898ac88f4b00cc64e8daf049a4df20c9c193175e432c64c471588ca1b540ad826325423eba0c9c46d0ad6064c0198715049a4df45ac84391d0d1c565d286dba196323a32fcbb3219632720c9c4650dfe1b54704900904c60fb4a1693950cbe38ea098c13103261e946208c45041b1b9c3ff41938f4a34243d2871503261b9c1068cf1049a1bfc2d3825913521b6c4d847ff819a1ffc45e498d8d5a4d0a0c9c7150f4a37440c9820d19e11c563d28db3041a1c5467847a582621e944c649af9faa48a40fb49a38626284a4c6c7ff131a314c9428c36931b03349458c3b2b0a31323d2c131019a08343ff87a5121333d41268259112123f62b895728f4b0334945805f0f4a23f47be90d491fb064c67c47ff819a1bfc98c86f5062648a4319887f0d120b0a3d2cdc11b5e1c568c78e1d2a110836143862b0dfe0832340c36313a5171e8ba84af8ffe445a0c9c24d032507cea398b3a82631bfc143862b041a04c40f98cf1095e1a048c7824d0eae09643e388911f7e076c5db8bb90ace26820f9c6ff131a48940f94131850e18ac37f820d026233c425785a704b21a0412689a90b8e1b6e92a86f48d032d0c73c8bdc8b8f1bfc4d7953f135112be6d98c331c2a36d435684f325664d0a098c6ff026212bca95887e895f04c437f84af0df61bd417b8e3d0c8649542de85c6895f04c437f82870c56083471d94ed03e610cc38484c91f0e54fc2f182591fa2527c6f782a3211e10ba0f9c6ff131a46ec24287db0fba1d543a784af0066463c0f988f1174a450c64744afaaf20d368658b4083e7463c10b8ba482631bfc9e481311376395c9b241318dfe4f24143862b041a486c33c898d0d0212bc72a865d1c8e395c80886db05d6190c34c86970b7a07cc11d80270b820d3409888f111da285c27088fc8b83074c47641f38dfe395c90d860703e613842e041f3939625940f98a0a895f27742708433095d1a0637f93c9050e18ac106921b0d0226348dd84850fb61f843aa87ef0faa242412c85e30f4a1a9432e87150db61a641a68cf50dce36ba3d2c6ff2792277456e860d0c221384265865f0f4a164c2134909826a074c73989dd14261a9437394c51b8108360ea831307da0834a768889019a07240e989a303aa0c4c1f6820d29da22240e981c924ba0c4c48494ed0ac64892484ce671211104e4aa89bf12f1))) (q (q (ReplayFast.packedGroup 6 0x15ac37f8633041a006a074c16f035239f446387b109a6137c3f48a0701d2280a00dcceb003615ac329861505b62dd2329c46d0ad612143ec8e010fb61fbc42a8853189a2f9433b8ac72a2a05cc8a782631816176492c401b957e30746bf8aed190a185400d8b948c6715ac03686ff1a0a1b9c509867b0df63f5437a9229077618cc3218931210a490401386528cef3134a368c3085b711b424087d91c0248ec63640b588da15ac04780b505b619dc3ca83cf19d51e5604c856b018612cc3ca437188f60164373846d0ad60dc23cac03508da1e541b692930286324c9b493828f2b00d45ca84350f2a54cc93d467789ee0b6a1e7c6e7079d13de68284b38dce11b42b583cf80b211ec24283718fb229148e387cf04d616e441e912d085d0b6e05a808f05b624041b8427388da15ac24287d90f9e380437386ff281605cc0b8804b1276453c2a7855123d6487413984f70cee12cc4fa87eb079e1eb2480c6e708ca020c236856b0dfe12143ed875522da08fc44e87b7917a033c220843314010db61318035090a4a4c3ed81350f8a0db21b8c37101691c5e0b993bc86e311b42b5808f24d60dc424287e30f0a318cace8cee86e311b46af84850fb61d548c742db9a0a33ac01a846d0ad60b6c24292930fb604d43aa87c522da08fca97836da012488488c42db806a32149be823f0866415493d42d7ab3a050c72940b58ad6023c37f8591016a0836373819394264c641898131a7924c0205ac46d0ad6023c05a8193006a04c46d295111ab904c601a846d0ad633749498fc1028a04dc09841939ada365c6e080c3028a2ecc016929282632a5c6a540b5811e02d42198cdd1d2e345205ac46d1ada32746e091c102e60514037408f826234240478193016a0626280903c816b064c09880b52abe2fda05ac131011e0b6c67a80b50796091c0c4916d0eb61d5475087db052e09ac9318d4f027a016423d94791fae23da0c4ccf5048e0f2c37f91bb1a7204f402c847b031202243ad92d312b61edc381837104d60db416b94791fae0ca448040b599ea27f401a820d0e2e02d40618d292ade4eb205ac0b5173d1c5e21a90e10fb62b243aa813d1cf50b6e9358193826234240478193012204c416d8bf688ff05fc06283ed2222015c8f481dc85b7023c098819305b605fc23f8cf50e2e407c05a8da1048e0e9c76c8bc08e2f00d42b886ad029223f4223849e88ff023ca37819285b7024461b8dbd08fe33d4a008d9324063a0c55a419382623424098808f0e2e0b6c584819318912c2616d8d1b032633d479f8c0709ea531a4fec0b51b250b6e67a86ff01063cfc4fe83cb048e02243ad87551d421f6c14b826b156a00d416d9095236e10d49b680c121d92ad68dd92571b7927f667a89fd041a2ad405a8da0959302d46944ab588de00d447e49fd81063cfc67a8d931b7a030c35689fc8e2f04c40478717201a2fda38bc1311a02346c23791790fb61d5468890fd198d0b6e98f8de0855b04fc949420d816a369a098c2db156a1194098820d0e2e1b9c04786ff012205fc73883b52a6a33c41e589f517e60ea467883b5048e0da411682ad288225e41088b6c85b70b6c55a87172ab653d45f942db8262083438b86ff159233c416d8cf107961b9c4fa955916112cb618982e9166a4b62584cb0912192b269358ab5841a1c5c5648cf1156a04c4373808f0dfe2cb40488c3f138a483441c87ef12ce4d9a596c6e7165a064c61f4b2d99e2159c90688390fde4ddc9b34ac9956a1c5c047900d17e52ad6098820d0e2e1b9c04786ff156a33c41e582db19e23c8456442db8df63f5498c86f506260ba431982db25b12c260e888bc83130624564c90d13ea07040e88824956b51bc68386e70dfe159c2f1825d06621bec5098ab52a92243255ac1d31179083638b820d19c5291623d80590ad611cc37387e10fb2471c40f87cf0b723d8c217844d28e91c5e37f808f02621b9c2b5871703131bec914818910791c5e5098473090a471c2dc918086d322744d8435d86d20d7438b41319a1a04c4047856b08da4b4cabb8193187527661238cf88f4b052478a4131811e04c405a8d9e826304c40474795886a3a22106c0b5011d064e05e8a86826355dc05a8d96811f023c684808f02621bfc3d281930dce083435a815924d633c41e5955502b248a412f8a8729ea27d474f81c70db91ad637386ff0d6a09ac4b989ff00422ca235ac6ff0d6a33c41e58795245238c44fa4795936e4c644d946b58dfe28d413381571592031c35a8567136e2edc3d182110f2a25e23d2c08f0f4a31924add18f1c4e3bd23d2c08f032608348408bf28baf1bec9149248841b023c0988ce283273434047c131032608340478f5324d633d43d285d70796256c64c8b5d048210d41088a450535256e52a8baf0fa709044ef45d788de364c2eb8b9e8f4b371c6d38cb32b4e2f2a047c20d0326023c6548c99006e1bfc8928b5d086a534c55a408f8fa604c40c9820d0f4a023c7f3846f12b6495c87084351781256e3ec8e011f162dc2047c27108de36f492b87e10fb23a847008ef51f1633d45d7825f011d1f4e098820d1a7e48946c947a59b8e369c6f08cb30ae211c424287dd224a1d3c5e58435228908360c986ff0ad611b410686e70f4a3d4c93587d312b62c244ec85d716ad2c262b586ff191e27661e5858b13cd) (ReplayFast.packedGroup 6 0xeb4047801b016a17f40c4825907850a7e14f8824878749ac6788d0d0dce0f34232856f0dfe0f0c44e89ed230e4d222fec01b016a0eb4047926b19e2343437383cd0dfe09646788465113a0da43198173049a2f722a4c465113a234c296926489bf12c42dc842c87af31c40cc83d7263224aa1ebcc71033224ca1e1d4b723010eb605a856f011e1bfc2c883d709a602d400d83d719e20f3404786ff0b2215bc1e1846904ca22741d68dd10dce27b47128ca102e655f449943ad8dfe33c41e6856f075a051c30a8bbd0a56389465243c3878602d400d83d719e20f3404786ff0b2215bc1d6856f1ba2311427981470d5a240a1e1c0b500360f5c678808f0dfe16446d983c3028e137c30a8bab0a56389464a452b82e648ec81b92a689bf36cc0a38c3326ce1fd43ae93aa87af006c05a808f0dfe164468686e70ade175c50943c38ade1bfc6c78db907a20eb637389e686bb1bfc4f38a13077a0c4c914930128c60af20d2c0351f8502d600d808f0dfe35dc37380b508ca06946aa926b19e21004708834993ea1bec7ea942d16590696047801b016a11946bb86e70dfe49ac67881a504ca22741b4846504ca178c30886bd1c261994807928f04f23fd47958153121a558c34041a58dfe35dc37380b524d6305412c8cf108ca09341b440b58dfe16444e08d770dce279c50986fb1faa0c4c91489db14220d249248cf08037023c37f806d00360a1c05a8469034a0f441ae86e7078616441d6955d0d1a50b417782fb080627d21d6c40107ad0d7600d81a5016a0a1c2b5808f0dfe0d741d680e908f611a42f1825f0a561842074c0e909a50eb600d81a507a202d4143856b011e1bfc2c884d313d223d47788905126205bc665435d803606941e880b5050e15ac04786ff06ba164433b8401114e035401c82c70fc61e14a70817318d90d7626988b313d2035447a957b1e2e24c40b7817318e906962b5835d034a0eb21e7d42d0dea1a7422e43ad86ba1b9c04780b500360a1c2b5806d0dfe0eb41e785910cee137c1e58c7904e228ac5c58441236e13de3f087d9103e1f3c75744df850e100423483d793ea097c44e43cf88d21bfc4f38a13280e0f2c44e827104ce31e21d6c287011e1bfc63d8adb04e2501c2c8868d0802362c4fa922913650d760478cdc84e714b430841a99152359205ac01b050e023c37f80b508ca06a41e8835d04e61b9c935840106a326fc4fa4273858e1f8c3c2828707a209cc232846d0ad61bfc969847b075a49ac2008c31114e4b2406b8c0b088214048c189e508ba132c2608351285a17f471d43ad8dfe279c26989e90dc61b549c2898318160c7c0b78403075a24c21aec08f00360a1c05a81a907a213dc139431d88da15ac96942738ad61bfc4eb80d3114e23d4200931907ae1b544f088bd10ee132c2a488ac835311b42b581a904e60c740d28c1c863b442ca5642738ad606946b641a9850e11b42b586ff01a606a424287db0eaa52b460e8bd70dce09c445e9229112506a66098c7b1ada090c138883b236d02d600d82870ad6023c37f859113ae02d416383c30fb61b9c3aa8d0517f6446c68a40b58ad602d40d2c371236d02d6236856b25a6307200dc08f00da1bfc05a801b08ca06a40d28273063a0f3c67586e706ba4a7c34643cf863a119437f84df0cee1b9c1aeccdf080243d44fa86fb1faa50b418982e90c163dd4345431d879e357463b867719be097c37384650dfe22741ae89b084e71bfc6158c0f0dce0f0c2598c0f17b2034c38b41a5834a389413942db818611ec8768825132e09f48c382ed044a0b12139c08f016a006c0d481a504e612cc16d4273896630720d2c1a900361194047806d0dfe194c30a8265113a1e5437387b70f6209cc1e6863313ea05bc0b9831d11960694486815318b509ce630856b02e609cc8598a368f6f1b9c13289b100da1ec46688c5d06bb15ac23684850dce1f843ec87d50f9e0d7488b890d02a632ea3d8d55d29821a3422c801d11d11e5630a846d0ad6337424287d91c0231b491d8b748ca706a400d80b5011e194a345c3cd121d0f0e2b586ff0785194e12c86ff17f6119444e86e70f6d06a600d80b50ad6023c03686ff1a0a1b9c3298c211aa62bcc34581a90d1a100487a89f51faa154c49692b502de3492346d55d02ba099c86491188d17354c64381730cee100487a84d3125a154c31946778c8e0574133944901a9194e68284b3011e15ac05a801b1a0a1b9c232806d0dfe194c132889d1426334c33b8cef079a18cc0b58e3f210919de132955d298240240ae911908b217842ef801d1e3e135421446538dce15ac37f8bdb182605cc9358c2d079a279c31993190aa624b2319c93b2afa27d226fcd5d08da15ac646817321662e8c12f8039159e337c0b99449240a04d469692a709f21dfa16dc09908ca54749ad938281d31194346401b816a15ac04786ff0b22006c16d83cf09a60d0467586e71426279c37d8fd526321bd418980e889a7100487a89e8879f12cc6ae42db8ad61bfc16d84d30ad608345fd42db88da15ac1e793b2835315ac37f81a91842354c6cb84690dce284c4f3889d04ce43d20d4c56b0dfe06a416d84d38dce0f0e50989e70df63f5498c86f506260f34074c3c30776276c345930101d224c216dcc3b041b02fc45941a98dfe35b460986e708d2099444e8a128037)) (q (ReplayFast.packedGroup 6 0x162c156c1db13ea074c48686ff055a0d641a389d313c619a41bc43c386ba1ffc00d84610dfe0e841e186fb285a0bdc71e860b1fa610f42e843c3917a076c71d43a1a792393c27184d709c20dfc26589d3119628145009211141225e4030848886bb1bfc1ae89a304e50dfe26b84e108310db600d86ff1c761bec91482f705d20b0c7f0822482631bfc09841cb84b2072a1a9c46d0ad62fec170c4850fb61d547dc42738dfe22cc1598131826227720e5c01b02a215ac2f486090396162c23086ff113a083436789a111663a2c2d5827307c20b7477b83a084e722cc37f83530cf2393c72b81810b823d320e5c01b02a23f7423086ff113a2fec74584610ad6083437f836d0b5a181417081cb08ae1a641398135025e34ca0e5c6ff0392072c735888886db1bfc4598e8b05c21a640fb82a705460d4c72788ec841b11849324151841a006c23086ff04c622742b585e90c120db436a8e09201205449508add0b5a3d8425391190e7205741bf8e3b13c20f741f382a7019e4a7c8088e4b166224121bfc679099613848088497003e4fe21b6c20d0036118437f8263113a16442b588b304c6268437f834f07ce0a9c1a8898306ee07da1a8c6631c8e16b4306434f8ad61bfc4ee83531cae393c1d042db83de272a0d7c1af1e29083600d820d050e0d0423086ff04c622741f686e70ad60d7445e82ad93ea068c0ec81c9119624ec185839d01ca0f4a106c20d0bd2182400d8ac308fe3f8463690cb16e909ce2369580841b006c7ee87150ad623cc352813d810204f478a8c4c827b11b4019946681d316b43314081a88a2fea00dc01b1a1203fc040808f041a0d2437f808f01fe020410682ad0aee04f4074420d855a03fc040801b011e1bfc2c8857708d21bfc269826719ce0f444f485e30c220e1c1bb913f27e104f623485e304be09cca7a40ff8102006c04780ff1ae631046cd813d24d633d40dec213242904f600d80ff1882023c6b980811b360f446eb8db50dfe27042c88dcd09a6279c4f4814522361ba447f8759070e0dfc1ba87831422272c4ed834f037903fe040808f0dfe03fc09e820d0a020b6c20090f5114e40f4069420d8036020407f813d0aee023c37f820d08de0b6c67a840121ea134c45380d306a20db4603813908f623dc2918e9a86db050c24f4351986e4b4c6c942dba4d604f2106c5771b8e314c6a791850eaa1f6c548413d81fe006c09e8d01290e1f6c3aa8bf72236344209ecdc718a6561c6f040ff811e020400d8c191b0a35646b4824308de0462040c01b1a1204f4040826508ca0a1c315801b011e1bfc1568351041a14040a980951d3e1b7405f90bf23d60ecc9aa819f1c860c043468cf501fe0f3447b899506c6270a106c5770c2a1bfc9358cf5079a52441068577290e1f8c3c281b902d60b6c5c2816d27f62d7216dccc727e64fec634420d84ca185410680bf20da007416d43518036340209ec01b027a34221a5c47720c104f6040801b027a0ab41a58cf506a2050c5fb41f1806207c21a8c01b055a340468d849f17ed0d2e143862b0daa098c70490090e720d2c56e85e10bbe3c7c33e91a9084d0d2e143862b04c60f0a09ec081050e18ac00d808f027a15dc1a58cf5079a0d441b683d7028604e460343d7893e301c67a83cd0dfe057c47b83d7230e030c468816d17c1127e01a90aa87af3cdc8558bf686db314c6a791850eb21e0c954816b02da4d246594351879a15dc61b8dc71a4242aca43802d0fc62ebc3c280c3210a4aa21a5d26b010107c621a927a82a31b544c1867902c904f660c8d851ad22b9c65d846f02a2158c0b28cf5027a45fc87d416588ca1b541318e0925424dc20a8c03506da546c94940818036023c37f89c10b2205941568d0904ca11a437f80811a02346c0a88cf5079a27a40f88a110d5a34420f8c9a105ba0d2c34c82e11d15054613289a10c2a05448da80bf290e1f745b88c69086a07c2106cd4f17964fcc659408184ca185423480811a36214c10683510276331a106cd4717824fcc1068ca886a311bc203835109ea331a040d1bb1b8e36f469c9459010213d442a835196261f6ca4342ad811e006c66c41658036342400d8bf7003605941a88d01006a42ac0a28d1082cb059404786ff0b22270400d8c191b0a35cc6bd8d69006a11bc45983d711fa0ab467a43d788820eb621989f6855b2a5c0674165811e1bfc2c889c100360ab479f816511fd0ab6047801b055a1bfc2c889c104c60eb46da8dcd18822b140a2803507ae1bfc98c826311fe0e1c306947f13050f5e131835d028a27a4382849e875b0d4423783ad07ae3124603813b09ea2b1c5f080c3168e00c421a848124f61f6c2cf87ef28090f5e01a90ab028a40021d6cc371b7a34e40a28ac72156326401680c3175d0d466e38c531bc200d486187550fb64c7a156c6ff138230646c28d731af635a465d803508de0ab21a4c25f0313054c28084652892025474f80d50dba02ac53840b58dfe0d2200dc01b011e02d41d681891a1a49ac37f90f508021b9c23283508787119436a873902aa25443068b1d0cd640420c4c3ad08ca02d42b7801b011e1bfc9358cf1079a06241328d0d0dce0f0c05f906d012a00740a982da87871194132889d19e20f0c28081531d3e558c36e91eb243a23ec4cc8363138d0f0e6788f1b18e206642a483d68313) (q (ReplayFast.packedGroup 6 0x2d437f8131025a006c5928b271b3e03a42b78d771ec2129c5de881b03b208641118cf1062625e41e581a98e0e2554391897481d3367c37f801b05861b5467883cb13d23d845de82270432259205ac6ff026204b400d81cb0dce064c69f8567138203a418980b50352540435a40b58dfe0c4c00d84610c0e0974a908cf1176e0f2c10c80b5044e25e20d4c6ff138a090c4d840e99a7e06a400d84610dfe097467883cb016a4c6451085e30e1a182c0748a1e8263006c09881ef1fba00f457e82030a5e4262101c12d0dfe270468686e7032507be096813103de006c37f8d0d0dce1b542308bf304060b141b44203825a4dca0f7c6ff02620c4c09681cb0dce064c45e856713821ffc5db821712f20adc72b94ec839704b4686413180360a1c348812d08c21bfc0e582651fba1844098856f13822b8485a41318c1a16b423086ff113a04c433189828397006c143869103961b9c1018193041a19ec0f7420d8dfe2884388870d13ea0d7450f420383961b9c00d812d08c21bfc0c989c511e633c41268272839704b4593801b050e1a440e581ef894e076623091a515e9072e0968c451ba2522c27981a904c633c4019898c8353083400d41518dce1bfc1d0413d88c23ef2096c15100361bfc0d4812d027a181c114855f03a63d6209ec03d0dde13546f9412d83521bfc0a88313025a006c230813d0b221b547b084010446035c4538889110e43d4727837f1222181c1ab413d83521bfc0a88313025a006c23081a3027a072c37388bd03b607640e489f5119624ec072858b055a07bc1d083cb0cde287c24d89d283df1bfc18981db13ea006c23082ad04460e841e595410825072e09e812d06a655b45fd413d834606a437f815106261a94096856b003611841a086d50d7e04f437388bd07420ab450f81db03b207244fa88cb1276039424d89d307120da4145828f136e104c1018314827b17a43048461027a0acc11181cb03de221a159c2d9088619fc33e932e839703448c0805908f610f4acf84291c5e130420c41a98dfe0544189812d0ad6006c0c988b30dce072c15981a9007a15ac13393f113420e1c1a742b3818e088c4b281ef8426085c5d141cb8ad6064c37388b30dfe0544189812d0036072c06b89d7009a07bc0d4c4d3080206a46ae41ef8dfe0acca768381070a272c4d081ef12ca0c6c54d82208567395c723832522c1072e00d856b025a054437f83131166064c37286e7039611b45fd956d05c1072e2f486090dfe1afc159867903960b66ab490672a410ace1a08a0f29da0e1c1c08377038e075c47f89cb13b624c446383070caa0cba0e5ce5712ca10f410982d913ed05462b581510dce064c096801b08c21bfc0e582b306a210042c882dd094e0b6c71d889d079e02346a4435180360b6c23086ff035e1bec7ea942d2632227417b82e90c160b740468f7504420d54aa0830592aa25d438789768567006c37f82b30802164416e8f6101ad0ace00d84610dfe0e840d793192452154c41e8986839715ac0a886e70326006c37f81cb007a2ca45678590839715ac0a886e7032604b400d84610dfe072c2c88f610742035c2d941cb8ad6054437381930036118437f83a10bae06ba0e2c6ff032604c437181c513050546096856b00361bfc0e58151056610042c88f6105ba4ff406b42dd8dfe21fc9e489ba8567006c2b5812d03960544159858b00361bfc16d81af245227fa16dc4d709c2462a159c01b041a08fc1a941518dfe04c40a88400839715ac00d84610dfe072c01e826716522b3c44e860d0b2227740748982839704b400d81cb05663d8406b8223087a221c455821305b310e45d142c38dfe28440c981310e020d7450742b3803615ac2c58150839704b42b5801b0dfe072c2c88a11032604c4459870101ae071450741cb8ad617a4304801b08c21bfc0ea8151087a460c23d84cb079e06be71d81db13c1054623086ff1422064c09888b30e021b8c0e38a0f081e40fc33184cf0b5a1062096c1cb0ad6006c37f812d0dce064c2c884a702a214842968b070dfe0c4c0d7801a84e709641b441af917a3d8406784ad08f645ba0a8c01b0dfe16447b0846102a21beca1693192452227417b8e3d0c1609947e983d30585054600d86ff08c20e8445e83791c7504b60e581510bd2182400d86ff04e60c4c0d785910a4214b42948f61160e0acc16282d905ba04b4434889111320d8c67c412d819e4a7c36784611d164e6c5518e9b0b56009c87780ab02590b6600d8f61111240f406742c58c0e12b2159c4611cae1c8c162837f019e181c8b780ad057906be2b588b3035e0acc287840d0dfe393c723872313960c144f484a71406196c24e87e50e8e0b641e68cdc835f15ac45985e90c121bfc0d782b3a9da0acc15b89a112ca0b7416d41af9f0e395435286791c9e197472387230c9e272c19289e90d32231c4ed83431aca06bc6d842738036072c2b584610dfe09cc2c88f6106a20f0c37d942d2632227417b860b10fe09947e983d3a302033a1e1c6ff0ad609cc1a88e3b08c227841bcc2b324c90d46253846106fe132c27085ad0836398400e82eb1fa610b2139c6ff032604c43718983063e09cc1a8435da07e198c2d68af4868f0ab445e41cb83961b9c2b58346858b118472b8723058a181c1bf41938dfe064a1a3c2870dfe0d741e18313117a) (ReplayFast.packedGroup 6 0x122c50d8028860f066443641ef8b1a056c1f8832f1fee459a0ecc4d9099a11447af40e381c6342a090d29f265607ba071c0e32a7a088c09080eb087a0c1c8248df323163e7c31e864b0b260da42e8858f0d0e13141928963085a150c2a09035123a0eec0ec430781c654f41118121048a25141348307094e459c68743078242038c1838c4727c23772183d53d044610f4122894504d20d040d1858f07e20c944aa836d06c625844e6847b00b221c426d830722690db61228c3f176e15f471585a510120e6c90b8e5106160f521b4cdd31c7233c42db86b112ed0d8e289851111ba0e2c4bb435d818e0d5a197c58d0d9a5262078c6372239038e090912506ba00ec0908e4100a6397c19784a3088609140788f0308a2114c21484db23c612f401480e306c6266c4d685cb135103c62218ab7007639040298e5f1ed6165c2c9932f1d6a03c422b902d06c709a419a8efd1ef6533a1aec03b024239041978f9f1e0611446f78eb4840b476c102432f8242110c08481b309de163c6874325844654f44b2412182420cbc19241ef88f601648c1887109b61304263859303de13b2197c43d231637cc231803d065e03544de432f895610f494f847b00b24cac8c1887109b6131c2c98fcb03de343a090c32501d60484197435788c63d7ca088f02865f118c7b08f030b3e50dc63e8d7108ea13cc6bb8245065d048619284631ebe10fc781803d01d60d5c09092a3098e4cbc2c98fa082430c942318f03087e503c19284630abe3d7c07584c5087e118c7af8f03286e014c01e8a8d18ca164c7b58173024224bc49c85c5126d0d5e2318f5f094610fc781866b00a62acc01e8357254604142638a1b265e00a433e85931c5e540c0714357847e118c781943704162a342c98eb508d631940b990a104e234321aac5a522c90c9619280d713790d1e724842e864b2fcc7b08cd5064a126412580eb068e341a192c353064a33521a9cf5f08a200ec21f8abb083d0c9607580d3087e014c7af8451085212c475a85b90496341c279856924161d4c1928d0c86a308641a7c223110d0d1e27981450ad2448a197d2ad276900662398211005e0064009432588e61f3c3e8854d1f024c6a18bc5db10861efa009d0512112004c4094293805a3f0a147c9c1116509d611f8249289633c20d9c03b1ebe107c2288f771d69069e18b94b300ed03ae6738d09036603ac13a8dc5034e2f2213ac0eb036606c610981b081d703ac68c4273808a011c1cd827481d709cc68481b301d6088c1618213017a10f46f9895d0b3e10e414742739a1206cc1118213087a257421c8b4727c22f2a0d9c0eb224a06ca106c405275d06ce68c8d09036603ac20281090882169445b89f9018210cc61b8c9903bf429c2ec81d4836703ac8928d0901d606cc6288e5f1962084c9238de88367397c0848443156e06cc12285a503aa29a4a4a8c5283ab11c4ac48eb324020ab42b1826b0ea6003c0f38237047a380404e826906f605ac1b981de83672f849f08cb281d703ac68c41a780aa00c452d8cb081d7342410681a701d60a4c19241b1880a088c44541a79ad210cc87540eb83aa08346848315080a169445b8347065e09cc4d4808d120e069c0d881b3126a232407589ee865f169419743478b4a00e4505832f0b12482456a8dc8865f11044fc8433193236f4a1c8c991b7a53645638d38862b00e483f420d9a1207541068315064b0354161431583aa0c4621e830d9be6462c43883078b263e7a182c233045a4fac22e420d888637cc2cf820d286e32045728245292a3612106c3050ae63d84a1b8ca91656110c6f9859f048a52541064305a86e110c6f9859f1ec246bc2318a8d156e164c2cb820d265e4e74263823f205a4a8a145c4c1098e231a0eacd191a12075418280d7060e30dc14591dd168d0c1e12587f7175e3afc71592c119310c160ea8d09060a30dc2199451088222aa182cd0903aa1fdc68042e1887a43b416eca53095907560ea82c581ae0b0e1119168856710f491b4215842a39720eacd091ec20acc16193e103a90b0e6c285731bc10ace159824525a6314c15bc5a527390ace22490a7134d0ab6125821321bd0a4e02a8d00851f290c5ae94cd17950a2e61b805517c109ce11f8249289633d2113c27115fd08366598de108e22b1c54994d91a9d080ea6c8d3883df1a54260872d0d36123422e40498ea60124750881f052507564d58c488397176c138847715ee2e842e1861c82a310f48c14131848a096c4d4412f806a092c97291a6816b0294096801b08c2103437f85910346072c37380b5062604bc0ec805f0076110c084841b1402232c26b84c1143e282418880e70ee61f3421d412f850e1bfc05280b50626072c37383470b2102d6096801b08c21bfc05a813119e204bc37d8fd5285a4c64174860b1eea4b643fc93031b3104c637f80b5014a006c2c8812d025e1bec98c93c905e20bdc17481d50442397ca9e8304825f1bfc05a81cb0dce029400d8591025a11840ec803b0886106c074c4d7035d02d60e580a50dfe16440d1801b025a11842f48fdd11e633c405a86fb1faa50b498c86f50aa64f2434e82e90c160db47ba81d3061a04bc47340b58dfe16440a881ae814b04b400d86ff026202d407486e7014a0c4c7b081d9844654f44bc40a58dfe064c00d8461041a1bd434e80a481d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc3998fd506320e42024c385048a11b49ae81ed162e30f464f8dcb2402012488441ed82b61b341f881ed065d0e1655385a507090e2600c813119f90dfe2b6837e86ab0bec8418efb26250d36021940a82630d54098422f84d2091444841ed86320d32098cd0b026208bc00c81ec845f03ac00c8013026208bc68742c388ea13e409c877f258909d62ed92ae845f162402a84050b460b0c13a8389045e119c28090930a6e126435292e7210d0e260a9819918e23cec43a422f833231c449a41318262006411741318262343a1c2c40504d226a2098c0130032168c2028f53048a26a413491670932105495785db1889004e00c80131a06004c0988d1286ff42c48db435799b6430c5fc41b1a4061eba098c0eb2b0a342c009c01901d6004c098835703620dfc6b382c70fb21f847508245070a2eb410893071b5a3bc412d8d37108e211427c91331b810e166b38039070a41fc64b4385858e1f6c3c3940b001e0004a2b8f2e86ff2c341229125175a00bc1088a5b192e02f423d805921da2094448888714d60a041168a5f030a096c1ed89851b5906c6075813106ae0064009837f036200e483f840508da0e2463d898b152609141c289a8871347043ed87870fb213cc23692ad1ada0756a05824503a90dfe07581310032004c1bf81b0870b096c647437f818e210c4209515007247341bf4381803206c21bfc5651166101445b85eb1176163c2db437988da50621abc13106ab511c07542c5880a0d520f6ca3b2a7a088c20281ec845f54f411184050b4625b2098c01919fa341c0098019045e10142d18130845f33c435882490b5210141aa8213045e26a450c8eef1bda4af44e78359120d08be2d188b711763bcc65e4013858a08bc009801906a71104202913a858b00641628bf0869b0cd41c842c5802603ac00c958b19fd08be00c822f15ae4c9a117c013003203ac162822f069a2f6a117c0eb003208bc00942c588f601641178c3516820914108856523821f84750829504d643b406b91c504462592117c46d25a615941668bac802703ac00c822f00aa101c12285a3058a2f7461f8213006e11d4279801318890b1600c8e29045d0b0ea289326845f30cc9f08db883db168c44240e388ea07b200cc01901d6038c11782c3007a417c21f8357018e0ddc2318f5f1d8e0d4c54642c3845e00f482f80eb01c60064161822f087a462c6f9866b007a118c16281211a3d0b161bb918b0932035471b88ab116604d411184d9165e221c42d806117850b0e00c80e301d6347c2c7843d1a2615944fb843916e508be1178f61058a08bc25384ad087a162c16180d110e2164c7bb904d09de073429a43778aca15b46be422f80322fe400c8d1301c6562c07541ed805a07b2115c439087a163c4fb4019803200f482f801908c608ac7818f5f0cd610fc07180eb045e16bc1a9c593265e1304262831793ee28342e28a0e845f118c781859f06ae031ca1b85650ada2b8c63f94cd1afd001e12480068007000c00495148457006401e905f0032038c075822b062e035471b8135087a462c24c8b2f045d0c5e00c80eb062e038a192c24929290c5e71c843d1be6462c2cf8499045e159418b86b1212e3aac4cf431784465504a928cfa845f088c4f5832512b908ae1888018821b016423d803d08c602f4048822921da209411781850456125422e40e7a12e1b7c4614019862e039c00c803b01c603ac08680d306ee3eda086c0190076417c00c8353062e039c07180eb08da526c2588369103a12143ec87cf0fc23a843ed8e7f289a11ec036810d1dca05ac2a6844d100d0d4e18b80e70032038c075850f06f2034c1a98fb686f303ac0718565003210fc073806d08da47043f087d91d421f3c1b68245021b526c25e826b253e0a54105810d25450dde82f835381a600ec1b481d983b2275a18bc0e70032014c21f837701a63edc1a99411062d0dde00c843f10e216e407580e30e861e4c3ed880b058e48043ad878b1d2a092c1098eb30b4a001c14d85f706e719c42e94317898e0c5c78140e78032038c07380ea8567084c2d2910e83ab084c2d2800f000207e2073c1d50566091472f803b1c82082c23684850fc23a8414a829b07361f643e781090346017c206837301ce547c138950e86e7163c5fe40e7918e2684185826906820f543d787bb24c21dc407342b39ec207542368565289a0aca1b1c6870d250c5e22884288567397c206951f00fe3d8401d8e41041631342ed839f04e2004414a90a10f2614fc3d541d588da4b4c2218ab70aca042472f81d51ec2319a00cc0e301d600641b180d7062e0acc5a6431781ae21041598b3d0ada0b1c45987d90b122d1418b8b4a86d315b4a5f436381d6038c00c80d706c6092c236843d115610e45cb856d248a4b0c5e3802b20bd0d8e125889104d20acc1b184ad0b1254642cf88b3026a15b407b8b9486c711b4969834f8aca2e3a00cc0e301d60da41b18b4d048a10f41a78c4f246612b4606859f09f2006462c434f969a0844122846d0aca47043f087d91d421f3c14a826b06da03441a7436381c60da40758b7708da0d8a1b6d18325de20f21b4c0eb01c6088c1b484a722ce09a4122821312890da621e858f06d2088c109895d12ca159421c8b4486d3088cac589eb12ba10e49f08bc486c7092c273432588722dba014c053091e) (ReplayFast.packedGroup 6 0x642c7822b003203ac2f48609088204242c79083034606c428784650d924a0c93882b70b3e072c24c84a109524044308823f082a46ec66080890eb61d4c3aa8ea11c021f6c68291b721c20734a578b11161e34e42bc82711c1e40540ba8803052e0c24025839d0ed5073663180890ea638043ad881f04e240548e985450b9218820e5c6c908ca1104841853109de115c27e868523c2164c6f141b1803203ac2c781cd0396341419781b121023262197d52919fd06c6084805f0362420464b41b18aca22cc2b291c1118e23fc3ed81d1037e1d544f481b11261072e22081cb08de55b408c41cb9a3611b41d681190aca091c6d840eb99c62fcc67e858f0212072c23286c901d649c46788121056f110406090ed10e238bc0fd4121aab200d4123808b0ea60adc123955902410ade6528d45231a375a0e5c58f039608ae1f886cb0e6e1ccc3428fd504ba4a3c30641cb99e2259c0e581cd8882014c23d80c121da2094438918302fe29ac14086411496059c7f741cb9a1a091c090cf9d18c903ae232858f243e0fc40ad84ff247e4e2a00cc01319d203ac00c8311045503ae00c822b27fa004c672801318be08ac00c80eb002604840e682b7003203ac0098aa1153a05c40e58cde856f27ec21e918b093237cc2cf8d5d02734e7409c8b2e8457004c670805501d6004c0908ce3199e0de462f41ef9de234920e5d40b002213cc2b2807f28062b1c98b417188ea15a42798f4f02e21fb42ed933a82e305cc2798f4f028e1fb43fa8e010f9e4cec3c2903302e202842a785dd0372012c37683a5078d048600c801319da03ac09081ca827308fca0e4121807a118c671835d0272417c21e8b9d1be6462c255812103b3432c644413999c61594115803d087a462c2318df3095604841ae8b5500fe1594279858f02722e8a04bc159012d072e0e580eb002633b400c8ce30c5607bc0ec8af31b22056419780bd21da0a0415b432f9732432c64341d999c60764197833b88da4bd2197d269174507be0758013039607bc67142b7817a20947f78e9883df33842b2846d0fce2d9a0ecc43512d1072e892801980262fb40e580eb039a00640098ced03b2035c0f786cd0b120adc22f84a7087a417c2569043003a115c21584291eee12f4211873707d6043a15bc46d067615b445941ef83de0adc21e8003246e2e7215bc43d246e2e220f7c1ef08da000c15b41ef9aa6355c5c48035086a07ba0ecc1cb039a03ac00981d929f63d846728ccf000705142b6846d248a4a4c78a85ed00050766069832f00763d847db89fb03b10cee39d8d52865f11b439d8ce084673ae48db41ef8b464a220e5c1cb01d6073400c801319da07bc11981ef184a1594279858f10a60cea0f7d167065e04c426d81ef00b20342119c01301d607346728ced0b1e08ca15bc73b1b21072e07581cd0032004c67682b703963d8472f8c2517b213cc2b2807f0b1e0cee42a94031855072e15b8c2100aa2f6403f80531856176c19d916703960cba19dcc21080e309421993ce856f0adc098832f22ce014c26d42b78b1e08cc9f08da4846701f42798565027233aa117c251290507360098ce28397136c098c45108ae487a00cc01319da03ac66f81310032338c0e581cd01ae093ca8341cd99be3d84610822f1aa5072e119801919c6337c15b824f0c56117c2c684a7087a12b427290d904d2224406888710b263ddc0e581cd09d90ade2368c2110de2e62119d4fd003108c633e842c845f0dbca4b401999c62fb466f801919c904c600980eb045e04c45f6422f8026308c128916d0eb63a5482c8d9e83db1f2c8b6413188da1cea00cc6b10f49004e00c81310026340a0e5c58921d1004e009838082732154a014071903e072a024c1371a4234ba009c3890262004c00c80eb009204e405d84671ea6358c7a89431026a08fc05d8841108607b42b682c70fc21f8c750878508f601c20f6c46d197635b427c9427211104e602483890262004c00c80eb009a11b409c81ed045e15b416387e10fb21d043e792d3180211ec5c084b1085e460c2dc84310ba908be1228c131ada509c73180f683db04e41c2824508da4e7c0f6856d2586081615b8c3a83db41bc00f8501273e0cd475e815500da35bc56d8c1303da1b3423d8ff90ac645242188455122e02a494d41eda5a6304a09cc0c1045e2104421932103da30f469e8dcb240213e4a504049809200e400992090712004c0248f53026200640758aa7040a06648428391124e0234468823118f6323c09c8c6e84632a9c7a9846d046212143ec87e31c021e1480a8d6d1a764b146d742319ea615b42254205871201240098f530262006407582051ade327c1bf8dca840b00e4902850102a608c496e8f5300da0814794819f05f60eec1d983b7217e08f40708f0d0d8a49fc330872e840b3d4c01c92050a02054c0368467256a1b7419e833b0466008c070845d0b120812195d0150a8e4ab2102c03923a2054c28084670a6e1b14220840506aa193c80e85bb084a47f4102807680930e2409880130a1e00640758245009201b4069822f11220d041c881110a0205541188ebd066a41bc434889f01c2037c0cf82fb072e0edc1958efd1e4a1ecc36086511062510c45d43918332421443b404988da0e1402481ed187a34f464f8dcb240213e4956875283db056c2c686cd07e2)) (q (ReplayFast.packedGroup 6 0x178ca788e12851f2af42838ee083bf16c412e85e3226e0cd411d802703d207ac1428ab905f60ba41db94712482114c368938d0c25072e82b8e81202906c63168591051d031e97d8271102e1e6c7934071828e15a40b98f07285d012e83e8067087e014c038804b0c5a0fc401d858f1c82031c365941b2a42069c300925b071e3f54782932e830b0c641ca407180e2397c03341218aca25ea038c067087e01c466f803b009618b4314846128363c0c30085ab0bf217fc337858f1c8241f46f7818481d711e4832407180ce3d8422181090076012c0fe862d0b1e420c8928e4120fa06c4063952127f20b64537866f0c0217fc92d8499265e131403880eb185e33d45978135142e40b40138ffe81d7163c0904071821201c467a80eb0aca562463040eb9b62077c64840718b1e091c075831d00e106c6033803b20fa39042218109009618b42c7908303fa33c4063952127f229bc33786010bfe496c0c2d32f098a048607583f705420802075c7311faa0d12038c1090b1e420c1de8ea307c9019e03880c1104a061402581fd0c5a11ec876929f018e042403384410b1e3ccc74d918310e21a1c7f78525084501c60638fe700e22fb40388ce100e203ac01a843329f211c478e40eb80e2338a03cc46d039501c603c804b03fa01c406090172a1a4a7c876847b050218b43148e9b1f9e163436484ff07ee1bf43c74071809601e47a98071024207f431686290b1a1b24232927324e246ec18b947703622f6c61d8c01186e09c407541b18362318a090c07900e204847a9957086bb44047ff4121945e01c603c8f53009604846198c951b72090c0388465192a09c423b862d0b1a1b241099271214234d4939914c80e3340c0389200824301e402586290c5a07f4ab086c90b1a1194938907d062e0484678431782121634220908308ca1b240ad935302622bc44194079a24a019c03c831717e10d4e83e8c36865f11c48e084f3255a1f6218bc07918c601e40d8d0811a0901e60d8957100f108361258071010d06c603c8f7d2ae901e68928078825b12bc80d4079825a019e060810900961104876918310e201e403390f7096e18b434386350b1e2c02096c1b117e5031e314804b86a63d84063820d00960c5c83e812d19cd0c5e063804b06a611841068a9f15f22b4c197420d86a63d841068353018e118478185ad00961bfc21f941b1cbe0d7401d907d1c8204b40e587c904161a2492d932f09820c5c716827112110c5e6248571062d08361a980c700960d747b08e5f20fa083405a8ca286ab091c4304353818e012c83e808e865f02d46cd431d9c4e480215bc6bf0c21083605a8c412102375a0efc24314b210c415b41b38bc6097481640c7818e06cc67440c7818e3d8402581df018e06cc1ae907d041a397c5fc95891956562c658420d8ae215ac6ef41df9a1606ce063835d018e3d84063843f1cbe012c10681df007604247b7907d1a7e0c746128309184e1aa424284f30fb61f643f787cf133e12647488f5f036613ac22884ef096247840ed854b0b2641347b2431d84a200cc871937d0eaa32245818c8a841b338c0efc20d018e3d842218e5f03be012c206824520fa0c247cd8c490ad6017c2d2939d2a1d0c26238846d17c1083606381df00963d8472f81090066468c96592a320fa082c6548ba11bc1077e0638f611a0e012c1228bf3240204be2d292bf0eb5031e892812f19d204bc670812f17da031c02592ab006a10cc8ae87c70fba4ce483e94a2825f04bc063804b03be30e483e831d1b89077e09780c71182077c52a8be283bf00d4063812f1182012c83e81df24ea32c20efc243149104be0ef812f17e107b613884f683bf031c097804b03be41f40f680c1041907b664c80332595077e063810903bd04be1a980c799c604bc01c80c7239a04bc7a981ed1b9e012c37f8cf10d5a3d4c2db830883db04bc06381ed00724732184c0c7117507b609780c700963d4c37f8cf10b6e2012097cd0b00960cbc5f9812f0b16056c0f68cfc825f0c24097432f97e6012c67886ab025f04bc67e43098d52341a0f6c24b0b4607b215bc271240238b43a9820b1c0201dc0208e0e84570fa41ef8302839b10a48f188e4825f168c097404ba0fa012a038c0710eb5012e00c804b018e2a1a0e5c47126c103ae10981772141012e00c810900963d8401d95210886397c2d585ad27f212640e68ced01d631546238a7914ee313c597813512523334165910281d7072c951820b01d632e46f3956b1bd5073622181090b1e420c01d93f92a4216b42d595691cbe4a8c029925b085a478425e84c508b24ec432786b70e6e1cb41508ea91faa4d7a0d8cc6521023432075c46f25a6491c475404b8096110408481b101d630f462381cd018221c403c85b9041620320e6cc4714aa2f9a075c4410212162c841801919da17a4687860901d611ec06090ed104a460ca868e9b00f20a040c289b924d63ed41ed831b130a33ea075c0eb1b96420464f41b180962ff40258ced0882343c0e680c1115610cc0d841cd81d606c20e5cddd2102329a0d8cdc32b163722075d28514aa32e2025c019009603ac5f88175934e490a025c0190bd203ac30484410212163c841804b02ea119436492830b3e072c24c84a109524044308823f082a33820bacce101d6163c6738441086627dc2b28ce48097) (ReplayFast.packedGroup 6 0x454c5b8435d829a0fb412a833503ba0e34334835c85bf122416f807da14a2d3c24a807d16e10b7e244814d087a0fb412a833503ba0e3433482df05de122c1d1d3e116e508ce1198b5e80fb01f42378565238212343ec8009074644cc5c3449588de11842f19219179a00cc246c4850fb61d542498b6286bb1b5c2f3835c8917178c19a95510476115c0f5950487232cdc315848909162d242ed8391168e123459d8ac7091f102c59e448d8c56122459b862b09162d242ed8391168e11e412a8335087a18bc7cb91e300ba472411d439180fe54548e080110fb2502c7008b3d1fd245ac59d826b0721122e230848b07ba2d1a245c46f0aca13cc8e087d90f9e178c90c8b4d222e1b9c59d854f02d605cc75d8b3c8913122c59c840b0911122e067850f17d605a4247848d09162dca246c8690a1e188c7f58867145a1232247c50f17d6033c0b48b3d0ae6219c4348b3f144a143c2468b490d6221ac39285b6891b11843118ad30b21122e7568b688913143ca9c846f16e21594ac0440f88f253aa1f3c07d08de500c004929287c3178c9b543df9cd2453a171d251087502d618b83df016a38941714357904a11ec02c849e85c70c5c1ef80b509160d5c3cf82e3087a460c2588871246a12740b583e10aca33621f0d1b70fb233643e783e086af0b8c287835728aa09f45fc8e7b0ea61f3c287827d087a460c2589235269205ac1f08d1884fb10f48c184bd10e248d423d8263091e10f4438924d107a09f424443578c560b8c21e9183096e48d423d929f0a1e0d5c2b885730aca1acc6c1843b23350d5e315849b05c610f48c184b7096248d423d929f08de12349a4816b07ce02a41ab840f1a310f9e66d8145218a12543a98d190f9e0f9a24dc2e3087a460c25b923508f64a7c23789ab17f2123623082630876106424c900b090a401430987db09e2145a171c43d10e216e491a850f018a43b4135848d09360b8c2b28d1885c750042378bf9005a0b8c949448d818a43b4a00847b21ee3924246447f88fe4d5c0cd449f88fe265a24bc4612331122e237850f0916176c3cf843d246a21c424e8f7317d6125c8db89ab1b0200b475244978fb61f643aa8496893b16e441e826b09372bfc40f87e10fad125e0b5850f1cf63c646088cbb1e2a4b32245c50f1ee610f491a918309622fac9a4816b09161f5c24ac7db0fb21d543e78e7b07c23142247c19b05ee16f48e4848da8524012245c47b08e910ee23085ad087512262308fd32392183a23fc2fd01ea10bc2de91c92a8911d65518fb5278511ce551844d82524f0a05ac0b5219611cc130855f026a10f46f9918b09320f5c2264473816a3e44239803d08c6143c0b1905c88e718ac05a90cb007a118c82e8135087a462c1e98499089b2cbc63443d7887a0f5c3174409807a178c7dd846308f2401483285031f6200940f588e90c9d02d605a839c870b10f481240b5816a432c1c28c60816b02d41ced0cb17a902d605a802d08de432ca898c5c83bb053495840b5816a176c315843d081607742268be1087209542b290dd08122f9c2c7884b073911362ed85e917ee01fca8a8439073a3b1442741dd8c56102c21e90cb18d201f42ed83ed03460d0423785652a2a47043ed87e11cfe207c3398a7b087217bc0ee440b887a11e431784b90b0a3e5c928801d00ba3f4c2de841d0c86114c7b48557031a1bdc96d90bd1d6110263f0881f0fb639fc3f785db20524eec7b184990b3e09ac7bc40b58a1e18ac21e8409081611841ee90cb14a22f8410b84390bc64d5c90c919d0df62f9c05a86e7054a257a205d0cb17c5102621e846f0812098c86591f30fb61d545458c5b0bc60cd4aa8823b08ae478a1eec461087a0f72204d0cb18d50b8e09f8cc883bb17a42058409109e213442486250e4a1bfc42882e30d4e18c2080c3ed018a05fc0ee8057217a46fc0118100844b1a1c112444b8196517a21dd0112a850fdeaca87d687bf0c5c1ef8f7307ed109613d840e87ef10941fb4427817e3f6a212ccdd246a346c86287550fb610e491844138d523c52207c56508da1d4c3aa87cf0fb6563c1b64357805a0d5a1fbce2517f50fae062827b04aa3ba21f4c27b2736009405843e788da15942798ee687cb05347c943e188da159493043dfa19631b21eec47924a22b4a1cec56521ba21341ce43db887a18bc6f983d79f2e01747e943d59be62bac8c543d38a0e11e4928906a862f0c5c5b543c788d23f1a1e1c47b00b212f425c8996862f0c5c71295a0875b13cc99d43a588d2552c81043a18bc62b421ced1210fb50c5e18b8bf0872b3c2c22d92988723053412a9176863b52dc97e4317862e0c745d2814927561d543ed8bb307222e940198bb31d4a2ec40a493ab0eaa1f6c1268395175e2ecc39f8bb50b0e11e431182590bc6438444888e3086206fc78991e3282a0b221cacba502921ed49d543918c3e2e3218ec317063a0e441ca86da872f09640fb4391863a0c5c7b9846f07220e56a5c918e8723357c47890c6863b0c5c18e8c9d1b5e010c8c794bd0ead0e062c28f68862f2dac18b95a086f33ae43eb4317863a0c5c1bc831c862f0e043eb87db0eaa2a2c54b831687033dcc9f08d6a863b0c741c043899c021f643eb438582920dba1c0cf731ad90de6237917086df52e473d431da18a1d54a5543179ee632ea17dc46904ba))) (q (q (ReplayFast.packedGroup 6 0x118429b853508ae48f420b9250833f11849498135094e14e454a923c825b2704a2a9292810311842f1921922fa01e40408d1710c502060168079252612143ec87cf010233146668d11222e319a086c4610bc64864086935322fa0fdc253905f087a0084a1d8ff12682419c1358a5114ea295c536812d14f104360868c490ad6313a03ec25507aa00b403e82cb069a3af48378f43076e03be077819e869b32ac6ef834d1af90b2e9198255029a45dc13580790e9632aa03ec33504aa01e423094e30bc64d5c90c823b004e00840f58fbb00fa270494981352206173c18082ca80fb0cd42f1823b004a01f4aa8845711d10f561ea8c4b20de007c82f43d584aa538c533807d081d060603c83df03020fc41ea869f10c50f5623082590bc6057c1ea43f197f2118412c85e3081e057e253905f02be00841f8440f86d204320c0c3df081e060467b807907cd060603c846104b2178c209856307aa11d4489918f0eaa1f6c2418431094e417c25684e5004216b42d58181061e14c223ac623216d0f5603c93e307a9104e0168079252612143ed87d90eaa38041ea8a7d008645ac1358ff10042417a207c41317f2158c23082590bc62fd4253840f20bd104e2098c0917c631448ba8e010fb23b72209c46104b2178c08684a720be162c207c021061e3ec429843f185920c3c9cb43df80f20f7c06783f1081e104c9ba8862884b0ddc6ef44138ac6118412c84130a022b04489824d1122129c25685ff27a1104e6c386b317d6188ca34440f805a01e4949937500f212143ed87551da608fc0169293026a11841ea8501094e417c8f684ad0a72007c01085ad0b561af436e912f25f2193a1ead18f07a90fc61f883690a020fdc56092eb18350fdea728c190ad6307a1b4c36918910fc61f88c1b17c60d3462843f184b2178c08684a720be47b421e84ad003a00847f8823b092e0cf4216867f20cd0f7e1ef9233203e2fd41f3c24d09cd0f7e91983d5a1963242086cbdf0872010c5184003800604345b343938c56102a18bc47b0322141c41e856104d6470a0a0c371290d0436086800319c10436001810d02810a2e6158371184d05c61f886bb072504360868171041311ec02c843d23060f0c06b803d039905c691a810d0a1e27ec0b882090c52006437f8591087a21c48c18df3231627dc92d828b00c22592104c62b253e11ec0b88127807a408c12f85e314e23eec0934171821a11ec28780d72b3e06bc2308171087a21c40e1c25d04f906be31480190dfe06c20b8c47b2b3e043406b850f13f610f4438918302d22fac24b84c110cd04360868171035e48d42f4862908f6016494f850f0c56006437f85710d52070c18b9229087a21c48c190f7041212f431a864304561b5c50889d51c750c5e23d80591fae471447f808119ce0dc43eb41c38a1e4d8c2db8a110386242a0d7c171246a11ec02c8fed0bd218a428780190dfe15c43549229035e16dc23d80591fda4a7428586d7106e18d487b41af88f6016450889d5035d05c60b88317185236a41fb8d2a862f48d418b43d388c2178c12e93c32846422ca7843a384ba09f480e434588c217848059522862f11ec287843d10e2460c8f184b705bf4f0ca14850d21ee1a84a5a417199d251bc0b8427d9c9238bca79417188f601647f6929f0c5610f4438918321ee38bc24b8209097a131426382230c6a44d40ce862d1d520c9c79941418006432c62f40b584be1022004c147082605c2002ce0105bd000e05a83170012389418b80b5068a00240a08f73000a2d2c91a8b950012143c13e8bcb00062f3a002d23502823dcc287827d0722143c5bc90a517220f9c5e48b87172605bc85d8005224e1dec3ef861e87232d243cf8b3c871b11ec23a9348868b0c5c05a800902824f140048b751ee611bc5c8827b04aa2a5c8bb8345026a1e7cac08b3c868b2f245a48b9300661094861414196ea3dcc0a0879f16c9050623d934908ea2dca004c00916e9002e019951280130024005844b04c23d5c2af813502810a9e020862e82830504315847908c610f47cb8df3231649442c990651f9505068528b9108de12143ed87ef2b4a1462005c00908de18ac153800b02823e441a28391071a0e8a1a2c573068a28cc21e8f970a0a0f521c6c4850fb61fbc73f838c874753bc5c58ac716f90e461c88b5e871b3b7c1c6439197262b1c5c34141801218ac153814100150d1623c85631fd63b2c4a1843d1f2e1bc41ea414188c618ac21e83d32315002e1a2800b16ae2d745a88b5f0d62050478a400b868a3e445c8846f0a1e12143ed87d90fde002ca688d2317160e3698e8cba80172e44852850f0a32146c24c918b08625084358800b1716502c67a4345a9fe2e4423784850fb61fbc5b48b7116ca3d3c5b942a787ba00f457e8fdd0a1e058c7ee8b9108de12143ed87ef1fba2e4401e8afd026a09948368463279616b40ce843d070a462c24c8b2f0a3e33d435282a7148e0cf458242a783ee0a9c1a242df82e60f7c1d640098c5600241c8407d887a122a004c07d05be0e8c207838d0011103e1ee807c8747103c1d1438d8ae64f845c942df881601f2004c46f091a121400487d916c64ba45b9407d85be01f424442df85be033c244838d16e22dcc0018b64871b0cd412a8b910a1e11842f19137243208ec9148591040e20fc45a88b10c2e) (ReplayFast.packedGroup 6 0x178c16483ff84be416c23e8059097210bc7e982fa87ef02f4806847b07cf44ac41242e188e211b4a5240ff8c5a03fa024c04905c233aa171c46f08da369a0e1c47d1b1a3da497e8453038501261718e2500910b2e31186c9278e162430892a112e214c42ca953680930b8c024810705950cee237846d1bd50b2e001804905c60f9c165843506762fe468c93ff24621f6c3aa90fb028633dc9ee8cc886770cec9f38bf685970b2c7b98cda85974f9c0188f71018a0b2a1f3c2e3261e000a1efc46507a901260248e2505c503ce02c88250786265c217820701e50e46634846d07210eee0a590b887234244635434d9b564312165d311183101261718049000610d4315834d05964a147b9831c86df12e42b0431d99ba111486342cb86de3dcc1658d7f0b4e10d4a96902e85973dcc018831d08f60164237929f26922a8c9cd83e704b2416c1d9820723c610bc25e84cf09920b2c4e08beb25250dbe6f28f731afa498c3ed87552a6243ea1a6c2e30092000c018834d17f24a1418e8e6f18a50c7623d831c869b4a1462642e380060b8473c8c6c85c34a140014049800601249f38031086a49a462685a91c364a243e38c530fba48bca0f8c1c8093000c9f3863925e9000e024800316cd0b0623c903b02b201f2001c00300923382085d2731b25000e08593fd0005059601e8acf0bc6097c0938e9b1f7645647d8400382160594024800308f6016401e84630c5607646d1843d070a37cc119c2e3039907662f48310832f050400c410b82160594024929f08f6117c31584ad046210f4acf90ed107a21c410481c9037e164c0c0904d106505960b293fd0092000c0ec41658092057e06882230872085c8d6410b8092000c672407d832e042a024c04900fa2daa083cf7307ee49cc1f3407d8092000c03e803d20be2dba03ec62b000601245b7807d020e0d345a7410782be117c21e84a7095a2a942cf8165033e21c48c1925b097a08c47e985931eee166c41e82eb05ee3d2c826819b0a02041c9e8904307fe158c31282bd1c7608fc5e9939d17a1067e5b08b5316ba15b41194165969e0314170415f966e057c1a68b4882bf2d2c2f48f73072101f6315804900062dbc03e816508be10f482f84a7095a0074010943b025a2dcc12c85e320ce08ec9a0833d02bd05960c08b7280fb01240018b6f00fa2ce45528b7116ca15b4117407d8c562ce403e8b74821b2a945e5407d80fa48cc22f8b63087a417c25384ad003a00ac2cf810d1a62021407b875304a620bc67a407d8bd2117c23c84fb0b023c3c76584a50a62413464d843127a901260248e250092000c315807d19fe318c6828f5b008605940cb8cd3281634020cbc1530a0247b42338479097215fc56890f91d9641dc83941659eb611c40859085071239b2085c46708f212e427d8ecd10420de422e88350776516c0cb82fd239101f601e905f2196319a024c0030c5601f40cf8bf10582341494f810b07be0fc4024816506de104c20791a9270a441c39c4413805a4ffc09b90ab1b91103e69c81411a790f9e23d805926924e6c54b9357040e4e240cd436f88de35a46b7837123e50596311858902c90126232846f08f64a7c01683e7009214048f6845d0bbe17848088e5b0d9e49fc9e8813525290126024836e87ef11ec9a48aa31f6a3a6a1f3c46f07ce357a1f8c46508f613ec915882106f24f3422e9011032a1abc37b43df87e20fdc23791f30fb61d549ee83de87ef11bc01683f70f3e371467b856d02864a4a1fbcd6b1abe094c27343f188de01648388821090606443ed875507bf398c73d410b818a2994a00858b02163b0c660836e8583370423791f30fb61d5473d8f731ace4f4c3cf8143058236fa1eac6c90c460f821cec16b02e620846e343798afe46420cfc07d2b41048e1de91e680fb01f4001862b033e048c91a8379069a0e721dbc2fd25a10e76016845f071a3dcc21e84ad094e08c443891831eee164c41e8fd3097a413417582f7268a066c27781070ac64dd4949438d88de1ea21bcc62b17f20d3694f847b1d360e3412c959a8247067c520812285bb460c218933d2939048e91a8f730bd2117c13d934920be10f425684a7004221c48c1859f0b36164c7bb904d1fa603d486d82eb05ee043c0cd84ef0a024f742b1858927be048c1ff8625046a38ec11f939d18b108c621e82dc833f067c91a82311a250b2e31193d88463118423d805926923dcc1c6847308fd067e0cf9235203e21ba0cfcc4d0f3e3dcc60b407d80fa000c315819f21962a941ee8caa833f067c5528c66833f2a940218471033e0de44a587530eaa38043ed809d02d60e4c6bf90612752352c9a38de6833f2a945fa407d800618ac03e807910de0e72077cebd20de09e40774181894e417c21e84ad0b1650ec040412d8cfe08c2086c15b0b16139494b8f6715dd033e21e84610832184c93b9251201502062d585ad094e118427290e520cd01f60c0807d010204b4067834d08be04342b184a720be10f4256801d0042493c2cd86fd033e189491b419f8d9a0fbc39890431eee115c215412d9a26056c086856325e6129c82f843d095a13947b3801d15de4cb2086c079090a1f647008cc91a3245d4635408184aa01e423085e3243204340168081025a4d4c36a819f0ac60b2c09a8e7b0eaa1f6c2418431094e139491e85308597)) (q (ReplayFast.packedGroup 6 0x2cc020800301f60e3416640fba46a02cc0208d0281670104001828701660264068959700822fc40208ebf000502ce02080030c120a1c05980fb02be0344acb415f8bc64a7c23d90052b3211ec94f8041000611842f1828703e60104001828708f6088c10c929f07ba269c21c815f047e416c241843d0fba21c48c1895d1106478c3a785bd1fa612f431680d7245a01a431a80cf1d523ccc07c819d0e420c9a0afc04100060a1c02c85e308f64014111929f08c210f4438918312ba220c49f91e3092212f431680d70c020b7c20c959f0956136c26382811e660674754832681f70104001828702be178c94f847b200a56642f1847b253e11840208003050e03ec0f9c25d07a607cc06b81b106ae1b2caa1861283e7097482d85e308f64014a3794290b7a20da07dc04100060a1c02c847b044608640f980fb08de11b480f8cf51d6610e40a4921504d636147eb843d11b107ce2f1847b200a4a7c230804100060a1c6c680eb15a2422c281826b05063cac715823f284608ec309862d03d61b0a07dc439008207cc00140b3816601045f840b3816601040018439005a090c07d40b38082000c9398479044e0a2464e8dc100b21ff424680b3087208646b68d3b02d60514ac942898082000c23782cc844f49cc016804100060a1c06880d700b241c468290e1212a1f6c1238755010a089c9708cf2844f54a46d641f391420a1cab640fba3763fe2024d2e30f1901069428b750062012452d80fb00620124020828700aa0e42020c04908f207cc21a80310972209c2d1821900824c120f9c0fb03e601220fbc6831f2e01042dc8e0f20c6089a0fac34f17222f020f9c2872a4d03ee94280fb16e9017612f805c83e3081c164417b84ba4d4c82d8fd2822f47043ec8e0104e2405491181f280bb178c012805d047640ac91640ff88d2447a07dc049050e10d407d846501fe045c0bd864702ba475436a80d50f8e3a343ee8079090503fe07d843502f603fc8ea87c70fba4bfa07fc1f102f64a1407d80ff18a607d460e94e7270507d64d386d5006210d487f41f1a78203ea0bdc17b01f601241438031086a048c2cf873d24f505ee07f9285186205ec02441238bc6097c80140fb809203ec942821106ce31b207dd2851a2a4a1407d8049022e0a1c17d859f28d60ffc68d4117a50a045a07dd28501f601241208cf8822f03fc5fd40fb81f64a1408b847118d9045e024843509061f743a7914518d903ee39e804901f6045c143843503e2167c17d8049050e035c8768219051103ee07d805908f6012408b81231b6235fc0fa930d203d07d61e4843509061e643f041238f02012407d8117024611b423d93151b09048e10c8031086a120c96b87e10fba3a843a7829b1e123d1c1cd8047008a0c2c09191b319f1048e5768ae91c09045e07d80ff07ee2fea07dc117086a012487087e11d4211bc0f8859f050e03ec17d82e481f7068c1a0843521c21f743a787e11d421f6c3c3846f006207c41088ec100d20a6c0078045061603ec0fa86590edd045e08b8435009243843f08ea101fe0a1c0918e23038711ec876883d01ae097c5388fb503ed048e0e18bee822f10d402490e10fc23a8423781f10b3e048c08b847b0bc60c5c234825f14e2184c18e8e23107a04a40fb431d8d2e016423d8fb10a1a12448204317850e0b9606b8e2321d90a2613592d6822f10d4018804901fe11bc87087db0ef21e1c3f08ea10fba1d3c08b41c388f602f41f3411780b211ec1088ec105364b5c007800d04d607d4876883d1fda0d641a180bd02d6045c5f44123886a012487087e1103e3a84237805908f612e421785b9062e0a1c2078e231b1903fe024812301fe070c144927300f20e9a0e1c287006210d487090950fb608fc20886d52ad903fe02482430246020c024828701fe035c76a40ff8bd2182494f83f1086a451c24c805908f6020c143840d074e070c07f833a83873f640c341238092048c1b881c3051331b421a847122960d9c3ec82892699070e21a803125ee31b2091c1c31a2a070c0918049048610d476987550fb6437468d41c3886a01240188346824701640418049050e10d409180d7104a4d2c0b581c305ca35fc6a58137230a08643bb8755088e457a172c4350639070e21a90e10fb61d543ba8e7a8247048c0418049050e062c2c281c28247020c02482870246035c876882504d605ac17283711f8239ec3ac87550f061f6c1df8d81048e38aa1dfc48108da407c67a91cb1b090dc60188435068f090c84a42e581060124143812301ae43b4135805908f64d2c25c842f040e392487b86430929048e02481a3068e048c17289d92b210b9608e843519ea37845999203048e086479c87571fe60f141df874f008e011417287451e8d048e02c847b006210d487090950fb61f843ee82470eaa3a843a78cf51cf60dc409a8cfb0b1e126c0bf8fed04d608647a381230531126e21a90e10fb61d5465f8e7a868f016423d808300920a1c6c6818b04d64cdc25c8347134a10bc2828207092b0b2411f8e2a891b0644412448b88e211b45ae4489806e49f223fc00510e511d67f882ab298511ce01281eb20e911161278e1e882f1aac12787bc878f032c1e343a5881a0e9219fd019067e50ac70344138c5200621a3c47d00b212e41a3883c881f016423e84b9085e081c23493cd04be) (q (ReplayFast.packedGroup 6 0x3460228b6116ba039c5ad40cf808a122c0208003050e00bc2f484850fc21f6440f8e0101a2023c0678bc1178a0cac41540cf808a00bc0208003019e33d41978ba8811f38e404740d1808a2d845ae8b5b087a039a034caa507b601145a28069008a0f6c5118573091d01a602383db008a2d2c59b80410006048c3ec8e01054e383a031c1f7144d011e91a80dd008a2d1c0208003050e00bc2f4862901f62d2a022c0d10082000c01780e9049600b472e87570eaa1d3c3ed8045043210e479c8ebf1c563c243eb806906162a245428272808b00bc020800301d239743ab874f0ea637f43ad8e95005a092c0688063050e11ec10c84391e72139c10a8e2b1e1201a41858447089211b4767826b0736003402280470be21c4441e8d8d2b3e16840b58b0f162234e43bb811f0f5a449c1b088310d1d03a6068806300821e2403180d1008210e40018287005e17a43148c3b01d203ec61b40e988f6018c0208003005e0a1c6c692fd04d616e499f40d180c601040018287043210e407480d1087a088c44140e9887201040018219005e0a1c2f49235087a460c43884bd0c52190400c895d0dfe50946fa86fb06360c8c384408f81aa52a2031c02f0bd2010400182870c5203ac03180e9005e010400182870bd2088c10c840512da023c4c540e980c603ac020865e80c74ff403140dd83b200ba031c0dd01d600bc2f4804100060a1c31482230432101432f896d1316010c0318fa7086207da06ec0eb007a118c21e841b083a12ac1eb802f0bd2010400182870c52006437f8463007a107420d82230432057c2cd80dd01aa1bd436b856b01d2259207dc4b3003103ae01785e90082000c14383110c52088c2f482c480c703ac01780410006010ca05824504223e8c8c98abf162a02d413687e10fb21f747508e010e9e0a6c29d806302f21d22075c02f0082000c64c8dc7008609c4122945c81cf462c24c8df30b3e00bc2b2813881bb0104001802f1a3609141088fa318d1033e0178041000612143ed87ef1cfe039a05acdc12382371a047c3891f1500be07580cf005e023c05a804100060a1ca0680dc816b1824017808f01ba49cc0208003016a2d2c5e592010eaa1f6c1638181172902d6304802f019e023c0208003016a0a1c111812724d60974a71862d0daa0104001827101ba49cc14380d108ca03ec08b8a25167648f41098177243e0c1a093c04100060a1c11180b50082000c138828701a2045c59f821304820a5443c888710f60e7c3c98603045a003c000878720a621f208bc0412102000a07dc04100063acc5a340b581ba49cc03c804100062d7459b92d30ada06045a9408f81f6033c01786090082000c14380b500f2023c01e9197022e2d6c4f58bc517822e9c138824104be4284ad181771705045e01e9023026a10f48c58499165e2dc2047c0cf0c1200bc07d80b50082000c5ac8bb3175a2ebc138856524462dfc1208213011d02d60208003050e037401e919708d2178c56880b481f7033c01786090082000c07d811703ea0594098812682cb01040b280028263048c3ec807902622cdc59e8005168d049e5ad95891689045e304802f019e03ec0208003050e049c0208003022e15945e58b5d21022d1a08bc0410006045c0b2cb612b122d2a08bc0790082000c0988b37168e09c408b8213167e0904047413180824b4c00140fb87ba03ea093cb5b168a27ac9238bc4824712148db812188e22d8207dc04100062d645a090811765033e06780eb805e2dca067c0cf0c1203ac01e805c81d700bc06e40cf8c1200bc5b980dd08f64a7c9e1959901ba11ec9e185e308c2016494f804100060a1c91a843d10e2460c25e84b7044601748f1802b05be567c834950504d6125c79986350746136c263819d064e0ef4067823f0082000c14b87931d421d543f08087168a47045a340cf819e433c3938f8681bb01045b540b3898a10b2047d2d5236d017621e9183096e118402c847b04661072017c08f00ba0104001802f14b631aa047c05d01660c44047409788f60c12047c0411a060176059860901d60104001828704be017423485e301ba49cc047815d12a2191c813862d01aa09f409891ff07e5023e0208003050e503412f85e320064954234809702a606242808d410c5a023c07d8dca812f0104001828715320b2406a8021012d0376020800304320a1c12f85e301ba08a42af803d2b46035409a81d103a6465c20491f50082000c14380d50446086421c80791f7606746348c670242159478a851506be318206ec041000610e406e40fb842246ec6318fa30482244c4e840dd805e084406e8c6281d702cc12f804100061824143929f08f6016482d8a7107ee03ac09181651fa600bc10c8871113610bc26480fb02ba1b5429a40fba53e416c7e9887100b211ec21784bd099e49cc26884310082000c14382230b3e14040e18fb104d63ccc0f391590cda0c9c1de82990f263a843c387e103f2121c120943301f503ae059929f07ee11ec304804100060a1c0758127041103ae0208003050e03ac0f9843903e107ce23d8a711de2551c17d41f1808246ec001821907ee0a1c0e1826b09064b5c3f08ea1053203ec1e48cee81f709046af40eb88f611a412f85e30082000c14392fd01d62b441ff81f0816702cc5fc80b30082000c07d8ebf18d5057e143835081f7) (ReplayFast.packedGroup 6 0x4c001802f2836010424c8b2f19b101be9a08337149e07a455c838e802700bc00580410012000c21f8d831836356c6c48377286e18a48db801303da320a031c02f00da000c01d8063008f0174001941b093204f4017800b0082034c0238079000615cc01d84850fb61f843f78ea1257601bc5978da71a9e084ca4791f719e901be09a814727e233e2023c003087e118476385ad0b5600bc0368053025a00eca0d813d0016034c014864f0082011c22b807900d212645378573090a1f6c3f087ef1d424aec8118135165e147c03786a50c5a097c81181a7010e31cc6948163042609c419b91ef0531021ea47833d19ea0d6c38f86a280df147c47f86a5011a2b72034c003087e1184763941b00a61364260940f1d6d018e2b9802f00160104004800300c6315ca1b8629196e006456386ff1aa2164477884d280c70104005802f0012000c03194370c52065c6284063808200bc004838d0ae6002c24287db0fde06bc001843f00c6034c135918b0c52126400c92bb0dfe13dc2c884d31de23532031c041005e00242b9800b0c52006437f8591136a31ac1388ce8808f10fc8c58df300a63ad4214925b24a5002e001802f001201b40058063008e35f2031c003005e01b402380630016000c061804100f200bc0048ddf084a32ac0b984852a6201ba031c00b00060344017800900da011c625400b800600bc036800b008f10fc2308ec70b5a16ac09e941b00a604b4537803b04b200a4047864f265e131c75b82a305720e5c34c83e08017002c022c02f0012336a005c0450006030c02080790015011600180d117f6010400180d1005e26ac0618079001201b421f8053025a011460d8c1914de506c09e846109323b1c24287db0fde267c35283e104b20ae40478046808b010400180d101862f5430f87d9000a2fda017c00300a6545c025400980c6010403c80450bd200244fd84850fb61fbc73f81af01a618a400c802f0dfe36946d08c891aae164437381731262263c509402f8bd218a400c8003087e462c24c802f2052369a017c5e9000610fc6f986290b3e4eec00c4009801201040178de11afe018c656856d000603441178c4c805f4f842ed80090006034402080630bd2014c21f8c49182e2f7c1b48173058e502c3ec80111c022b2c8a78c0504d600bc75b8fb7055e2adc0678236805f312416387e30f0a000c07c8069036e167c09a939d047e093c8bb8c2e8013018c0208087001200bc6428d850aca08ba004cabf0006034403c85e9087e017c4d58c532a3a30745398173001230c455b84850fb238048a7826b019e4dfa043d3e1010d00be128802e81a310fc0648df32822462a043c04100da17a4001843f156e033c068823f04ae26ac04340d1887e014c0968277046e09e49d3904f05463ada067c43f03d6478c2288a8c811f081c13b8fd2810f000c029843f273a167c76391b900d2114424c8eb71f6e10a415782b9133901a6029843f1f3100be90587550fb615cc2428447089200ba031c0450bd2000c061943700820b8c31489fb090a00641458003018627ec75c8484808b17a41438041008a01a4143804500c6010403c85e9000610fc6f986290b3e006437f8d870b2212143ed8e7f1e8a1a940e24063808a010414385e900c601a606981ae80c701040228079050e17a4001843f1be6462c2cf84990c52006437f8d870b22018c6568de11afe05cc26994931261018e7d586a924ae08fc3ed855f0fde4432023ceb7098e4cba022c041050e17a4001805308f650dc3148019008a11bc23689a7203e36141258f00808b01042f482870c5200646c392d3008217a414386290032000ca1b8045189a305c0a08c48808b091414385e9008a1e5c2094045850e000c21f9437135612143ec87cf0bd23074629836d04d6225c2094041a0fa000a017c0030076482c0a291308007000c020804516d5000e022808f000611bc0904003811e01040018047005e092c034808700c6034482f84ad005612ea031c43d008a0104001802f00c6102a043c069087a023c0438047008a00bc2f480410006033c2568aa50b3e2bdc0cf40cf8082000c017824b008a07d40fb8b53248a2d6a034c087008a01040018287005e17a452680cf172a102c03440cf810e0104001802f008e092c02292450ada04345e2408f819e11bc04740cf810e158c01785e9087a21c4067813501ba12b4a3085932099037691a80d18082000c0178087008a0a1c2f4936d0dfe104a067c43d10e216e491a847b00b20344017808f0bb6021c2b180410006011c1258045050e17a404480f7019e1d6c2cf826b1d2a207c25694790be6186c9b686a50dc618a439940d1808e020c0208003050e035c04780870ac6011406890ed046207d2068c47d00da011c041804100060a1c06b8045005e4a7c876882505ba12341358555097e033c09a8b7908be50d487940cf8082000c017824b0cae0224218875b10e2207c4a4408f808a01040018087050e00bc2f4923500d301a45e54087808a021c047846f08da48d45e5408f8082000c9698046810f01040018047005e092c02281230fb61f643aa8e01010e00045ba8e0f169d01a62b58412808f01a40228047167200f482f8045005e01040018287019e10f46f9859f01a2023c06e8bc5147e0c945d340dd808a0104001802f0aca290c5e594cb19e9))))) (q (q (q (ReplayFast.packedGroup 6 0x36ba014ca55006e00140178041008a33ac00480291b8d011652a80470082143c0178005006e068c00380090006017ca878dc700722b3c1ce856d0089011e020802f000a00dc0048da72b06365a022cdaf05860d2469d402f800a00dc238802f008a00cc023951319c90116942802f000a00dc0048003008a014c83e837f1b7a15cc043405380ee01e2017d285005e001401b80070012011c03a856d021500be9428005006e068c2388099000e0024001802f04e2011401c8acf00820dfc67a83c904821e441a49084808b000c83e8066805f00246108009000e17a43048af301320b046c981730ada000c220805308e20b1ca0587d9008a004470086e7229e33b430c86c90b122b2c0178d24810f09c42388009090a0dfc3f08dbd1d422b1c903820280f311c40048d9108fe364a03bc007001236446108ac708d20e846924047ab124804121875b0ea63a84700804680eb00cc002803708e2001c2f4800925a64df49498a7f026e3652033c00918420dfc61b4005800a3df403380050006001c30a803720fa560c6294067a50a001600180070c2a00dc2388009000a30ec01995131b8241f46e3856d26fa4a4c12681371b5e538c69d40058006001c30a8037034611c400480050066544c033907d1b7a15b4a29929280cf001c2328033034611c404c800900060f5403a848526fa4a4c126813700ce014c220807729c634f469c90850dce011203bc00919dd01d600480030ada15dc83e8dc880cf49cc0034005806e000c00386150012001461e857700a611c483e8441186e05cc3739487008b1f843ec881f0f9e4e6402240058012000c003861508e2019c61a91f10fb200141a9406f88ca0b2a034d21b1129019e1ef8006806f00dc52a800919a500de004800300ce033408484411f2a4cc4001821b043a014c220812d000e17a430485e304b23fc41528279139220a47e884bd011e4cba014c56d2b11001e00380030052230401b907d288e32c201bca55005300246818007806e4a340038003001241f401487550fb60b1c6804029806e4804037400780de00dc0048003050e012c900875b0e821e2c7508e95088200a4034804d08f610ac2dc824b284e17dc7598213000e0dcc14d406f80520024001806901863382034c00918c5011e1389015035a0a5a014c0372556011c238803700664b0c0348471005101a6004804700060a1c0258cd280c70024670405d80123412023c03708e21cec023803700124f846cb4047806e4aac0208037008e438c3aa87db00124f841638dc6808f000c01b804700121014220805d27c235b202ec003019a3e542d28815111d01260a7817d0db9011e1288036805f119c280802e808b186c26f8550806f01040238063006e11b496740378b46017400188c1001210cc01b8045009243aca524049886601240344037800601742198069007200dc904806e806f00dc1b5406f80122b54a5240698006012c8758d5880bb01a4037805d08da10cc03a856525bd01d6236843319ae15b496f406f8b4610cc00188c100dd01160228ca880df01146344069800600e40648f6e80c7011c2d38003118201041848488808f01040238063000600e4143804b0012101418a806f00ea0b1c03b87db0f0e01a403c898b048a3bc412d8199210a249203cc2c70fb61e1c0ea407580ea000a03bc2c70fc61e143f08ea10ada000c220805300120f24983820b00ee03e40dd817318c501d6004828700962b64a138c7b048a52546b6406f80122c3c2d28c99048a52546e34063808e01040048c3700060024143804b182615b41228204808f01040368003001201bc03c80471b26354c17089fb1b220b1c2d283150fb61f642fa8c870ef2018c66f4047800601e40048405010e011c2b285a50072014c0648074810f000c0648039001235a42d28dbd0ae6014c03ac441116e22bc03a82b123b2133203cd125000501be001803900123d4c02e8d931aa6537c2b685a5273a365a036c00917e101ae3c382b280d300240ea8c8e80c7380441681ee80bb233c0014047801233fa022c037250100be0a98536805348043a98e010eb63a8412582ad0426003c14d81ad013900260018f610011006623e891680270b6482386bf1e69002e1f6825503b90026001803b005e01b4004805d0012000c21f84611d8e16b42d5859f027a506c029812d005e01b45378013001600ec06980290c9e00646ab8c7f1afe09c410980451ac2090414a839f0f26003c7d640198012000c21f84611d8e16b42d5802f00da014c096803b283604f400580d30052193c5378041002600646f08da5195a15b40b982132046011409a8db100d647da00cc009000610fc2308ec70b5a16ac017806d00a604b401d941b027a002c06980290c9e01a4537804100260064688856d06fe084c12f804519220f24120899112820a8418d8200808b097ca0d843f00a604b401d86bf034e01ba00cc00b00263392004c013005e002c02080091bca377c6be80190c52065a00cc02f0082002c00980091bca368c6be8ddf195650bc3148e0100321f64a434013801600bc03680030076004c0418045027a01740694045808a00bc03680030076011c0098083005e002c0208009035e034c31480191a32050468e4013805e01b4001803b00c6004c02e800300c6004c09e802f0016034c01d930900c6) (ReplayFast.packedGroup 6 0x424066803301a20a1c169814908824cc402d825504b23fc417c80f5054a3c8c9978fd31fa1016e0a680cd021211049988fa900660524024821d01a2016a024c14d08823e52017c24d08ca41f407b84411ec2042c0a6804900c6505c06780cd02124c947ca9331005d012622080d1029a03bc06681091f2a3ea402440ef849a41f406780f71ec2042c0a6809901de0f7c0f682d701a5053602580eb019e027490087531c0241f415940e3a0fa03da032c02d00861d343b080648017039c07b800b22ea1d843aa80e324020272071c0f701ce002c8ba87610eaa05dc07180eb12960a1c31584771f664eb47698135026e07b411f814d094e117c0b286d522fa14e40c4923c829b010c7fd810a8017002c03140e381ce002c07b802d00c64654074400b81ee002c07180e7005a03ac23b8099019e48ec0b987610eaa05341068fb301de07da0a6c14d0216129c39c82b0829b43eca7181f681c748cc071810a829305941ec820c8017002c07440e39eda039a005c0e701c6002c0f680cf01ce052401680850eb21fc4a8480d301ce03ac0a4802d010a1d4c7008f8b013a3ff413583f90b1e3a940b28ff104b2188c1cb81e9057a3f5411287348017002c07580e7005a02640ef820c8017039c071817102d6002c067814d24ba0d72005c2870c56033c07380eb08ee002c411826b0729002e068814d047e002a0b8c0e701d605c423b82031f6505c607580e708ee29743b287fb0656034c3b087551da608fc7d98135050e18ac068800b80160cd4363829702e23c347e6432b89e646aa192d0c30ea61f3c700847706490c9e9159010864b15a42798173075a497c84f417d83e63e2c138817d213e41f40bd427984f2492a18ecf970d063a9c0034317866a349c94c431184ba178c230922d149e1e7202dc05b04a90126143862b009101de02580768613069c0ea879f03b10c1e23d8aa3089a4d22182c399152e07b217dd29f08f62a8c9cd93490766066c17680f5040e516a172c13f00c50b8e062825915464e6c1f4802502fe0cfa170c2672a750b7e1bd8f4102c10b7612f81632aa63ec214ec1bb25f605d205fc0bf222901ce073804b053a01ca16cc869071622ea16ac04b01cd0b367b080e8827704ec03142cb880e3e0a163c16917d6100447b4253a252094a020c04b00810b16025811e8587140422e42b9a2c6117215bceab20f50acea1780f6833f04ec0a2819e81df03bc9ed426384c60ada158c1ed03ee45ca157d3e1022d0ab62d493ba814737f48e780a2854f428c3b090ae85433bc4104429b8bc6097ca4482c881e711ec079415f80be057a14cc25908e90396072896a84ab3a1412a41018ece0402052c53d014909de0f48276852f14249b7428b88c2550a144c6950dad09f618986f50d3a14c2106c165041a0272139cea503d909b6285833882374ee422d8f0a814738046fe80a329ae046a12ac5e304b248b413b8f8484a71e84090424da7c20592124c253011508ce1e48241052108c61248f2725724162117ce7901cd08b62838e1680130bf42de913c8003084c122800900020e7a004c21304e209140044005800a1562001c00312cd089e0019558842b000ca9e420b80063842104c0031589081600195568407000c9c0420180060b520fbc0031c8907d60018a3c83e7000c6ec41f180062c8a0f7c003163507b60018cf083bb000c53041d9800631120eac0031885070e0018b1e8377000c6bb41b780062aaa0d7c003164906b60018b42834f000c60a419f8006300a0cec003188d06660018b26832f000c590418980062b820c0c0030af505f60018bba82f7000c6ea41798006376a0bac0031ae905960018d0a828f000c6ce41418006363a09ec0031b3d04e60018c3e8263000c6e7412d80062c62093c0031b99048e0018c408243000c6b9411f80062ee208cc0031755045e0018db6821b000c6da410b800633f207dc003161503e60018aac81ef000c68440eb80063432074c0031a0d039e0018b6c81bb000c5f940d38006343a068c003155d033e0018cd4816b000c554409d8006338a043c0031b7101e60018dd680ef000c5de407580063742036c0031bb901ae0018d7880cf000c6b840638006330a02ec0031a85014e0018acc808f000c5db404580062efa020c003173500de0018c32806b000c61140298006298a007c00318c900261cf8295001e01ac3c9400788f213ec22e4005a8f6155a001c009000a001c00180c3005241f401b8433006a404c21994f71b4d00de001804b1aba090c08c846d20fa3612014c00900b90016002800918d9001e001800700820c5483e8174800f01040048005000e000c5f28615009632140148781195900a60048005000e000c30a804b191a321401c8acf20fa2b52004d285008a011c00180370186012c83e844108f6478c02980090ea200a2004c0092b1a359a029c003088221c4003846508f63a6c0bd8eb30a023ec413580972969011e9428003006e030c0314037a50a00da022d2850083001c001803712de01b201bc009000a318a017c2591fe20a94a6140298012000c30f82c720fa36f2002c03708e2001401780290082011c02292d319d5011601b802f005201040028a550089011e2b9856d1bc101160048d971b8215cc00380090006370461d8dc7016a2b1c01c81730fc634ec3c2948f2396)) (q (ReplayFast.packedGroup 6 0x4e4426e90f0801b1a940064043800203a400580dd00864ff4085404380863d4c7ad80490139010e03788cf019e00ac20380eb0bb6119c07380432476426c3b080631cfe1f140a985011de2421c0f6849924de0212037c0cf02e600ac07581cb0139012601580eb151e039a022c45b0bbe17842fd8f2c805700ac03240318016010c044402b82ca00040748469013201bc039825f0bc6408c04a94490042035411b826b07620a1417f82eb005604f403b803100860844a7182c303da11ac1208fa48057178c12f9023004208dc04c83b1050a0bac17f921304d611a404a944901aa00ac2af8e9f11ae11dc2c580310a023ffc93890cd00f601246a08e5b02d6167405085ff042a1d8c00d874f008a0d948a140318b16178c12f9023004208dc46b846929ea01fc018830f106501fe36a93531c8646f4963407380e605740f6815300de03ac04e806308ee09c412083c902da1e42039c159019d01be86080cf04ca0a1c3158615013201bc07380d101a601cc09a815d03da14ac16080f680e72bf401082650abe11a404a82870c56026403780d301a23fc415582c1003501c618082ef021e456a01cc00101d100c632185e5059100be86880110aad005e108823280231414a04400d80e238cc710400180ca0044000800d019628d41d28016802300440b24017800200340658017146a3f2200bc011001a00047c88116802300bc00b81ed054200c4000800d0196005c0f6826102ae439c22a8451002203ac2ed82870c5611dc03f87a7101e1f0c1568e1b01a610c413c82771fde3c8a017c02f001900c60068001002e07b4225810a802f004407585db001a01fc358824f005e03dc3df90d2802300040068f91080e042a006c00d0a7a023c07580cf00c60044039400d811e0004075847700fe082406780f700c604ec2b4800d01ce0d2c3e080110b8e1d8400b816501a611a4132809a801b023c067813b00c603dc129800101d611dc287807f00721854064894d02ca042c2ed840705963c6422787690efa1fb49ac8f4f001a07b4130809308aa00c2047c09f07b6027c77881ed019e03ac04781650bb602d407b408f8002034401e82570bc63e3c23182870c5610f41c2918b1be6419c047833d072e08ec15582a31c9a0094059409f9de207b40678001013e028c30a8164814708bc085409f813e1ac407585a501ee3d3c3f98e951e89027e35880eb0216168c7a288130f8e388406640718b463d12008c071002211dc05180708137188c589407189ea176c23b82a70b6a00343be93588003027404f809b000207b406780eb0bd201c4039c07301ed027e04d800103da027c04e40b59e9e0eb43f6409f813e203c70080b502fa05d205ac0eb018e033a04fc0eb25f60a74038807302f5026e025809b0086039a04dc09d009600040f680eb04820e7c10880e68003026c067800102ca055c778809d0132099c594855f00424d044b981b30f46484c14282fd005e012c075827108ee01fc04c82090dfa068403180f701ce042c80d81770422101c3b0891b2992247a04dcef1000201cc0d180eb013a09c41a08477013204ec1048253202a1d843b287790ff6059403180f71bf6475c2b4800d01b64f9404d854f06160f04375832d0eda03f402f80d5013d000604e800101d5028e00b903880e70594039806501d6028c287809901b2058c12f84691d3a512404a80210169036603285e308d22b42051c0a3019b41f407340a380e6033c021805f00ca3bc42f1825f11ae11dc23480730132034409d809f01aa486403180d309ea05b481c857501463dfc06c87ed065208ec11c81eb0556384c1f082630d4a199428f90310c9d027e77885e304be52244b9823b04d60ca404f87610ef2475c03140b585320352044d07d035901ce017806580160372018c329022a41e2017c031013a161401780630196019401882cf0b0a01cc0f6815707da098404a81e103ca034422a818d04ee42f2039c4f50b0a00bc075847700ca1034203807f00e605942ed87a7101e1112042c24f22f501ce1a083c680b716dc31288ba805f032c0c1814b00b63bfc01783b50ab900c60398065086e00c2039c28705a900c6018875f01d50196085806500e603ac547839280e703ac005807303ba102a039c073010a3f7404e40859f22051a039c9df047e157c0ab824103d90196039810a80b7032c1fc83ba8093052c74f8ed6805f052c8898ed6801700bc005805b01d249cc024405b809203ac23b802f0132039c02d806300ca02741388823048e077c0f64065805e002c02d80630a0e039c016850f0092020c03287610eaa431404280cf2aa2000a032c02f01ce01240758477001638d413585e304b209dc2398ff080b700bc073802d016a03e402480eb08ee002c09f84931f661d4c3aa816d1c0201947c58e35086202741358ff1004a1a0a028c47906dd0126024802f0132039c02891b1021501460178aa50015013e0448df921390126027802d00920834075404f805e039a024c0e9005e039c0b2802f00160124143862b07b2102c085404981d6176c0168477019e080c862926d1f661d4c031816b1c0238d4135811b04e500be075802f01d200cc02480cf064a038a024c02f006603440a68083019a0424024821d00b6042c2218fdf00a24cc40278255249e059400193a480b70534024821d0436) (ReplayFast.packedGroup 6 0x1be4bc89750e0225da026c5e3009a07b2018c0e90062033a026cef1000211a423d845d201a013497e85b900020b8407391570215013602c850d285218dc326929121ee16f41db80b8806b030c000403392b21c0c4ab40278cce0a2200bc6492341005637f856f0dce268a009c01903da039c000801301760b8446094a90215004e073907d002e039c00a8499000200640f68013066a00d407481450066178c2d8913704ba08ec0138021270e013408590fb103207fc3ac84310b3e1fc403f807d122d01360009137066a178c12e823b004e4e1c22191e28067004c00c81ed01ce005c01a80e9028a005424c803321861d643f88afb00f24efc0bd403580023d8403d4013802e039c000801903da00a40ee806f0216004c0738015034601bc0858f6101d2011c00080c3006a076424c81d5048a021420940138886013400990470622097482d83b9015a4e9a037c1dd01ce00040148017003207b40d1840d1182538c0748441226e0cd42f1825d20b60a0c11d904f266200c42298ee0802f068c00b80e90082037407380011ec201ba00bc0dd033e039c00a8499019a082400b80870a31005e0d187f50eba005a043c56901ed021615b933480fb07bc57d819680f7042ca7188c080ef4fbc28083351d7a3c3494d80af058501be00a8499003207b408588c129ce07fa027d4e708290066073800100323d8408588c112de01bc00c80010186013c7b0810b002a126403b80dc803303a40738001003202ec06e8001018606f404e401981ce01ec00c80dc80f7000403d9437021501ee00081a3081a230423480308033039c074801509323f143ac87f115f60004061804f287a006408580778b4e3bb200cc00100764fdc22180d1003203da037c14301b9013e1a0956d048200d2024cdab21f500c6000810b0062143c027800c806303ac018810b00de143c02380dd21f61d643f8804900e7143c07b8dff09320054005406f80aa01963cf8164809311f411640318a1e00c4085804901ce000400a88c10932204403280e301cd01966ff87f50eba43ec06e40498216017c287800d0001010e1088944802b0004061804b019e012406e806500de01cc032804300f601f40858077000204d487d87531bfa23040aa80632782005407b407d80e6012400080c300960584032804300f601f404382af114a44da03ec07b00ca090c00080c300960124039816100fa2304074807704ba01fc2d3888e80ff000446080c30096178c12e8ee1051e13c494386a50d9627040d2407d8002230412e807b00ca090c03d859f0002030c0258073026a40bc21888c1009201340b081b701a20cd42f1905b066208ec8278e0a80f7012406e40738092037400080c300ca01cc0f6804b037a033a039c04302160004061804b00f6080c03980650002230412e8063226e4974054824310bd01ee00088c1018649ac0c3862c80e7019402480010186012c088804100e6230483e807b01d21b5429a8077230a1d4c6fe80f704ba49ac558862d0e564d3a03dc0cf295a1d4c3ac8dfd0f061fc407b825d156205bc2b48f5506524d440dc40778002030c02580ce80e7010c085406f837a07b2032c00101860272027c96f1181012618a8000808746bc0218f6100760b3474884430b3e4fe42cd80f10092013c00080c30c52012c20986ff1382164499481c4809f000402680c3009e477c1358eb300c9013e00080c300ca084c00080c3009e01960a393e10279013e00080c3009600ccaa6875b0f1600ec026824303f2079cabf40498002030c025804d034e00d40ea8213048a44143178412808f080c06e404385fa0bb400080c3009a041411091608083033c06e813700c5005e019954c8017003408580e7253e033c00b809d042200e401e80dd218a090c3ad8ea10446002a01cc1b708c2016423d843d070a073421d841c802f4e6c012802108f610f418381cc801b00e423d804100aa178c07381b701ba29c412f930f001a20f44b9823903d604a43508042801b039c020809d01ba4c3c13580171de2018c04e80e700aa084423d8a7108d2033c20680f702de0034aa382230b4e02a448c4017819e07b400b92ed0f25010e23d80590a1a18dc10392908083389406e803981ce0d34067400f82421e7c03c40018002003a018c13b01d100ae125804e801b0164535882521da3f942f1825f14e25224140912b007a08ec04a812526820df47e992a52a8d002e1019215052a07b4135825d226e058446a40018062002c006802b000201d454780468063002c021800120fa049a005c041005600e4006800b03b200c42ed827123ca1b8c1bc40418072010c00581228073012402080eb007213ec2bf800d005607b40ae8eeb151e537408c40498092010401c83db20fa0462024c00d0fa603aa020c0eb00720034015804100924fd2020c0eb00720034015806f008201940f6406f8072026456f807c80cb4504024c49904e900e6021803900f101060068271046200aa01cc00d04e200e4143804300560b1408f81211ec20434020823119e90106021803929ba047a01cc04300f20034547802a801b003402180f6801b00e4006402f805e117201cc03909f615fc0328467013211e425c8379000e0044868862b00fa032c024831c801b00e4032846701d600ac04c8a9f00fa2a94020815902820034746404982b2))) (q (q (ReplayFast.packedGroup 6 0x272054c0090c51029e14080008147002420040a18012100a04fc00907f9026e14180008127002410f408b8012088a03ec0c1000101c605e800080db02dc000406582fe0002030c0a900010176055800080af02ec0004051815a0002016c85911460184440402b8012189a007cf330001003600482eb05ee100a005c8e111b622fc46f88cd035600aa004c0011ee60024005802d0241002e00482870c56002c0ba853d00a1002e000853d001a002c06180e72666042c0a884bd04f64d24007819b0bb2094410b85a5076648e46fb400fa14e0032004c0eb001e015c000843d10e2002c0a883c3096e48d423d80d1050e18ac2308345200a002425682b90c160ad49434057800200340418064801f000400680830f3e030c073800b0216015c007805c80af0a1c315802d00a3000400582fa806f219c04f8856805b000423e92fd016652dc000400f826e0122006c07d01b9002e000800b00fa003c016819d006e0144000802d014e01f401b847b03b200340f6800b033a069c1e6800f0322048c2b7801b131e026c37389ed29d2164201bc0010186039c03e800f005a00dc21b800b033a00340f6841703a900b600080c301ce00b403e800d001601c400b80c502fe3be402b80030126189413d82bf047e022c3ac87f100d9024e000800d001e0b8c038c07d012601c400780b5021501469268051003501c60838000801f029c000807d060e024a006c07d0002003c0068a9706110146000829f249a20f423d800b0a0e4bf40288e2f0c1901b60b280d301ee4dec074400d80024f74006405180020144a58883c801f0fac000400d8002020c00681ef02022a5c038400d80023b6c00083eb0002020c00580c301ce16444e0806d0c4a003c006819309e61b9c0dd81f30d520a4a036ca970001003e000800b00d6003c036409b80020aa415d90ec80eb4c0403a87110e1a27c203ac9f30e262872038c0750261003e3cf8178801b0004007817a80170004005858900fa0034062817f029e3e32006c00100161624061800d0216129c0388001001a042c005809b0d8a1ae4143862b087a47b4256908d10e10036000800d06120034050409b81ba003400585010136042c050c1650002030c978409b894e117c821400d80161404560400b814e00040058623013601f406180e702160c24999800d0261002e00080c30142028c03e80bf0272002c0ea40bf8002026c050810b0186039c1018048816b000406180e7060a0122006c0010216030c00640a3813601f405080010186039c0859333001a04e204dc0a30136028600082870c5603140bf83f90b1e015c98981e3014242f204dc09b016701f4049409b81a20a1c315809b0002118423d843d02a212dc260843b0831026e00080a301a2118405782870c5611ec21e815110e212f425b83450876183c8028419053e142c7e5818f0b76026a057d2350001028e00092350002188c03e80a307de024c062817f07c9028e00081ed0c4601f406180e70006028c0538309001e00b412487590fe201d47528f4f037501d600080670f3e01d2053d4010001028e311816481430004061827f07c6173204fc1b510c9026e18183f506c5026635686a919ed025600080171e824edc3dc40938002033c0b2879f01d5024612585be811f09bc107829480b3199421040538002005c91a810b0a1e41f4006404391661c0c45e40178002010c00b818b00b23b2437b85050701010e0c585850972156a015c703244e20040c04017811e010c11f801705ce0bcc80b862b050e087c49081fd05a2161c0c581af00a607d41088091123a25844b2894f0226467c17a862b050e0774134802b22a21444096409183ea235c5148e2b03b9023e24c8043047e005c17382f3202e18ac143821f124207d4108808f278216c446b8a29025a285c0f681dd0402463c3ad87591d421fc414889470a39023e00b862b050e015491a80fa8087005c3158043014e091417a4043802e405c17382f30c560a1c10f81fd008607d200bc4b90316161c23e8e930ab2156c91784530a0a1bcc0478059107a48d42178e2f002e042c27480550e321c7430540178316161c41e90a900b211f421790f7246a005a047c18b0b0e156c379847d2646040a044c62d1f12242a040c0dd05ca03a2019c0330e221c2c4bf4009a53e16ac71780090b7a190441e82f70516066a03cc4a701021062025c6f7032a01e201ac0350095021e00c80dc810b11ec000407f858a00d408f407b88fa000200cc07b007200c41a0800112de097c712905b010a068c04e8087003201fa043c5e300620d04000846908fa412c16e845c80330f2400c81a306820844120806301ee05bc043893d12465094798821e810f3cf4788890512290216000807b007200c41a080cf017a01fe07f9255053501ee12f807b00020244a9d800b00f603a203ece25000101ee0008e25000202441a44039800200f40688038806300042348031084e00f40f6826700f64554a7984a3095617842ef820480f701f403d804c80fb18fc01c407b8c7600e2026c5ad0b560812018c04d03da000480684690061013602681ed04ce26240109340809b000402681ed04ce2624323802100f61164056823680f701340f682671312008400e8001017e05740f6935303da49ac2fc82371c5e18b421788710986061a03cc3b9016d) (ReplayFast.packedGroup 6 0x4d416c80010dfe016a00fc001013a1bfc00c825b03da16dc01583cb003a02644f9811f0171007600080e8802b005435282d8802b52a443f801d002a21a200ec001013a1bfc2c884e109ae138c00e828d005a1bfc91494db05b100761919211083e106400e84510126029c05d40158002005c080400f914e0b6438888b2800b038c0404001800a000422f80888003027401f86ff0076001400a858b011200ac000800f0abe096c0458219014603bc4aa400f800a00fc37f80150056162c01d80b3001e028c07788a6801f000400280150b160224253803f0dfe00ac01d80b310d201042808539013a41bc369801f01c2108403b859f03e2066404880288003000400280150b160224253803f0dfe00ac01d852d006602cc45e88bb13c21c1433c84e1114e106c05a80bd063e0354092802106ea003c11a4033802a14b40008005007e1bfc015808902ba0b6c05a8e3a8003001400a858b0112129c000803f0dfe00eca1683cf1faa263c18992291a9208e411e8025016202340594015800200fc37f8005002a09f42538088802b00540638005087a0222017c06b13ba1c443858a20802b00fc37f80050cfa0054322864909fa12840318533005e4e8200ac005002a00cc02a810b013a00fc01d9461011608644bc89650e1606a2019c03f0dfe00140154015802a027401f86ff000a00ac01781ed079600cc0358043014501ae4ee89f50e0627ca021c03f0dfe02dc0e080b88067149c019402f800a00fc37f802b007605740ad80b3008622f445988bb0e160e1c45340158cfa000401f845b0b32179c031802f0d82056c0fe81af0386005456f402f8cfa116c2cc85e700c6116401f86ff000a3b8c36c802f0cba00ac27494ed039e028a031c0050a62129c72d805501f500be2f38459007e1bfc0028ee30db2197401594ed0146073c211400189f601ec002800108ce3c3c04484a7066641348aa4001800a0224002803f0dfe00ac2bf84fb002e01ec01d845f013a02cc084802f0002133c45c403f800a00fc027c017020500fe01f804f007602cc031403f807e013c06580ce809f0014044403f809e00ec01f81a302164ff40594063818210f42568e2f018d013e002803b0152046a01fc00500a900ee00280550216117c01d84a701ce106a002c005007e1624055403f81a200fa024ca83022252ea022c11110b900fe01f801901ba01a40228501009e07b4113801901ba001402480ab0216129c0c3404f807e027400c80dd0daa14d4a3084990216090c027403f803201a4022850124e6149c292806b00c6264c059803f01e5018e00c80dd03da01142808069026a01ac085811d09e210dc04e824721f61d6c75080eb01f2018c047821123f24114072877680d7011427e800503fa10f403c4069806a012e00980ce808b00140fe804508ca00ce042845c800f08640194005a4d6001c0d1806901b201ac00c800508ca16240258499094e1284254810b07f64a0c808859f0c2208fc20a80dc80d301ac0028007034607b400c8013016649cc9c585891faa01a439b406b800e068c04e81ed0792006400980b30146229a026c207012d001e035859f000e027400c81ed014a005c03f8123048e2604086858b009902960878007800e162c067406b800a11940fd400780320374003804d800a1194253853115ea13fc27e804c800f02740f68247014a006400280070b3e034c035804b0216260401a406b813a07b4123849902163bb44c0803503ed001e232860b15ea17842ef84a109520812002c6c901a6027403580a5000e00140f683cb0d9e1b2409386631cae04444aa40058d921194009807f15be06240028120800f0064364846503ba00a40918005800e13ec00284b5064d049e0f6809d0796006403586c90d7a049ca7688a70dea005c0594127813a07b4123806b0d921c6c0518a15002e181c256801a821f49cc090406b8d7a1b2493986f50b1603bc00c809d014601ac009808b043202cc440406b814603bc09081bb256e01aa066c0cd021d025e2f1922d047a097404b4039887a00e2092c2e705e2028208fc1c10179017e0598013034d00fe02f803e8167017c059409380be024a045c05f0115039e22180e6806b00d4073403b8076039a03ec07d01cd015e02b80e6801750fc00540158a7a005203cc46100f101de0aa8076808b11540224101820205a2017c07b005d011e2878046800b01ec002411b82be027208ccf390139045e715809c800300041e740f18346080a01cc03901e1041e083809c822b019418b401180f6004203fc01700fd044e032826c8223086404e410f86360282084c05f209202cc0af400180220002083c243034d041601a872901cd022602a810a806700cc4a9404ba15a1b249bc400180960002039c07300010026004808880ef01dc00041038012104a080c2df000103fe0048e5881fb00241634097812e0002079c0f3000103d600481b081e30c3400040ef8012082a076c3310001038e94e800081b70024a4240d98012523206bcf490001035600488f4819b0eac00040cb9c320002064c0ed0001031e4388000818b1d9c00040558002002402a40c39d920002060d0ed000102fe8fd8000817b002490740bba38a000205cc825000102de0048e74816b002473b40b38012035a058c0b1000102b605c800081570024316409d8012)) (q (ReplayFast.packedGroup 5 0x4007800700fa02740388017000a1bfc001808102261bd471d81db0432007a004c00f000e1bfc05580050022074c0ed80088023001c002800f00ea07446f84007801e001c0888011001e1bfc059802301562552011c0010032027437f83d100ce05d435480ab12ed0046000801b0dfe0014007809d016600640448463005600442c889c12632260a008c0050dfe01ec10c806f075e004200dc00f000f015c0054005801e1bfc0028007038e00ca003c001001e0014030809d0dfe001c03881bf00ca020405588c4800f000400d800f000a017404e86ff011200bc005859100ae118c1e780068037006c002800f0dfe005c0e4898f0045001637f802d27920012005c00f0166002a002c005005b00b4017c0af011100b600b801b801e0064059804a8017003c03e804a800b003c37f8069000a002c00d81d3004702ac017401b8002003c038801b013a008c0f683cb11f21ab40744023801e01c400d809d0dfe008c462802b04ba0612011c6ff1c9e4b1a00dc001026a000c040811506324b1a005c00100d2003c37f80b30b220064015802e800b00b4007802308ae116402880050016006c01f838306ea08e2016c001001e1bfc0ed85908037116412e801b150249da005c45708b2001404e800f0dfe028c05b81db03ae084400540058002003c37f8005000601c40514005801e1bfc002802d007603b2002c00100e20012011c001063e19e400786ff004600b404f807103a2010404080c5066a035c06f812a80830c7c37f802d013e003c0e880db007e178c12e80ab0037006c2308610807f1bfc01588ff12161c0c4864023800219e400786ff05f20bc417b809b075202b40118025047a52d411a845b00564fb4099803b00e208ac04081ed243644e201dc00f0dfe02cc12d80a280670c7c07f40118df2004437b402d863e028200fc97d11dd00560648321289d003e00f8015002e003c37f89af005202ac45e402981ee1b9c075402182461b9c0ec401f8002007400a8019013a1bfc00f810700260f4402380f5000201ec04a816110ca0334022401f802a006400786ff0002007c04a8081271d007e00085911382223200ac001003e04c404e80150272092c00786ff0056224200fc165002a027435480dd049619d406781050bb603aa00ac00f04520222007c00f002a006471b8088802b037400e801500d208fc769812f02c90056000801504ba000a00ac25d003a003c0f686ad10d6180c434400f800203a4007801f026a027412e81ed07960054135835501b90056000801f001e09740b4816700ca0214036400f8dfe01a404481350056008404c8383002a003a010c6ff0056) (q (ReplayFast.packedGroup 4 0x6406e80050231001e04380038006040a002c0050026068c00380b3003200e40444007801a0064003800b00f60022005c00d0032037400080e9000a003400c800b0026068c86287590fe201ca006c00301a6000c006807b020500360018005013a0f240f6808929520024081400b800200140d180f1008e04e2004c001000a004c0d183bd0b0600240408161006e0054022400980020252002c0cf000a021c001804e800b033c0028035013a042c21b9012800f000c0694005813a090c00180cf002e040c2308035022e09ac21e80108007000400280830012003c37f809d03da000c05583cb048e03f4024807c800b000400286ff001216dc352800f013a07b400c81390006017c00b8007024600849068a3910710026007800900fa006a004c00d0016002404e86ff01560864014897880230134063400d8682000400b807b000a003c37f80b300620224231803d0512009c02c400b801e19ec00286ff0626005c37082f905e20bdc17480c3004a02cc12d80be8013003c00e8008800b003c005807d01160012005c6ff00160034002831b0126006a005c01100320014007801d0015004604e801107a2001400780cf003b022c03e40118dfe02ac4f9801d0d520592004c08b0035001e000800f00e2005c09185670271001637f80ab0012) (ReplayFast.packedGroup 0 0x4001805301d1000e034809d0006090c00340038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31680 : (runProg 6 (evenMask 217) (s31680,get4 s31680 0) p31680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h74 h82 h85 h99 h104 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),(R Z5785 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1656,Z6922,Z1656,Z1656⟩,Z2792⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4788 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1186 85),Z6122,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7077,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3052⟩,⟨⟨Z596,Z5175,Z596,Z596⟩,⟨(R u91 Z1392 91),Z6494,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R (R Z7252 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3265⟩,⟨⟨Z753,Z5425,Z753,Z753⟩,⟨Z1539,(R Z6771 u104 104),Z1539,Z1539⟩,⟨Z2465,Z7478,Z2465,Z2465⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z5871 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1763 u97 97),Z6972,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2831 u56 56)⟩,⟨⟨(R Z324 u8 8),(R Z4847 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1232,(R (R Z6187 u10 10) u74 74),Z1232,Z1232⟩,⟨(R u108 Z2144 108),(R Z7146 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z645,Z5209,Z645,Z645⟩,⟨(R u91 Z1428 91),(R Z6612 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2358,Z7297,Z2358,Z2358⟩,Z3301⟩,⟨⟨Z776,(R Z5490 u56 56),Z776,Z776⟩,⟨(R u27 Z1565 27),Z6826,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2552 52),Z7673,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3566⟩⟩,⟨⟨⟨Z88,(R (R Z4033 u8 8) u56 56),Z88,Z88⟩,⟨(R u18 Z1106 18),Z6006,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z7011 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z384,(R Z4933 u56 56),Z384,Z384⟩,⟨Z1251,(R (R (R Z6226 u10 10) u74 74) u119 119),Z1251,Z1251⟩,⟨(R u108 Z2250 108),(R (R Z7178 u10 10) u74 74),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3194⟩,⟨⟨Z681,Z5320,Z681,Z681⟩,⟨Z1500,Z6721,Z1500,Z1500⟩,⟨Z2388,(R Z7372 u104 104),Z2388,Z2388⟩,Z3326⟩,⟨⟨Z806,Z5601,Z806,Z806⟩,⟨Z1614,Z6869,Z1614,Z1614⟩,⟨(R u52 Z2650 52),(R Z7757 u119 119),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3620⟩⟩,⟨⟨⟨Z161,(R Z4755 u8 8),Z161,Z161⟩,⟨Z1135,(R Z6070 u104 104),Z1135,Z1135⟩,⟨(R u101 Z1937 101),(R (R Z7042 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),Z5087,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z6320 u104 104),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2266 108),(R (R Z7228 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3210⟩,⟨⟨(R Z719 u74 74),(R Z5386 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1516,(R Z6746 u119 119),Z1516,Z1516⟩,⟨Z2434,Z7438,Z2434,Z2434⟩,Z3384⟩,⟨⟨Z827,(R Z5703 u56 56),Z827,Z827⟩,⟨Z1640,Z6896,Z1640,Z1640⟩,⟨(R u101 Z2734 101),(R Z7835 u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z980 91),(R Z5834 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6929,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2799⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4797 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1202,Z6131,Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z7112,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u108 Z609 108),(R Z5187 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1399 27),(R Z6527 u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3271⟩,⟨⟨Z758,Z5441,Z758,Z758⟩,⟨Z1544,Z6781,Z1544,Z1544⟩,⟨(R u108 Z2473 108),(R Z7486 u119 119),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3861,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z5961 u10 10) u74 74),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6979,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R (R (R Z2908 u104 104) u116 116) u119 119)⟩,⟨⟨Z334,(R Z4857 u8 8),Z334,Z334⟩,⟨Z1236,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1236,Z1236⟩,⟨(R u108 Z2155 108),Z7158,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3172⟩,⟨⟨Z660,(R Z5243 u56 56),Z660,Z660⟩,⟨Z1447,(R Z6626 u104 104),Z1447,Z1447⟩,⟨Z2367,Z7338,Z2367,Z2367⟩,Z3308⟩,⟨⟨Z783,(R Z5495 u56 56),Z783,Z783⟩,⟨(R u91 Z1580 91),(R Z6837 u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u18 Z2560 18),(R Z7685 u119 119),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4515,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1110,Z6018,Z1110,Z1110⟩,⟨(R u37 Z1880 37),Z7022,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z391,(R Z5043 u56 56),Z391,Z391⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6254,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2254 108),(R (R Z7185 u10 10) u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3198⟩,⟨⟨Z691,Z5341,Z691,Z691⟩,⟨Z1504,Z6728,Z1504,Z1504⟩,⟨Z2401,Z7385,Z2401,Z2401⟩,Z3341⟩,⟨⟨Z812,(R Z5621 u56 56),Z812,Z812⟩,⟨Z1620,Z6875,Z1620,Z1620⟩,⟨(R u52 Z2657 52),Z7762,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4764 u8 8) u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1147 u82 82),Z6081,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1941 101),(R (R Z7048 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z531 27),Z5116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R Z6341 u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2272 108),(R (R Z7235 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3220⟩,⟨⟨(R Z723 u74 74),Z5401,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1520,(R (R Z6753 u10 10) u74 74),Z1520,Z1520⟩,⟨Z2439,Z7448,Z2439,Z2439⟩,Z3390⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5734 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1644,(R (R Z6901 u10 10) u74 74),Z1644,Z1644⟩,⟨Z2753,(R Z7846 u119 119),Z2753,Z2753⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3811,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z1001 18),(R Z5848 u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1734 u38 38),Z6935,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2803⟩,⟨⟨(R Z295 u69 69),(R (R Z4809 u8 8) u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1222 u8 8),(R (R Z6169 u10 10) u74 74),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),Z7122,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3117 57)⟩,⟨⟨Z618,Z5191,Z618,Z618⟩,⟨(R u27 Z1404 27),Z6551,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z7278 u10 10) u74 74),Z2341,Z2341⟩,Z3280⟩,⟨⟨Z765,Z5457,Z765,Z765⟩,⟨Z1549,Z6788,Z1549,Z1549⟩,⟨(R Z2485 u104 104),Z7646,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1073 85),Z5970,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1818,(R Z6990 u119 119),Z1818,Z1818⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z347 u69 69),(R Z4884 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1240,(R (R Z6209 u10 10) u74 74),Z1240,Z1240⟩,⟨Z2170,Z7164,Z2170,Z2170⟩,Z3178⟩,⟨⟨(R Z669 u69 69),(R Z5294 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1475 85),(R Z6681 u119 119),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2376,Z7350,Z2376,Z2376⟩,Z3313⟩,⟨⟨Z790,(R Z5505 u56 56),Z790,Z790⟩,⟨(R u91 Z1590 91),Z6845,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z7721 u119 119),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4583,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1114 18),Z6032,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1889 101),Z7028,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2946⟩,⟨⟨(R Z402 u104 104),(R Z5069 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6274,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z7191 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3202⟩,⟨⟨Z705,Z5361,Z705,Z705⟩,⟨Z1508,Z6732,Z1508,Z1508⟩,⟨Z2407,(R Z7395 u119 119),Z2407,Z2407⟩,Z3359⟩,⟨⟨Z817,(R Z5648 u56 56),Z817,Z817⟩,⟨Z1626,Z6882,Z1626,Z1626⟩,⟨(R u52 Z2667 52),(R (R Z7806 u104 104) u119 119),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3663⟩⟩,⟨⟨⟨Z188,(R Z4771 u8 8),Z188,Z188⟩,⟨Z1158,(R Z6094 u119 119),Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R Z7060 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z554 91),Z5127,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z6454,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2276,Z2276⟩,Z3240⟩,⟨⟨Z729,(R Z5408 u56 56),Z729,Z729⟩,⟨Z1526,(R (R Z6759 u10 10) u74 74),Z1526,Z1526⟩,⟨Z2449,(R Z7462 u104 104),Z2449,Z2449⟩,Z3434⟩,⟨⟨(R u18 Z896 18),(R Z5747 u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1648,(R (R Z6907 u10 10) u74 74),Z1648,Z1648⟩,(R (R Z2776 u38 38) u56 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z1008 52),(R Z5858 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1759 u97 97),Z6941,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2821⟩,⟨⟨Z300,(R (R Z4834 u8 8) u56 56),Z300,Z300⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6174 u10 10) u74 74),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2117,Z7132,Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨Z640,Z5202,Z640,Z640⟩,⟨(R u91 Z1424 91),(R Z6606 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),(R (R Z7284 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3291⟩,⟨⟨Z772,Z5463,Z772,Z772⟩,⟨(R u27 Z1554 27),Z6819,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R Z7661 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3888,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5986,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u52 Z1837 52),Z6998,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z352 u69 69),(R (R Z4898 u8 8) u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1246,(R (R Z6221 u10 10) u74 74),Z1246,Z1246⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7172 u119 119),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3187⟩,⟨⟨Z674,(R Z5307 u56 56),Z674,Z674⟩,⟨Z1483,(R (R Z6714 u10 10) u74 74),Z1483,Z1483⟩,⟨Z2380,Z7357,Z2380,Z2380⟩,Z3317⟩,⟨⟨(R Z801 u8 8),Z5587,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6858 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R (R Z7746 u104 104) u119 119),Z2594,Z2594⟩,Z3613⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4740 u8 8),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1125 85),Z6042,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),(R Z7036 u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z406,Z5078,Z406,Z406⟩,⟨(R Z1330 u10 10),Z6309,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2262 108),(R (R Z7197 u10 10) u74 74),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3206⟩,⟨⟨Z712,Z5372,Z712,Z712⟩,⟨Z1512,Z6738,Z1512,Z1512⟩,⟨Z2430,Z7429,Z2430,Z2430⟩,Z3376⟩,⟨⟨Z821,Z5661,Z821,Z821⟩,⟨Z1631,Z6889,Z1631,Z1631⟩,⟨Z2700,(R (R Z7815 u104 104) u119 119),Z2700,Z2700⟩,Z3689⟩⟩,⟨⟨⟨Z192,(R Z4784 u8 8),Z192,Z192⟩,⟨(R u85 Z1176 85),Z6100,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7071,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z6464 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z7246 u10 10) u74 74) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3260⟩,⟨⟨Z742,(R Z5414 u56 56),Z742,Z742⟩,⟨Z1533,Z6764,Z1533,Z1533⟩,⟨(R Z2458 u44 44),(R Z7467 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3443⟩,⟨⟨(R u18 Z906 18),(R Z5775 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1652,(R (R Z6914 u10 10) u74 74),Z1652,Z1652⟩,Z2780,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z967 91),(R Z5798 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,(R Z6924 u104 104),Z1657,Z1657⟩,Z2794⟩,⟨⟨Z247,(R Z4789 u8 8),Z247,Z247⟩,⟨(R u85 Z1188 85),Z6126,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7079,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u108 Z598 108),Z5176,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),Z6509,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R (R Z7254 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3267⟩,⟨⟨Z754,Z5431,Z754,Z754⟩,⟨Z1540,Z6773,Z1540,Z1540⟩,⟨(R u108 Z2467 108),Z7480,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5954,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u99 Z1799 99),(R Z6974 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2900⟩,⟨⟨Z326,(R Z4849 u8 8),Z326,Z326⟩,⟨Z1233,(R (R Z6189 u10 10) u74 74),Z1233,Z1233⟩,⟨(R u108 Z2145 108),(R Z7147 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3155⟩,⟨⟨Z647,Z5211,Z647,Z647⟩,⟨(R u91 Z1429 91),(R Z6620 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2359,Z7304,Z2359,Z2359⟩,Z3303⟩,⟨⟨Z777,Z5492,Z777,Z777⟩,⟨(R u27 Z1570 27),(R Z6827 u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2553 52),Z7675,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4035 u8 8) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1107 18),Z6009,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u108 Z1859 108),(R Z7013 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z385,Z4960,Z385,Z385⟩,⟨Z1252,(R (R (R Z6228 u10 10) u74 74) u119 119),Z1252,Z1252⟩,⟨(R u108 Z2251 108),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3195⟩,⟨⟨Z685,Z5321,Z685,Z685⟩,⟨Z1501,(R Z6723 u104 104),Z1501,Z1501⟩,⟨Z2389,(R Z7374 u104 104),Z2389,Z2389⟩,Z3331⟩,⟨⟨Z807,(R Z5604 u56 56),Z807,Z807⟩,⟨Z1616,Z6871,Z1616,Z1616⟩,⟨(R u52 Z2651 52),Z7758,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4756 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1136,(R Z6072 u104 104),Z1136,Z1136⟩,⟨(R u101 Z1938 101),(R (R Z7043 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z455 u74 74),(R Z5098 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1363 27),Z6325,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2268 108),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3211⟩,⟨⟨(R Z720 u74 74),(R Z5393 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1517,(R (R Z6748 u10 10) u74 74),Z1517,Z1517⟩,⟨Z2435,Z7441,Z2435,Z2435⟩,Z3385⟩,⟨⟨Z828,(R Z5704 u56 56),Z828,Z828⟩,⟨Z1641,Z6898,Z1641,Z1641⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7836,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R Z5839 u56 56),Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6930 u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2800⟩,⟨⟨(R Z272 u38 38),(R Z4802 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1203,Z6146,Z1203,Z1203⟩,⟨(R u121 Z2093 121),Z7113,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3105⟩,⟨⟨(R u108 Z610 108),(R Z5188 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1400 27),(R Z6538 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3274⟩,⟨⟨Z759,Z5443,Z759,Z759⟩,⟨Z1546,Z6782,Z1546,Z1546⟩,⟨(R u108 Z2474 108),Z7633,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u85 Z1069 85),(R (R Z5962 u10 10) u74 74),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6980 u119 119),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R (R Z2909 u104 104) u119 119)⟩,⟨⟨Z335,(R (R Z4864 u8 8) u56 56),Z335,Z335⟩,⟨Z1237,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1237,Z1237⟩,⟨(R u108 Z2157 108),Z7160,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3173⟩,⟨⟨(R Z665 u69 69),Z5261,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1468 u21 21),Z6653,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2369,Z7340,Z2369,Z2369⟩,Z3310⟩,⟨⟨Z784,Z5496,Z784,Z784⟩,⟨(R u91 Z1584 91),(R Z6840 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,(R Z7687 u119 119),Z2573,Z2573⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4561,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R Z6021 u119 119),Z1111,Z1111⟩,⟨(R u37 Z1883 37),Z7024,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z393,(R Z5053 u56 56),Z393,Z393⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6261 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2255 108),(R (R (R Z7186 u10 10) u74 74) u119 119),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3199⟩,⟨⟨Z699,Z5350,Z699,Z699⟩,⟨Z1505,(R Z6729 u119 119),Z1505,Z1505⟩,⟨Z2403,(R Z7386 u119 119),Z2403,Z2403⟩,Z3351⟩,⟨⟨Z813,(R Z5634 u56 56),Z813,Z813⟩,⟨Z1621,(R Z6876 u119 119),Z1621,Z1621⟩,⟨(R u52 Z2661 52),(R Z7768 u119 119),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4766 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1148,Z6082,Z1148,Z1148⟩,⟨Z1958,(R (R Z7050 u10 10) u74 74),Z1958,Z1958⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z544 91),(R Z5123 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z6342 u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2273 108),(R (R (R Z7236 u10 10) u74 74) u119 119),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3225⟩,⟨⟨Z724,Z5402,Z724,Z724⟩,⟨Z1521,(R (R Z6754 u10 10) u74 74),Z1521,Z1521⟩,⟨Z2443,Z7450,Z2443,Z2443⟩,Z3403⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5736,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1645,(R (R Z6902 u10 10) u74 74),Z1645,Z1645⟩,⟨Z2758,(R Z7848 u119 119),Z2758,Z2758⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3813,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z5849 u56 56),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R Z1735 u38 38),Z6936,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2804⟩,⟨⟨(R Z296 u69 69),(R (R Z4822 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1223 u56 56),(R (R Z6170 u10 10) u74 74),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2106 121),(R Z7126 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3132 121)⟩,⟨⟨Z621,Z5192,Z621,Z621⟩,⟨(R u91 Z1421 91),(R Z6562 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z7280 u10 10) u74 74),Z2342,Z2342⟩,Z3283⟩,⟨⟨Z768,Z5458,Z768,Z768⟩,⟨Z1550,Z6790,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z7647,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3880,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u85 Z1077 85),Z5972,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u52 Z1830 52),(R Z6993 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z348 u69 69),(R (R Z4885 u8 8) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1241,(R (R Z6210 u10 10) u74 74),Z1241,Z1241⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z7165 u119 119),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3180⟩,⟨⟨(R Z670 u69 69),Z5297,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1476,(R Z6683 u119 119),Z1476,Z1476⟩,⟨Z2377,(R Z7351 u119 119),Z2377,Z2377⟩,Z3314⟩,⟨⟨Z793,(R Z5538 u56 56),Z793,Z793⟩,⟨(R u91 Z1591 91),(R Z6846 u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z7742 u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4657 u56 56),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1115,(R (R Z6034 u10 10) u74 74),Z1115,Z1115⟩,⟨(R u101 Z1891 101),(R Z7029 u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z403 u104 104),Z5072,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6282,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z7192 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3203⟩,⟨⟨Z706,Z5366,Z706,Z706⟩,⟨Z1509,Z6733,Z1509,Z1509⟩,⟨Z2418,Z7424,Z2418,Z2418⟩,Z3372⟩,⟨⟨Z818,(R Z5649 u56 56),Z818,Z818⟩,⟨Z1627,(R Z6883 u119 119),Z1627,Z1627⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z7807 u104 104),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3666⟩⟩,⟨⟨⟨Z189,(R Z4772 u8 8),Z189,Z189⟩,⟨Z1168,(R Z6095 u119 119),Z1168,Z1168⟩,⟨(R u37 Z1972 37),Z7063,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z555 91),(R Z5134 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z6456,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R (R Z7242 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3247⟩,⟨⟨Z733,Z5410,Z733,Z733⟩,⟨Z1528,(R (R Z6761 u10 10) u74 74),Z1528,Z1528⟩,⟨Z2450,(R Z7463 u104 104),Z2450,Z2450⟩,Z3436⟩,⟨⟨(R u18 Z898 18),(R Z5748 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1649,(R (R (R Z6909 u10 10) u74 74) u104 104),Z1649,Z1649⟩,(R (R Z2777 u38 38) u56 56),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,(R Z5863 u56 56),Z1021,Z1021⟩,⟨(R Z1760 u97 97),Z6943,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R Z2827 u56 56)⟩,⟨⟨(R Z321 u8 8),(R Z4836 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6176 u10 10) u74 74),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2122,Z7134,Z2122,Z2122⟩,(R u121 Z3142 121)⟩,⟨⟨Z642,Z5203,Z642,Z642⟩,⟨(R u91 Z1425 91),(R Z6608 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),(R (R (R Z7285 u10 10) u74 74) u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3294⟩,⟨⟨Z773,(R Z5469 u56 56),Z773,Z773⟩,⟨(R u27 Z1558 27),(R Z6821 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R Z7662 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3890,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5990,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z6999 u119 119),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u121 Z2935 121)⟩,⟨⟨Z380,(R (R Z4899 u8 8) u56 56),Z380,Z380⟩,⟨Z1247,(R (R Z6222 u10 10) u74 74),Z1247,Z1247⟩,⟨(R u108 Z2203 108),(R (R Z7173 u10 10) u74 74),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3188⟩,⟨⟨Z675,(R Z5309 u56 56),Z675,Z675⟩,⟨(R u85 Z1487 85),Z6715,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2381,(R Z7360 u119 119),Z2381,Z2381⟩,Z3319⟩,⟨⟨(R Z802 u8 8),Z5591,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),(R Z6860 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u99 Z2636 99),(R Z7747 u104 104),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3616⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4747 u8 8) u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1129 85),Z6054,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1901 101),(R (R Z7037 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z417 1),Z5081,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1355 u82 82),Z6312,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2263 108),(R (R Z7199 u10 10) u74 74),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3207⟩,⟨⟨Z713,Z5376,Z713,Z713⟩,⟨Z1513,Z6742,Z1513,Z1513⟩,⟨Z2431,Z7431,Z2431,Z2431⟩,Z3378⟩,⟨⟨Z823,(R Z5689 u56 56),Z823,Z823⟩,⟨Z1632,Z6891,Z1632,Z1632⟩,⟨(R u37 Z2703 37),(R Z7816 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3690⟩⟩,⟨⟨⟨Z193,(R Z4785 u8 8),Z193,Z193⟩,⟨(R u85 Z1177 85),(R (R Z6101 u10 10) u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7072,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5147,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1389 91),Z6469,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R (R Z7247 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3262 u119 119)⟩,⟨⟨Z744,Z5415,Z744,Z744⟩,⟨Z1534,Z6767,Z1534,Z1534⟩,⟨(R Z2460 u44 44),Z7474,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3446⟩,⟨⟨(R u18 Z908 18),(R Z5779 u56 56),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1653,(R (R (R Z6915 u10 10) u74 74) u119 119),Z1653,Z1653⟩,Z2781,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R Z5813 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,Z6926,Z1658,Z1658⟩,Z2796⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4793 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1199 u119 119),Z6129,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7080 u119 119),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z600 108),Z5177,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,Z6522,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R (R (R Z7255 u10 10) u74 74) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3268⟩,⟨⟨Z755,Z5432,Z755,Z755⟩,⟨Z1541,Z6774,Z1541,Z1541⟩,⟨(R u108 Z2468 108),(R Z7481 u119 119),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5956,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u99 Z1808 99),Z6976,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R (R (R Z2906 u104 104) u116 116) u119 119)⟩,⟨⟨Z331,(R Z4853 u8 8),Z331,Z331⟩,⟨Z1234,(R (R Z6190 u10 10) u74 74),Z1234,Z1234⟩,⟨Z2148,(R (R Z7150 u104 104) u119 119),Z2148,Z2148⟩,Z3158⟩,⟨⟨Z648,Z5216,Z648,Z648⟩,⟨(R u91 Z1430 91),(R (R Z6622 u104 104) u119 119),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2362,Z7333,Z2362,Z2362⟩,Z3304⟩,⟨⟨Z778,Z5493,Z778,Z778⟩,⟨(R u27 Z1571 27),Z6829,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 (R u18 Z2554 18) 52),(R Z7676 u119 119),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4353 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1108 18),Z6010,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1878 37),(R (R Z7014 u104 104) u119 119),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z387,(R Z4987 u56 56),Z387,Z387⟩,⟨Z1253,Z6249,Z1253,Z1253⟩,⟨(R u108 Z2252 108),(R (R Z7182 u10 10) u74 74),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3196⟩,⟨⟨Z686,(R Z5323 u56 56),Z686,Z686⟩,⟨Z1502,Z6725,Z1502,Z1502⟩,⟨Z2392,(R (R Z7375 u104 104) u119 119),Z2392,Z2392⟩,Z3337⟩,⟨⟨Z809,Z5606,Z809,Z809⟩,⟨Z1617,(R Z6872 u119 119),Z1617,Z1617⟩,⟨(R u52 Z2655 52),Z7760,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4757 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1137,Z6078,Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z518 27),(R Z5111 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z6329,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2270 108),(R (R Z7232 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3214⟩,⟨⟨Z721,(R Z5399 u56 56),Z721,Z721⟩,⟨Z1518,(R (R Z6749 u10 10) u74 74),Z1518,Z1518⟩,⟨Z2437,(R Z7442 u119 119),Z2437,Z2437⟩,Z3386⟩,⟨⟨Z829,(R Z5713 u56 56),Z829,Z829⟩,⟨Z1642,(R Z6899 u119 119),Z1642,Z1642⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7840 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z992 18),(R Z5843 u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1712,Z6931,Z1712,Z1712⟩,Z2801⟩,⟨⟨Z287,(R Z4806 u8 8),Z287,Z287⟩,⟨Z1206,Z6158,Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z7116 u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z611 108),(R Z5189 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1401 27),Z6548,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,(R (R (R (R Z7270 u10 10) u74 74) u104 104) u119 119),Z2325,Z2325⟩,Z3276⟩,⟨⟨Z760,(R Z5450 u56 56),Z760,Z760⟩,⟨Z1547,Z6783,Z1547,Z1547⟩,⟨Z2477,(R Z7641 u119 119),Z2477,Z2477⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1070 85),(R (R Z5964 u10 10) u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6982,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R (R (R Z2910 u104 104) u116 116) u119 119)⟩,⟨⟨Z336,(R (R Z4879 u8 8) u56 56),Z336,Z336⟩,⟨Z1238,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1238,Z1238⟩,⟨Z2160,(R Z7161 u119 119),Z2160,Z2160⟩,Z3174⟩,⟨⟨(R Z666 u69 69),(R Z5264 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1469 u21 21),Z6654,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2371,(R Z7341 u119 119),Z2371,Z2371⟩,Z3311⟩,⟨⟨Z787,(R Z5503 u56 56),Z787,Z787⟩,⟨(R u91 Z1585 91),Z6842,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z7691,Z2584,Z2584⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1112 18),(R Z6022 u119 119),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1885 37),(R Z7025 u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z396,Z5057,Z396,Z396⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6262 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2256 108),(R (R Z7187 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3200⟩,⟨⟨Z700,Z5352,Z700,Z700⟩,⟨Z1506,Z6730,Z1506,Z1506⟩,⟨Z2404,Z7389,Z2404,Z2404⟩,Z3352⟩,⟨⟨Z814,Z5636,Z814,Z814⟩,⟨Z1622,Z6877,Z1622,Z1622⟩,⟨(R u52 Z2662 52),(R Z7803 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3656⟩⟩,⟨⟨⟨Z178,(R Z4768 u8 8),Z178,Z178⟩,⟨Z1154,Z6084,Z1154,Z1154⟩,⟨(R u37 Z1960 37),(R (R (R Z7051 u10 10) u74 74) u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z546 91),Z5124,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R Z6343 u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2274 108),(R (R Z7237 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3233⟩,⟨⟨Z726,(R Z5404 u56 56),Z726,Z726⟩,⟨Z1524,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1524,Z1524⟩,⟨Z2444,(R Z7451 u119 119),Z2444,Z2444⟩,Z3432⟩,⟨⟨(R u18 Z887 18),Z5737,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1646,(R (R Z6905 u10 10) u74 74),Z1646,Z1646⟩,Z2762,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z1003 18),(R Z5853 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1737 u38 38),(R Z6938 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2805⟩,⟨⟨(R Z297 u69 69),(R Z4826 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6172 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),(R Z7129 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z630,Z5193,Z630,Z630⟩,⟨(R u91 Z1422 91),(R Z6563 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R (R (R Z7281 u10 10) u74 74) u119 119),Z2348,Z2348⟩,(R Z3285 u56 56)⟩,⟨⟨Z770,(R Z5460 u56 56),Z770,Z770⟩,⟨Z1552,(R Z6791 u119 119),Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z7649,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5982,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1831,Z6995,Z1831,Z1831⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z349 u69 69),(R Z4888 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1243,(R (R Z6213 u10 10) u74 74),Z1243,Z1243⟩,⟨(R u108 Z2197 108),Z7166,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3181⟩,⟨⟨Z671,(R Z5299 u56 56),Z671,Z671⟩,⟨(R u85 Z1481 85),(R Z6702 u119 119),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2378,(R Z7354 u104 104),Z2378,Z2378⟩,Z3315⟩,⟨⟨Z796,(R Z5568 u56 56),Z796,Z796⟩,⟨(R u91 Z1592 91),Z6847,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u82 82),(R Z7743 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4659 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1123 85),Z6038,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1892 101),Z7030,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z404 u104 104),Z5073,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6285 u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3204⟩,⟨⟨Z707,(R Z5369 u56 56),Z707,Z707⟩,⟨Z1510,Z6736,Z1510,Z1510⟩,⟨Z2421,(R Z7426 u104 104),Z2421,Z2421⟩,Z3373⟩,⟨⟨Z819,Z5656,Z819,Z819⟩,⟨Z1629,(R (R Z6884 u10 10) u74 74),Z1629,Z1629⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7809 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3668⟩⟩,⟨⟨⟨Z190,(R Z4778 u8 8),Z190,Z190⟩,⟨(R Z1174 u21 21),(R Z6096 u119 119),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1973 37),(R Z7066 u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z557 91),Z5136,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R Z6461 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R (R Z7243 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3258 u119 119)⟩,⟨⟨Z735,(R Z5412 u56 56),Z735,Z735⟩,⟨Z1529,(R (R (R Z6762 u10 10) u74 74) u119 119),Z1529,Z1529⟩,⟨Z2451,(R Z7465 u104 104),Z2451,Z2451⟩,Z3437⟩,⟨⟨(R u18 Z904 18),(R Z5749 u56 56),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1650,(R (R Z6911 u10 10) u74 74),Z1650,Z1650⟩,(R Z2778 u38 38),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5869 u56 56),Z1032,Z1032⟩,⟨(R Z1761 u97 97),(R Z6944 u119 119),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2829 u56 56)⟩,⟨⟨(R Z322 u8 8),(R Z4838 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1228,(R (R Z6185 u10 10) u74 74),Z1228,Z1228⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z7135 u119 119),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z643,(R Z5204 u56 56),Z643,Z643⟩,⟨(R u91 Z1426 91),(R Z6609 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z7290 u10 10) u74 74) u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3295⟩,⟨⟨Z774,(R Z5477 u56 56),Z774,Z774⟩,⟨(R u27 Z1559 27),Z6823,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2537 u97 97),(R Z7664 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3891,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5998 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7000,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u121 Z2936 121)⟩,⟨⟨Z381,(R (R Z4900 u8 8) u56 56),Z381,Z381⟩,⟨Z1249,(R (R Z6224 u10 10) u74 74),Z1249,Z1249⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z7176 u10 10) u74 74),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3192⟩,⟨⟨Z679,Z5316,Z679,Z679⟩,⟨(R u85 Z1493 85),Z6716,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,Z7361,Z2382,Z2382⟩,Z3321⟩,⟨⟨(R Z803 u8 8),(R Z5594 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,(R (R Z6861 u104 104) u119 119),Z1606,Z1606⟩,⟨(R (R Z2642 u116 116) u119 119),Z7754,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3618⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4752 u8 8),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1130 85),Z6058,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z7038 u10 10) u74 74),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z429 u10 10),(R Z5084 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1356 u74 74),(R Z6317 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2264 108),(R (R (R Z7200 u10 10) u74 74) u119 119),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3208⟩,⟨⟨Z717,(R Z5378 u56 56),Z717,Z717⟩,⟨Z1514,Z6743,Z1514,Z1514⟩,⟨Z2432,(R Z7432 u119 119),Z2432,Z2432⟩,Z3380⟩,⟨⟨Z824,Z5691,Z824,Z824⟩,⟨Z1634,(R Z6893 u104 104),Z1634,Z1634⟩,⟨(R u37 Z2708 37),(R (R Z7817 u104 104) u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3691⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4786 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,(R (R Z6102 u10 10) u74 74),Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R Z7074 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5153 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1390 91),(R Z6486 u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3263 u119 119)⟩,⟨⟨Z751,Z5416,Z751,Z751⟩,⟨Z1536,Z6768,Z1536,Z1536⟩,⟨(R Z2461 u44 44),Z7476,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3449⟩,⟨⟨(R u18 Z909 18),(R Z5783 u56 56),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1654,(R (R Z6916 u10 10) u74 74),Z1654,Z1654⟩,Z2784,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),(R Z5819 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6927,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2797⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4795 u8 8) u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1201,Z6130,Z1201,Z1201⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7108,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u108 Z3097 108)⟩,⟨⟨Z608,(R Z5179 u56 56),Z608,Z608⟩,⟨(R u27 Z1397 27),(R Z6526 u119 119),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3270⟩,⟨⟨Z757,(R Z5439 u56 56),Z757,Z757⟩,⟨Z1542,Z6776,Z1542,Z1542⟩,⟨Z2471,Z7482,Z2471,Z2471⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u116 116),Z5958,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6977,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R (R Z2907 u116 116) u119 119)⟩,⟨⟨Z332,(R (R Z4855 u8 8) u56 56),Z332,Z332⟩,⟨Z1235,(R (R Z6194 u10 10) u74 74),Z1235,Z1235⟩,⟨(R u108 Z2154 108),(R Z7151 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3166⟩,⟨⟨Z654,(R Z5218 u56 56),Z654,Z654⟩,⟨Z1446,(R (R Z6624 u104 104) u119 119),Z1446,Z1446⟩,⟨Z2365,Z7337,Z2365,Z2365⟩,Z3305⟩,⟨⟨Z781,Z5494,Z781,Z781⟩,⟨(R u27 Z1572 27),Z6833,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 (R u18 Z2557 18) 52),(R Z7680 u119 119),(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4355 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1109,Z6012,Z1109,Z1109⟩,⟨(R u37 Z1879 37),(R Z7015 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z390,(R Z5038 u56 56),Z390,Z390⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6250,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),(R (R Z7183 u10 10) u74 74),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3197⟩,⟨⟨Z687,Z5340,Z687,Z687⟩,⟨Z1503,Z6726,Z1503,Z1503⟩,⟨Z2398,Z7383,Z2398,Z2398⟩,Z3339⟩,⟨⟨Z811,Z5607,Z811,Z811⟩,⟨Z1618,Z6873,Z1618,Z1618⟩,⟨(R u52 Z2656 52),(R Z7761 u119 119),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4761 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1141,Z6080,Z1141,Z1141⟩,⟨(R u101 Z1940 101),(R (R Z7047 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z522 27),Z5115,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z6332,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2271 108),(R (R Z7233 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3219⟩,⟨⟨(R Z722 u74 74),Z5400,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1519,(R (R Z6752 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2438,Z7447,Z2438,Z2438⟩,Z3388⟩,⟨⟨Z830,(R Z5721 u56 56),Z830,Z830⟩,⟨Z1643,Z6900,Z1643,Z1643⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7842 u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z995,(R Z5847 u56 56),Z995,Z995⟩,⟨Z1726,Z6934,Z1726,Z1726⟩,Z2802⟩,⟨⟨(R Z294 u69 69),(R Z4807 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1212,(R Z6162 u119 119),Z1212,Z1212⟩,⟨(R u121 Z2100 121),Z7118,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z612 u74 74),Z5190,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1402 27),Z6549,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2329,Z2329⟩,Z3277⟩,⟨⟨Z764,Z5452,Z764,Z764⟩,⟨Z1548,Z6787,Z1548,Z1548⟩,⟨(R u108 Z2480 108),(R Z7644 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3539⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3875,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1072 85),Z5966,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6986,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u57 Z2917 57)⟩,⟨⟨Z346,(R Z4883 u8 8),Z346,Z346⟩,⟨Z1239,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1239,Z1239⟩,⟨(R Z2168 u74 74),Z7162,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3175⟩,⟨⟨(R Z668 u69 69),(R Z5273 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1470,(R Z6666 u119 119),Z1470,Z1470⟩,⟨Z2374,Z7343,Z2374,Z2374⟩,Z3312⟩,⟨⟨Z789,(R Z5504 u56 56),Z789,Z789⟩,⟨(R u91 Z1586 91),Z6843,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7695 u119 119),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4575 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1113 18),Z6030,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7026,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z401 u104 104),Z5067,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6270,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z7190 u10 10) u74 74),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3201⟩,⟨⟨Z701,(R Z5359 u56 56),Z701,Z701⟩,⟨Z1507,(R (R Z6731 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2406,(R Z7390 u119 119),Z2406,Z2406⟩,Z3353⟩,⟨⟨Z815,(R Z5639 u56 56),Z815,Z815⟩,⟨Z1625,(R Z6881 u119 119),Z1625,Z1625⟩,⟨(R u52 Z2663 52),(R Z7805 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3661⟩⟩,⟨⟨⟨Z179,(R Z4769 u8 8),Z179,Z179⟩,⟨Z1155,Z6090,Z1155,Z1155⟩,⟨(R u37 Z1961 37),Z7058,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z550 91),Z5125,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z6450,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2275 108),(R (R Z7238 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3234⟩,⟨⟨Z728,Z5406,Z728,Z728⟩,⟨Z1525,(R (R Z6758 u10 10) u74 74),Z1525,Z1525⟩,⟨Z2445,Z7452,Z2445,Z2445⟩,Z3433⟩,⟨⟨(R u18 Z894 18),(R Z5739 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1647,(R (R Z6906 u10 10) u74 74),Z1647,Z1647⟩,(R (R Z2774 u38 38) u56 56),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z5857 u56 56),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1752,Z6940,Z1752,Z1752⟩,Z2817⟩,⟨⟨(R Z298 u69 69),(R Z4827 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6173 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2112 u97 97),Z7131,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3137 121)⟩,⟨⟨Z639,Z5197,Z639,Z639⟩,⟨(R u91 Z1423 91),Z6565,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),(R (R Z7282 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3288 u56 56)⟩,⟨⟨Z771,Z5462,Z771,Z771⟩,⟨Z1553,Z6792,Z1553,Z1553⟩,⟨(R u121 Z2523 121),(R Z7650 u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3883,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5985,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u52 Z1834 52),Z6996,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z350 u69 69),(R (R Z4890 u8 8) u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1244,(R (R Z6214 u10 10) u74 74),Z1244,Z1244⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7170 u119 119),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3186⟩,⟨⟨Z673,(R Z5303 u56 56),Z673,Z673⟩,⟨(R u85 Z1482 85),Z6713,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2379,Z7356,Z2379,Z2379⟩,Z3316⟩,⟨⟨(R Z799 u8 8),(R Z5583 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),(R Z6857 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7745 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4733 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1124 85),Z6040,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),(R Z7034 u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z405 u104 104),Z5077,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1307,(R Z6286 u119 119),Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R (R Z7196 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3205⟩,⟨⟨Z711,Z5371,Z711,Z711⟩,⟨Z1511,Z6737,Z1511,Z1511⟩,⟨Z2429,Z7428,Z2429,Z2429⟩,Z3375⟩,⟨⟨Z820,(R Z5659 u56 56),Z820,Z820⟩,⟨Z1630,Z6886,Z1630,Z1630⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7810 u104 104) u119 119),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨Z191,(R (R Z4780 u8 8) u56 56),Z191,Z191⟩,⟨(R u85 Z1175 85),Z6098,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1974 37),Z7070,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z560,(R Z5144 u56 56),Z560,Z560⟩,⟨(R u91 Z1387 91),(R Z6462 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2287 37),(R (R Z7245 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3259 u119 119)⟩,⟨⟨Z739,(R Z5413 u56 56),Z739,Z739⟩,⟨Z1530,(R (R Z6763 u10 10) u74 74),Z1530,Z1530⟩,⟨Z2455,(R (R Z7466 u104 104) u119 119),Z2455,Z2455⟩,Z3441⟩,⟨⟨(R u18 Z905 18),(R Z5770 u56 56),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1651,(R (R Z6912 u10 10) u74 74),Z1651,Z1651⟩,(R (R Z2779 u38 38) u56 56),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),(R Z5870 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1762 u97 97),Z6945,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z323 u8 8),(R (R Z4845 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1230,(R (R Z6186 u10 10) u74 74),Z1230,Z1230⟩,⟨(R (R Z2143 u10 10) u44 44),Z7136,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z644,Z5207,Z644,Z644⟩,⟨(R u91 Z1427 91),(R Z6610 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),(R (R Z7291 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3299⟩,⟨⟨Z775,Z5488,Z775,Z775⟩,⟨(R u27 Z1560 27),Z6824,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,(R (R Z7665 u104 104) u119 119),Z2541,Z2541⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4023 u8 8),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1095,Z6005,Z1095,Z1095⟩,⟨(R u99 Z1848 99),(R Z7010 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2937 121)⟩,⟨⟨Z382,Z4905,Z382,Z382⟩,⟨Z1250,(R (R (R Z6225 u10 10) u74 74) u119 119),Z1250,Z1250⟩,⟨(R u99 Z2207 99),(R (R Z7177 u10 10) u74 74),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3193⟩,⟨⟨Z680,Z5317,Z680,Z680⟩,⟨Z1496,Z6720,Z1496,Z1496⟩,⟨Z2386,(R Z7371 u104 104),Z2386,Z2386⟩,Z3322⟩,⟨⟨Z805,Z5596,Z805,Z805⟩,⟨Z1608,(R Z6862 u104 104),Z1608,Z1608⟩,⟨(R u52 Z2649 52),Z7756,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R Z4753 u8 8),Z141,Z141⟩,⟨(R u85 Z1131 85),Z6062,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1936 101),(R (R Z7041 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z443 65),Z5086,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z6318 u104 104),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2265 108),(R (R Z7227 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3209⟩,⟨⟨(R Z718 u74 74),Z5381,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1515,Z6745,Z1515,Z1515⟩,⟨Z2433,Z7434,Z2433,Z2433⟩,Z3382⟩,⟨⟨Z826,(R Z5694 u56 56),Z826,Z826⟩,⟨Z1635,Z6895,Z1635,Z1635⟩,⟨(R u101 Z2732 101),Z7834,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3692⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4787 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,Z6110,Z1182,Z1182⟩,⟨(R (R Z2032 u38 38) u56 56),Z7076,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z590 u44 44),(R Z5174 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1391 91),(R Z6488 u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R (R Z7251 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3264⟩,⟨⟨Z752,Z5417,Z752,Z752⟩,⟨Z1538,Z6769,Z1538,Z1538⟩,⟨(R u108 Z2462 108),(R Z7477 u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3469⟩,⟨⟨(R u27 Z941 27),(R Z5784 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z6920,Z1655,Z1655⟩,Z2790,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31680 ok31680)
