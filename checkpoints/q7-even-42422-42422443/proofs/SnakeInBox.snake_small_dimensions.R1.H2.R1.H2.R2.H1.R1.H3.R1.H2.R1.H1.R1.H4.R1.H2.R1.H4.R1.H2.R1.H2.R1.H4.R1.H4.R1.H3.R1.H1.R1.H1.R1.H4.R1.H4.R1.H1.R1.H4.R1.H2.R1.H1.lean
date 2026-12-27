import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s39866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 1026930679290298440) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35737953509409) (lf 16577036300) (lf 35737953509409) (lf 35737953509409)) (node (lf 1585320401457348688) (lf 8117206980551277395980) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205152083657170948) (lf 3514795) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12684992677) (lf 1080956280014962716) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 974880) (lf 13490512009) (lf 13490512009)) (node (lf 24428642404) (lf 6051225688587089690638) (lf 24428642404) (lf 24428642404))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 8412490003615593103390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 891802890870874148) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583224) (lf 107763951239216) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 86441664369572064459407374) (lf 107213658980392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860061) (lf 1080973873811882036) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255135771) (lf 7231763262812585050120) (lf 8255135771) (lf 8255135771)) (node (lf 3383707) (lf 999906875724562464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 117660831383638) (lf 26940786663433) (lf 26940786663433)) (node (lf 811075) (lf 846775145632071692) (lf 811075) (lf 811075)) (node (lf 13060754226330580041762) (lf 7231817308207136849932) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 1206988890263601156) (lf 3309933) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142112670088899641358) (lf 7895990175650529263644) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679555) (lf 16577495108) (lf 1679555) (lf 1679555)) (node (lf 1007733) (lf 6936714440123032567822) (lf 1007733) (lf 1007733))) (node (node (lf 32437673631771) (lf 1144021517937393688) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 7084387486198430908456) (lf 1564851) (lf 1564851)) (node (lf 1531287651155091538) (lf 1112496872717058108) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16846119099) (lf 122059079008326) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793629) (lf 107213927415852) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187757) (lf 1026937271326900308) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605853) (lf 6493947543058389352456) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293455) (lf 7305793448880598712356) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 131956831969382) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 12013649934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 7305649320498383061004) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026924173) (lf 3424633) (lf 14026924173) (lf 14026924173)) (node (lf 1369129474381414440) (lf 8265042150715703230492) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695823) (lf 806234503587856410) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 8191237152325639897102) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 1135014318951071772) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543129) (lf 8412553061706957799468) (lf 4362543129) (lf 4362543129)) (node (lf 14430134471) (lf 999906877402497092) (lf 14430134471) (lf 14430134471)) (node (lf 2089087) (lf 8117360110635189665818) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971869) (lf 9127223304) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811278492) (lf 6936714436824497684488) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3277089) (lf 8117459201921619902512) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (node (lf 128655344107682) (lf 7084261378811794538524) (lf 128655344107682) (lf 128655344107682)) (node (lf 44535120453701) (lf 891811142040076302) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128777) (lf 8191237151226128269324) (lf 16175128777) (lf 16175128777))) (node (node (lf 10109185075051814371347) (lf 3441023) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 434227) (lf 1080989265364287516) (lf 434227) (lf 434227)) (node (lf 14966972559) (lf 107756703342624) (lf 14966972559) (lf 14966972559)) (node (lf 16980549861) (lf 11006148640) (lf 16980549861) (lf 16980549861))) (node (node (lf 120958896808090) (lf 131951999082526) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819341499) (lf 9298185928430976794668) (lf 12819341499) (lf 12819341499)) (node (lf 15101141145) (lf 76974940848136) (lf 15101141145) (lf 15101141145)) (node (lf 16980517057) (lf 882795691481792544) (lf 16980517057) (lf 16980517057))) (node (node (lf 88255274378863047984037892) (lf 107214866939962) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 882803942382665736) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 7674728314962298044424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 8191345269503022563398) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548869) (lf 3195197) (lf 548869) (lf 548869)) (node (lf 6912548903) (lf 109964249989192) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238511067168) (lf 1112473779751305228) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101321437) (lf 90169349013516) (lf 15101321437) (lf 15101321437))) (node (node (lf 10268778629) (lf 3457381) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 11006828580) (lf 1646789) (lf 1646789)) (node (lf 200119438573612) (lf 7305604285601620901902) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 14429642887) (lf 878300893584719896) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 7379562407478526738462) (lf 516153) (lf 516153)) (node (lf 6107586579) (lf 1112503468176310308) (lf 6107586579) (lf 6107586579)) (node (lf 8389615707) (lf 122057602613296) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 878300894926897196) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221912093) (lf 1080987068354265146) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846135515) (lf 84671522357256) (lf 16846135515) (lf 16846135515)) (node (lf 3260681) (lf 990906273405468704) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 131956428505099) (lf 31339370061833) (lf 31339370061833)) (node (lf 1859779) (lf 882782500765073420) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 8191048000041778364428) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015240155279) (lf 9297942725255005323292) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794255) (lf 16577511494) (lf 1794255) (lf 1794255)) (node (lf 811091) (lf 8117306060842591354894) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 878297595318222876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 1080973873006575656) (lf 1564823) (lf 1564823)) (node (lf 121510330785989) (lf 891820483057057843) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615677) (lf 882790193923620890) (lf 8389615677) (lf 8389615677))) (node (node (lf 35736342732825) (lf 878304193596047406) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665309) (lf 1080989269927690336) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725718556701) (lf 7674539163777948139528) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375385) (lf 7674737337554715590692) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 16107724920) (lf 11342749833) (lf 11342749833)) (node (lf 56630687899719) (lf 78073311789070) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705543946405) (lf 6936768482219049484300) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879424137) (lf 3539321) (lf 11879424137) (lf 11879424137)) (node (lf 132503030849705) (lf 954848890963263516) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465167) (lf 891811142845382682) (lf 5436465167) (lf 5436465167)) (node (lf 9224480056518695862450) (lf 8117504219226196017166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 878297595452440606) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 7896107278036934131756) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 990900775847247923) (lf 14430036119) (lf 14430036119)) (node (lf 14093884496544902398014) (lf 7305793443383040573466) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1859747) (lf 1026927929504596020) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697948) (lf 806229004821676040) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690034775) (lf 8117306057544056471560) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 8191345257408394657840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 8264852999531353325596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142154308) (lf 936847138313863182) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175112361) (lf 8191291194421656813580) (lf 16175112361) (lf 16175112361))) (node (node (lf 945853788618670227) (lf 107213926793227) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 131951865298972) (lf 1482931) (lf 1482931)) (node (lf 1513262256791076936) (lf 108856349188128) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547829) (lf 13288128544) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 1144021518340046878) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325083) (lf 8412553062806469427246) (lf 12819325083) (lf 12819325083)) (node (lf 117661972889752) (lf 6936606350433440595976) (lf 117661972889752) (lf 117661972889752)) (node (lf 139654890127552) (lf 999889283538255904) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 125906229436579) (lf 954870336271843392) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 891787500996575240) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 8117459179931387346952) (lf 140202699579551) (lf 140202699579551)) (lf 3326257)))) (node (node (node (node (lf 548871) (lf 3375425) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 1026937276360065108) (lf 11745419427) (lf 11745419427)) (node (lf 12953559225) (lf 135799081533452) (lf 12953559225) (lf 12953559225)) (node (lf 1843423) (lf 108861046964236) (lf 1843423) (lf 1843423))) (node (node (lf 13490135177) (lf 3408231) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 16577331248) (lf 14027399305) (lf 14027399305)) (node (lf 201219084435502) (lf 792711602964267022) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 31338296188937) (lf 954870333587488792) (lf 31338296188937) (lf 31338296188937)) (node (lf 516119) (lf 8265105202209998159902) (lf 516119) (lf 516119)) (node (lf 14295916691) (lf 1112510065246175268) (lf 14295916691) (lf 14295916691)) (node (lf 13946306041455445753914) (lf 120958896275516) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 855771350710796430) (lf 954870334929666092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570810925) (lf 1080987068756918336) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070875) (lf 103363220307976) (lf 14967070875) (lf 14967070875)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 123158389522528) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940565910847266882) (lf 891789700019830796) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6778806309) (lf 882782497342226444) (lf 6778806309) (lf 6778806309))) (node (node (lf 9961593105863866925062) (lf 3359091) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 8264979100320919928860) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 16577593424) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 7674638246268285353998) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 900827138327379996) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023575) (lf 9298185926231953539112) (lf 2023575) (lf 2023575)) (node (lf 134705007206597) (lf 936856486645727300) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599005) (lf 7231862351899992031258) (lf 16980599005) (lf 16980599005))) (node (node (lf 10625612834976808796184) (lf 1008901980485607470) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 1135030259722158176) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492374438441811996) (lf 792708304429383688) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3195163) (lf 8191291207615796346916) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 139651063988344) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768159698950) (lf 1112479277443743758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 8117360102938608271372) (lf 6912794663) (lf 6912794663))) (node (node (lf 96766553849992) (lf 3375485) (lf 96766553849992) (lf 96766553849992)) (node (lf 11879686313) (lf 9371909845535072895004) (lf 11879686313) (lf 11879686313)) (node (lf 778319) (lf 990890334647713818) (lf 778319) (lf 778319)) (node (lf 8121131093) (lf 90170288537626) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384602653) (lf 878307491057238046) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 8265096202707324796972) (lf 12953526441) (lf 12953526441)) (node (lf 15101255893) (lf 999907975236206643) (lf 15101255893) (lf 15101255893)) (node (lf 1148555360443547838) (lf 7674737332057157451802) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 55528894275619) (lf 1144021519816441908) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592303) (lf 135798813097992) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001951) (lf 7674638242969750470664) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408169) (lf 7674737355146901635140) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288702989) (lf 9297870667660967264284) (lf 3288702989) (lf 3288702989)) (node (lf 13490512069) (lf 999897533097164814) (lf 13490512069) (lf 13490512069)) (node (lf 131956832239784) (lf 90169483231246) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 5838675991) (lf 109964249595915) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 1144000075715772444) (lf 1482805) (lf 1482805)) (node (lf 184724396580936) (lf 122052099334176) (lf 184724396580936) (lf 184724396580936)) (node (lf 991351) (lf 96768029491236) (lf 991351) (lf 991351))) (node (node (lf 52229017165847) (lf 878307491728326696) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026805) (lf 9298167915131978907694) (lf 35738222026805) (lf 35738222026805)) (node (lf 6376104027) (lf 8117197971152999383048) (lf 6376104027) (lf 6376104027)) (node (lf 3162371) (lf 990888681219162144) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 1035935129564659776) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 990890333439754248) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 8191345235418162102280) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1135023667417153620) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 792710503654096908) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 693631310576697356) (lf 15101305041) (lf 15101305041))) (node (node (lf 122891) (lf 3178861) (lf 122891) (lf 122891)) (node (lf 4228259887) (lf 9297933718055750565916) (lf 4228259887) (lf 4228259887)) (node (lf 647179) (lf 16577429564) (lf 647179) (lf 647179)) (node (lf 1974481) (lf 936826793187606542) (lf 1974481) (lf 1974481))) (node (node (lf 10268893321) (lf 1035935126880305176) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 7084324435803647606824) (lf 1564857) (lf 1564857)) (node (lf 1744981) (lf 1112496871911751728) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 120959433146436) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552427150) (lf 1035935128222482476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 95509714830349899919622172) (lf 131954818089032) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555817045) (lf 120955406614536) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162383) (lf 7231970443788607258660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 131956697751652) (lf 11342766245) (lf 11342766245)) (node (lf 11953940565910645915652) (lf 1112510063635562508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 999876089398689804) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 3539315) (lf 11745353871) (lf 11745353871)) (node (lf 35737416605737) (lf 9297996768450533867548) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432077) (lf 16577691740) (lf 14027432077) (lf 14027432077)) (node (lf 2023651) (lf 7305757407988951777294) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952629915) (lf 1026927927893983260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 8264952087519248678956) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 990899678147739716) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549821) (lf 8191093043734633545754) (lf 16980549821) (lf 16980549821))) (node (node (lf 10625756967207516209176) (lf 131954482987054) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 114361222750288) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053717661) (lf 936823494652723208) (lf 139103053717661) (lf 139103053717661)) (node (lf 3359007) (lf 7674728336952530599984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 4764852231) (lf 4764852231)) (node (lf 12550791331) (lf 1080973871932833816) (lf 12550791331) (lf 12550791331)) (node (lf 8486430125394151096454) (lf 882803942785318926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 8117414146134136815628) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 114361021612168) (lf 3539325) (lf 114361021612168) (lf 114361021612168)) (node (lf 16174686377) (lf 1008892086491807772) (lf 16174686377) (lf 16174686377)) (node (lf 14966989007) (lf 98418102239264) (lf 14966989007) (lf 14966989007)) (node (lf 8389566517) (lf 108861986488346) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 1008893184392585246) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 14430052505) (lf 1112510068198965328) (lf 14430052505) (lf 14430052505)) (node (lf 17114734817) (lf 8191291202118238208026) (lf 17114734817) (lf 17114734817))) (node (node (lf 55528088969221) (lf 1008913531397734458) (lf 55528088969221) (lf 55528088969221)) (node (lf 8523341883) (lf 806241099449761800) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451359) (lf 7305757404690416893960) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522857) (lf 8191291225207982391364) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009357) (lf 7084306414808068325404) (lf 4094009357) (lf 4094009357)) (node (lf 14027399367) (lf 12013748250) (lf 14027399367) (lf 14027399367)) (node (lf 131956697792680) (lf 108861181181966) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10268893331) (lf 13087211531) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 1080956280149180446) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 1112492473059868708) (lf 16174948557) (lf 16174948557)) (node (lf 2089207) (lf 114360215797796) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 1008913530189774888) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087635) (lf 639585916024897544) (lf 6376087635) (lf 6376087635)) (node (lf 3326211) (lf 990895278289027104) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113757855906) (lf 1144021520621748288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356162593) (lf 1112467182681440268) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051153) (lf 6493893502061884063756) (lf 53332690051153) (lf 53332690051153)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1035937878545055816) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 693631311851765772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348640) (lf 8190993956846249820172) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 10268778631) (lf 3342691) (lf 10268778631) (lf 10268778631)) (node (lf 11611185293) (lf 9297915703657241051164) (lf 11611185293) (lf 11611185293)) (node (lf 14027399365) (lf 2023456) (lf 14027399365) (lf 14027399365)) (node (lf 24428445740) (lf 6493947546356924235790) (lf 24428445740) (lf 24428445740))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 1080958479172468766) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107603027) (lf 891811143516471332) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161144) (lf 108863462883376) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 87421577519247) (lf 1135014319756378152) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 1080987067951611956) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357961242) (lf 7305550239107557474312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 936857579513495584) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 1135024766928781398) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 1112492471449255948) (lf 1614019) (lf 1614019)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779))) (node (node (lf 1206988891270258698) (lf 3342701) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702695) (lf 8264925057125391384604) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 13288128563) (lf 1794253) (lf 1794253)) (node (lf 1007715) (lf 7231862345302922264590) (lf 1007715) (lf 1007715))) (node (node (lf 50029859676187) (lf 878288799225069596) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466535) (lf 8412553059507934543912) (lf 1466535) (lf 1466535)) (node (lf 1531287650685304900) (lf 891816092325429308) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9372081034554964132026) (lf 120960238452816) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749209) (lf 1135014320024813612) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 9298185950421209350228) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 6936669400828223897608) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326223) (lf 7674728330355460833316) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 11879653541) (lf 126456924405862) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 9530433550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845))) (node (node (lf 11879440521) (lf 3449251) (lf 11879440521) (lf 11879440521)) (node (lf 11879702701) (lf 1080973872201269276) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 1112479278249050138) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7674737325460087685134) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477275) (lf 1144021518205829148) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 837764096744439852) (lf 8120705081) (lf 8120705081)) (node (lf 14430134423) (lf 1112511166905303108) (lf 14430134423) (lf 14430134423)) (node (lf 8523833439) (lf 8191147086930162090010) (lf 8523833439) (lf 8523833439))) (node (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 139100905906333) (lf 12013600776) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298154428528259072156) (lf 7231862342004387381256) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326241) (lf 8191246178216592326704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124066) (lf 7379409283991684235292) (lf 128655344124066) (lf 128655344124066)) (node (lf 40136939708425) (lf 891790799531458574) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175128745) (lf 8117459182130410602508) (lf 16175128745) (lf 16175128745))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1026906485001322524) (lf 483379) (lf 483379)) (node (lf 999913480378695822) (lf 107764152565792) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980549845) (lf 11811553312) (lf 16980549845) (lf 16980549845))) (node (node (lf 120958896808076) (lf 131954482855966) (lf 120958896808076) (lf 120958896808076)) (node (lf 105016045559963) (lf 131952939040812) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159665344712) (lf 5682227753418909384712) (lf 123159665344712) (lf 123159665344712)) (node (lf 16980385985) (lf 891802890870751264) (lf 16980385985) (lf 16980385985))) (node (node (lf 88255274414894044026257412) (lf 1135014320964337722) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 1112496869227397128) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424395685918) (lf 8117450172732132589576) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 8191345275000580702288) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 6912598055) (lf 1135017070347386952) (lf 6912598055) (lf 6912598055)) (node (lf 11806208974138999439392) (lf 76969236758540) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 123710025212113) (lf 96766418878476) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11342520453) (lf 3506533) (lf 11342520453) (lf 11342520453)) (node (lf 103915728511117) (lf 6862963500321660567580) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 16577232932) (lf 13490495625) (lf 13490495625)) (node (lf 8523669551) (lf 7674539167076483022862) (lf 8523669551) (lf 8523669551))) (node (node (lf 7895918115861830975622) (lf 878304192119652376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466983) (lf 8412580075608140677150) (lf 466983) (lf 466983)) (node (lf 102157552558725185994768402) (lf 990882084149420068) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 107764756545596) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592731) (lf 878304193461829676) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311917) (lf 1026922977675739194) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853147) (lf 9127067656) (lf 14832853147) (lf 14832853147)) (node (lf 3326217) (lf 999913472794427424) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 131956428505155) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1613893) (lf 1112496869495832588) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 738667307118886924) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 9371729701549977747484) (lf 11745419407) (lf 11745419407)) (node (lf 1925327) (lf 13959299123) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 8191093037137563779086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 878300893853155356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 8265096200508301541416) (lf 2023615) (lf 2023615)) (node (lf 14832804037) (lf 891820490371940420) (lf 14832804037) (lf 14832804037)) (node (lf 8389566557) (lf 936833390257373210) (lf 8389566557) (lf 8389566557))) (node (node (lf 53328528777241) (lf 878307492130979886) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 9298185957018279116896) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839366271999406669852) (lf 8117261021547782684680) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3408153) (lf 8117459195324550135844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 138554572824700) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 135799215751182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099004218327990436) (lf 7231916387398939181068) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14026907785) (lf 3187075) (lf 14026907785) (lf 14026907785)) (node (lf 12953460911) (lf 9298113862040845713436) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 1112497969947000858) (lf 6375989319) (lf 6375989319)) (node (lf 2007157) (lf 8191291195521168441358) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 878300893987373086) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 8265042159511796252716) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 990900781685899334) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816735) (lf 7674728324857902694426) (lf 17114816735) (lf 17114816735))) (node (node (lf 1351717) (lf 131954483036212) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 1112473779482869768) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701915) (lf 8191093033839028895752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7305793462074738245692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 8412426952121298173980) (lf 3288703013) (lf 3288703013)) (node (lf 1477220814650114056) (lf 936826795805245454) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15369576617) (lf 8191345237617185357836) (lf 15369576617) (lf 15369576617))) (node (node (lf 1237015) (lf 107214463729675) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 1135039057962696732) (lf 1532083) (lf 1532083)) (node (lf 1513262256791076936) (lf 108863664209952) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 13959299104) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636831121435) (lf 878296496611885096) (lf 34636831121435) (lf 34636831121435)) (node (lf 16845856923) (lf 1080973873409228846) (lf 16845856923) (lf 16845856923)) (node (lf 123159665246360) (lf 7231754255613330292744) (lf 123159665246360) (lf 123159665246360)) (node (lf 139654889996480) (lf 882802288551657504) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 99517413531813) (lf 963877535526600768) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 1112497968739041288) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194702) (lf 8191246156226359771144) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375413)))) (node (node (node (node (lf 286731) (lf 3408193) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1035944475614822484) (lf 15503515811) (lf 15503515811)) (node (lf 12953559217) (lf 738667308125552652) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 114358605185036) (lf 15101321425) (lf 15101321425))) (node (node (lf 13490266249) (lf 3424615) (lf 13490266249) (lf 13490266249)) (node (lf 26941189316623) (lf 8412490002516081475612) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 12616958003) (lf 14027399305) (lf 14027399305)) (node (lf 201217473626158) (lf 846754799298019342) (lf 201217473626158) (lf 201217473626158))) (node (node (lf 1261038684137005078) (lf 963877532842246168) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 319511) (lf 1080981568916996126) (lf 319511) (lf 319511)) (node (lf 14698602707) (lf 999889283538378788) (lf 14698602707) (lf 14698602707)) (node (lf 17114833147) (lf 122058407919676) (lf 17114833147) (lf 17114833147))) (node (node (lf 999886538786652302) (lf 963877534184423468) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570810909) (lf 1144046259633373248) (lf 68723570810909) (lf 68723570810909)) (node (lf 14698569883) (lf 107761266884616) (lf 14698569883) (lf 14698569883)) (node (lf 3260685) (lf 7674638258362913259556) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218129416) (lf 1135030264486920288) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11953868501719538221060) (lf 1112497969007476748) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 55531981545509) (lf 891789696731185164) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9961593105864873598986) (lf 3391859) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189365801) (lf 8412553052910864777244) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053962173398220994) (lf 14764703795) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007251) (lf 8117360104038119899150) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776339) (lf 954870333855924252) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 1134999473396580392) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1098999269653364932) (lf 1112503470323793988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980598973) (lf 7305649328194964455450) (lf 16980598973) (lf 16980598973))) (node (node (lf 10625756950164884652056) (lf 1008913530592428078) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 1135032458745413732) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103322218709) (lf 846751500763136008) (lf 139103322218709) (lf 139103322218709)) (node (lf 3244315) (lf 8191345250811324891172) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 4764803079) (lf 4764803079)) (node (lf 12550791341) (lf 7084261376612771282968) (lf 12550791341) (lf 12550791341)) (node (lf 127008023060679) (lf 792711607729127438) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400238163494748198) (lf 8191147079233580695564) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 114358739894408) (lf 3391869) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953460909) (lf 8412724189696705167388) (lf 12953460909) (lf 12953460909)) (node (lf 6375989263) (lf 999897533902471194) (lf 6375989263) (lf 6375989263)) (node (lf 8121131061) (lf 96767358402586) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569869) (lf 900827138461597726) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 8412670155297269645356) (lf 12953526425) (lf 12953526425)) (node (lf 14430150809) (lf 999907980940656710) (lf 14430150809) (lf 14430150809)) (node (lf 17114833137) (lf 8117459189826991996954) (lf 17114833137) (lf 17114833137))) (node (node (lf 29140078370853) (lf 878307492936286266) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 738665109102297096) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 8117360100739585015816) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424553) (lf 8117459212916736180292) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 9371657643955939688476) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 999877190588547086) (lf 13490512069) (lf 13490512069)) (node (lf 1080990369708572840) (lf 96766553096206) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 2080563219) (lf 123158389325835) (lf 2080563219) (lf 2080563219)) (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 135804584968224) (lf 14027448521) (lf 14027448521)) (node (lf 1040503) (lf 103365099356196) (lf 1040503) (lf 1040503))) (node (node (lf 34636831121423) (lf 900827139132686376) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026797) (lf 9298185929530488422446) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869907) (lf 8190984947447971807240) (lf 6241869907) (lf 6241869907)) (node (lf 3195139) (lf 999895880608120864) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 131954483134528) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1112510063367127048) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 78074720927756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1144030866671910996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 806241099718197260) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 6051225687487578062860) (lf 1843409) (lf 1843409))) (node (node (lf 221195) (lf 3195245) (lf 221195) (lf 221195)) (node (lf 3288719375) (lf 9371720694350722990108) (lf 3288719375) (lf 3288719375)) (node (lf 745539) (lf 13153894451) (lf 745539) (lf 745539)) (node (lf 1974449) (lf 990869989521358862) (lf 1974449) (lf 1974449))) (node (node (lf 12416393353) (lf 131954482806808) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 8264916056523206393896) (lf 1515687) (lf 1515687)) (node (lf 51132995625029) (lf 1112497971423395888) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114816747) (lf 122058944790596) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 131952938418187) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714816837451367415836) (lf 1135039060915486792) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725987057755) (lf 122054918258696) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211535) (lf 7305757420083579682852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 4630618117) (lf 4630618117)) (node (lf 11879653543) (lf 125357412778084) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 999897532962947084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604253569890156580) (lf 6493992581253686394892) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1369121227842879528) (lf 9371783744745506291740) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832738501) (lf 14899634270) (lf 14832738501) (lf 14832738501)) (node (lf 2023603) (lf 7305793436785970806798) (lf 2023603) (lf 2023603))) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 1080962878158569516) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248672278) (lf 1112510067393658948) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980353213) (lf 7231916395095520575514) (lf 16980353213) (lf 16980353213))) (node (node (lf 2617548835) (lf 107214061633582) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472861) (lf 806221308240166920) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344076) (lf 990866690986475528) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3440927) (lf 8117450194722365145136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (node (lf 102266259734690) (lf 6198817663272125448220) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466154191170060422) (lf 882783600276701198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128805) (lf 7305793435686459179020) (lf 16175128805) (lf 16175128805))) (node (node (lf 114361021595784) (lf 3359103) (lf 114361021595784) (lf 114361021595784)) (node (lf 16174817457) (lf 9298167905236374257692) (lf 16174817457) (lf 16174817457)) (node (lf 14027448463) (lf 135801497583648) (lf 14027448463) (lf 14027448463)) (node (lf 7852564565) (lf 114359544709146) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730829) (lf 1008913529518686238) (lf 121508719730829) (lf 121508719730829)) (node (lf 11585104751533025091634) (lf 1080987067414741036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101239497) (lf 999920069864292403) (lf 15101239497) (lf 15101239497)) (node (lf 17114734785) (lf 8191345245313766752282) (lf 17114734785) (lf 17114734785))) (node (node (lf 55528894341157) (lf 1026927929907249210) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 846775145363636232) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 8117414143935113560072) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359023) (lf 8191345268403510935620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686309) (lf 7822176177757792567324) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614601) (lf 10335739930) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925347) (lf 114358739402766) (lf 1925347) (lf 1925347))) (node (node (lf 10671562903) (lf 138551552344075) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 6641602572536254922782) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 882795691481915428) (lf 15101206729) (lf 15101206729)) (node (lf 2023655) (lf 120957285662756) (lf 2023655) (lf 2023655))) (node (node (lf 86440483642843358226989070) (lf 1026927928699289640) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064504349) (lf 8265006135112823734324) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255168603) (lf 6051171642093026263048) (lf 8255168603) (lf 8255168603)) (node (lf 3416479) (lf 891820483057057824) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 954873085252239432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 9395658764) (lf 35738222010417) (lf 35738222010417)) (node (lf 53332690051105) (lf 6936615359831718608908) (lf 53332690051105) (lf 53332690051105)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 2751782947) (lf 131954817695811) (lf 2751782947) (lf 2751782947)) (node (lf 11806208975238779568160) (lf 806229005090111500) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585320401457250336) (lf 84671790792716) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11342520455) (lf 3375461) (lf 11342520455) (lf 11342520455)) (node (lf 12684992653) (lf 9371702679952213475356) (lf 12684992653) (lf 12684992653)) (node (lf 14027399365) (lf 11006271524) (lf 14027399365) (lf 14027399365)) (node (lf 24428642348) (lf 6936669404126758780942) (lf 24428642348) (lf 24428642348))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 7084360459103108497438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5704933395) (lf 1112497970618089508) (lf 5704933395) (lf 5704933395)) (node (lf 2056315) (lf 114361021104176) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 1144021519011135528) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977629) (lf 8412580091001303466042) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967087323) (lf 8117206978352254140424) (lf 14967087323) (lf 14967087323)) (node (lf 3211529) (lf 990900775847247904) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1026943873429831776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 882782497342382092) (lf 1630403) (lf 1630403)) (node (lf 15369789603) (lf 7674539165976971395084) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652997285959254020) (lf 3162479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 8412499009715336232988) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 13289021510) (lf 1925325) (lf 1925325)) (node (lf 1007699) (lf 7305649321597894688782) (lf 1007699) (lf 1007699))) (node (node (lf 50029859659795) (lf 878294296783290396) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466519) (lf 9297996775047603634216) (lf 1466519) (lf 1466519)) (node (lf 14832804051) (lf 1112497972228702268) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 122059750096976) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 1144021519279570988) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 1135023662652391508) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 7231817306008113594376) (lf 53332555767837) (lf 53332555767837)) (node (lf 3358995) (lf 8117450188125295378468) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 1135033563021803622) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 16577052686) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8117306059743079727116) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026924169) (lf 3473785) (lf 14026924169) (lf 14026924169)) (node (lf 106114751783081) (lf 8265096193911231774748) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376005711) (lf 846775146571595802) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 8117459183229922230286) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521691) (lf 878294296917508126) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825541145) (lf 9371783753541599313964) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 936857586157355078) (lf 14967038151) (lf 14967038151)) (node (lf 8523833407) (lf 7231970438291049119770) (lf 8523833407) (lf 8523833407))) (node (node (lf 15235063971) (lf 954870335466537012) (lf 15235063971) (lf 15235063971)) (node (lf 7084401006900703232156) (lf 9127780360) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298167940976408625308) (lf 7305649318299359805448) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3391779) (lf 8117504237917893689392) (lf 3391779) (lf 3391779)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 7822131141761518780444) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 1112497969141694478) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503794345) (lf 8191246158425383026700) (lf 15503794345) (lf 15503794345))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 9298185919634883772444) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 107760126033952) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 12616957984) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 107212987891742) (lf 1302559) (lf 1302559)) (node (lf 12685107355) (lf 1135001672419835948) (lf 12685107355) (lf 12685107355)) (node (lf 1008923978503880856) (lf 630578716770140168) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16175079617) (lf 936838887815544864) (lf 16175079617) (lf 16175079617))) (node (node (lf 88255274414894044227608580) (lf 1144021520219095098) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 891787497708085256) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 8191237149027105013768) (lf 123710025162911) (lf 123710025162911)) (lf 3244337)))) (node (node (node (node (lf 155655) (lf 3309885) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1144024269602144328) (lf 11745435815) (lf 11745435815)) (node (lf 12953575613) (lf 98415686189068) (lf 12953575613) (lf 12953575613)) (node (lf 15101321437) (lf 103363488743436) (lf 15101321437) (lf 15101321437))) (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 7084324429206577840156) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 11811577904) (lf 13490495625) (lf 13490495625)) (node (lf 8523472943) (lf 8117261024846317568014) (lf 8523472943) (lf 8523472943))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 466967) (lf 1080969474288910366) (lf 466967) (lf 466967)) (node (lf 14430150867) (lf 990890335318802468) (lf 14430150867) (lf 14430150867)) (node (lf 8523833435) (lf 108864268189756) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606218043535) (lf 878307491996762156) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311901) (lf 1080973874617188416) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070931) (lf 90169080578056) (lf 14967070931) (lf 14967070931)) (node (lf 3178765) (lf 6936768495413189017636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 131956429316192) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 55531042054213) (lf 891789696731340812) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 792710503452639244) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750407) (lf 3342703) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819226767) (lf 7084387479601361141788) (lf 12819226767) (lf 12819226767)) (node (lf 1794243) (lf 13960110160) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 7231916388498450808846) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 9298113868637915480104) (lf 1368215) (lf 1368215)) (node (lf 16443482325) (lf 891820486345408580) (lf 16443482325) (lf 16443482325)) (node (lf 8389369917) (lf 990876586591125530) (lf 8389369917) (lf 8389369917))) (node (node (lf 53330676293661) (lf 900827139535339566) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 131956428701792) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492374438441861148) (lf 8191047997842755108872) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3490073) (lf 8191246171619522560036) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3260753) (lf 1006706695) (lf 1006706695)) (node (lf 11879653513) (lf 139654084452478) (lf 11879653513) (lf 11879653513)) (node (lf 98530627489893313900199942) (lf 738668407637180430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7305703363693911605260) (lf 1892455) (lf 1892455))) (node (node (lf 14027202701) (lf 3219847) (lf 14027202701) (lf 14027202701)) (node (lf 16174686383) (lf 9371900838335818137628) (lf 16174686383) (lf 16174686383)) (node (lf 647239) (lf 936833390257528858) (lf 647239) (lf 647239)) (node (lf 8389599349) (lf 8191345238716696985614) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477261) (lf 878304192522305566) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 1080973873275011116) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 990900777659367494) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816703) (lf 8117450182627737239578) (lf 17114816703) (lf 17114816703))) (node (node (lf 24741763391523) (lf 107214464286772) (lf 24741763391523) (lf 24741763391523)) (node (lf 1564735) (lf 74770213502984) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 7231916385199915925512) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326245) (lf 8117450201319434911804) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 1080950782456741916) (lf 33538393350157) (lf 33538393350157)) (node (lf 1477224663142154248) (lf 990890333842407438) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16174882985) (lf 84671925010446) (lf 16174882985) (lf 16174882985))) (node (node (lf 1677910035) (lf 107214866432011) (lf 1677910035) (lf 1677910035)) (node (lf 1466531) (lf 1144046257217454108) (lf 1466531) (lf 1466531)) (node (lf 184723389923400) (lf 135802974158880) (lf 184723389923400) (lf 184723389923400)) (node (lf 1135041811574325428) (lf 14764703776) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 52229017165851) (lf 878300894658461736) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 9298059828740921819182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123159531028632) (lf 7305541231908302716936) (lf 123159531028632) (lf 123159531028632)) (node (lf 139654084690112) (lf 891809487940616224) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 936847137911209992) (lf 17114325179) (lf 17114325179)) (node (lf 8265145767599913156766) (lf 8117504215927661133832) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 131955624009812) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 806234502648332300) (lf 12953526449) (lf 12953526449)) (node (lf 15101305041) (lf 120955675049996) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719399) (lf 1080958479038251036) (lf 3288719399) (lf 3288719399)) (node (lf 1646729) (lf 12617932860) (lf 1646729) (lf 1646729)) (node (lf 201219084238894) (lf 882783596853854222) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 1261038683667218440) (lf 1008913529116033048) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 93696104730989123072213014) (lf 1080987066475216926) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134419) (lf 999897534573559844) (lf 14430134419) (lf 14430134419)) (node (lf 16980599019) (lf 108864805060676) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459926) (lf 1008913530458210348) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570745373) (lf 1080981571735568456) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846119067) (lf 108860778528776) (lf 16846119067) (lf 16846119067)) (node (lf 3293453) (lf 8117360116132747804708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 1144037463741677664) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 936847138179645452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 936825693675978764) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 3473779) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 1080966175619760156) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432133) (lf 14765416540) (lf 14027432133) (lf 14027432133)) (node (lf 2007219) (lf 8191147080333092323342) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 963877533110681628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 9372080988917983051816) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 990899676335603763) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 7674584209669826576410) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10625756967207516225564) (lf 1026927929101942830) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 1144039658134372452) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890928797) (lf 882780298318970888) (lf 123709890928797) (lf 123709890928797)) (node (lf 3277083) (lf 7231970450385677025328) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 12550774947) (lf 1080950782188306456) (lf 12550774947) (lf 12550774947)) (node (lf 8486466157489772093634) (lf 846775145766289422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15504007367) (lf 7231970430594467725324) (lf 15504007367) (lf 15504007367))) (node (node (lf 936845489046913160) (lf 3416479) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 16174686381) (lf 8486511165991677591580) (lf 16174686381) (lf 16174686381)) (node (lf 647183) (lf 1112511164086730778) (lf 647183) (lf 647183)) (node (lf 8389566565) (lf 103364428267546) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186381) (lf 954870333990141982) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524441) (lf 1080980470344876076) (lf 12416524441) (lf 12416524441)) (node (lf 15101255881) (lf 990906273405468723) (lf 15101255881) (lf 15101255881)) (node (lf 17114833121) (lf 8191246166121964421146) (lf 17114833121) (lf 17114833121))) (node (node (lf 55528357437477) (lf 900827140340645946) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 806234502379896840) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451415) (lf 8191147077034557440008) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 8191246189211708604484) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666164743) (lf 3162463) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094009381) (lf 6346436651858344083484) (lf 4094009381) (lf 4094009381)) (node (lf 110514274869385) (lf 1112511163281424398) (lf 110514274869385) (lf 110514274869385)) (node (lf 126459139653800) (lf 103363622961166) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 2080563207) (lf 125357412614155) (lf 2080563207) (lf 2080563207)) (node (lf 11363716799950966136882) (lf 6346436652957855711262) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 806241101328810020) (lf 14027432137) (lf 14027432137)) (node (lf 974951) (lf 107763145932836) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 954870334661230632) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 1135002771931463726) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255152219) (lf 78074452492296) (lf 8255152219) (lf 8255152219)) (node (lf 3227907) (lf 882808885621522464) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436549) (lf 107215269593152) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 999897532694511624) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 639588115048153100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1008923977362178134) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 1112485874379390988) (lf 581699) (lf 581699)) (node (lf 6913040483) (lf 6493947545257412608012) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 6862972507520915324956) (lf 3154436111) (lf 3154436111)) (node (lf 1486237360290545674) (lf 13154803780) (lf 1486237360290545674) (lf 1486237360290545674)) (node (lf 16174948529) (lf 999877188910317582) (lf 16174948529) (lf 16174948529))) (node (node (lf 101165338640520) (lf 107212585238552) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515671) (lf 8412490009113151242280) (lf 1515671) (lf 1515671)) (node (lf 64327672045637) (lf 936847140595564592) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114816731) (lf 114362497499206) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022470681) (lf 131952938606636) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899516968988) (lf 1135017065582624840) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718605909) (lf 693629111553441800) (lf 68725718605909) (lf 68725718605909)) (node (lf 3244303) (lf 8117414159328276348964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 1135032463510175844) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 1112511163147206668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 6936714439023520940044) (lf 15369789637) (lf 15369789637))) (node (node (lf 9597722761) (lf 3375481) (lf 9597722761) (lf 9597722761)) (node (lf 1369129474381430828) (lf 8412580074508629049372) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13758931085) (lf 16577708126) (lf 13758931085) (lf 13758931085)) (node (lf 2056419) (lf 7674728318260832927758) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621714) (lf 131954482839580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248573974) (lf 999906875724562483) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664395965) (lf 7305703371390492999706) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6644080675) (lf 1135014320159031342) (lf 6644080675) (lf 6644080675)) (node (lf 103915996946589) (lf 1112466082901360648) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265136760400524181660) (lf 999873890375434248) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178785) (lf 8191237171017337569328) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 128654538801314) (lf 6346391615862070296604) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489704943750) (lf 1112496869630050318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023753) (lf 7674728317161321299980) (lf 15504023753) (lf 15504023753))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320616) (lf 9371954881531346681884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14966972615) (lf 103358119960608) (lf 14966972615) (lf 14966972615)) (node (lf 7852564533) (lf 120956614574106) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364630364300) (lf 1026927928028200990) (lf 103364630364300) (lf 103364630364300)) (node (lf 94905178124558541550665754) (lf 9298167914032467279916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101239449) (lf 999920075568562268) (lf 15101239449) (lf 15101239449)) (node (lf 17114603713) (lf 792723697592205344) (lf 17114603713) (lf 17114603713))) (node (node (lf 88253503491431971867082756) (lf 1035935129162006586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 1112492471180820488) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 8191201120230085984264) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3408175) (lf 8117504250012521594950) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12685025453) (lf 8264898035527627112476) (lf 12685025453) (lf 12685025453)) (node (lf 1646791) (lf 417824) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 120955809267726) (lf 2056427) (lf 2056427))) (node (node (lf 10268893319) (lf 139651063988235) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 7084324430306089467934) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 882803944261713956) (lf 16174948553) (lf 16174948553)) (node (lf 2023639) (lf 122056797306916) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 1035935127954047016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 8412580087702768582708) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 6493893499862860808200) (lf 6376087579) (lf 6376087579)) (node (lf 3514795) (lf 936856480001851424) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 963880284506996808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010401) (lf 12013633548) (lf 35738222010401) (lf 35738222010401)) (node (lf 53332689952801) (lf 7231763265011608305676) (lf 53332689952801) (lf 53332689952801)) (lf 3473719))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 131954818703432) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779502624) (lf 693631316415168524) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401323032608) (lf 9395503116) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 92919001325703) (lf 3391845) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511141) (lf 6420241642551826022428) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 12013830180) (lf 114912455598217) (lf 114912455598217)) (node (lf 200119438573612) (lf 7231817309306648477710) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 14429708439) (lf 878297595049787416) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675319574692) (lf 1080962877219045406) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6107619411) (lf 936847139790258212) (lf 6107619411) (lf 6107619411)) (node (lf 8523849851) (lf 120958090969136) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 878297596391964716) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 1080973874214535226) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 8190993954647226564616) (lf 14832853203) (lf 14832853203)) (node (lf 3227913) (lf 999907975236206624) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 1035951072684589152) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 882803942651101196) (lf 1728707) (lf 1728707)) (node (lf 15772475619) (lf 8117261023746805940236) (lf 15772475619) (lf 15772475619))) (node (node (lf 11611119757) (lf 3211631) (lf 11611119757) (lf 11611119757)) (node (lf 11879702671) (lf 783712105122873372) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 13288529990) (lf 1695939) (lf 1695939)) (node (lf 1007667) (lf 7674584203072756809742) (lf 1007667) (lf 1007667))) (node (node (lf 50031738740763) (lf 878296495806578716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564839) (lf 8265006128515753967656) (lf 1564839) (lf 1564839)) (node (lf 14295916741) (lf 990895284127760444) (lf 14295916741) (lf 14295916741)) (node (lf 8389615709) (lf 122060555403356) (lf 8389615709) (lf 8389615709))) (node (node (lf 53330676293663) (lf 878300895061114926) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665325) (lf 1080987070233313366) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057693) (lf 7305604282303086018568) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391763) (lf 8191237164420267802660) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 12416524453) (lf 1144040762276560998) (lf 12416524453) (lf 12416524453)) (node (lf 56630151028807) (lf 98415820406798) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369543845) (lf 8191093036038052151308) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027202703) (lf 3506553) (lf 14027202703) (lf 14027202703)) (node (lf 11879702697) (lf 8412670146501176623132) (lf 11879702697) (lf 11879702697)) (node (lf 663631) (lf 882803943590625306) (lf 663631) (lf 663631)) (node (lf 1728691) (lf 8191246159524894654478) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 878296495940796446) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 9298023798844391161900) (lf 8120639529) (lf 8120639529)) (node (lf 14967038103) (lf 1112503470458011718) (lf 14967038103) (lf 14967038103)) (node (lf 8523604031) (lf 7305757414586021543962) (lf 8523604031) (lf 8523604031))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697964) (lf 16577003528) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1826911) (lf 7674584199774221926408) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8191291214212866113584) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350181) (lf 7895918118056491204636) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 936826793187762190) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175112393) (lf 8117504218126684389388) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161240211) (lf 107212852920331) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 9371972895929856196636) (lf 417811) (lf 417811)) (node (lf 53331750412361) (lf 135802839924768) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547861) (lf 13153894432) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454295) (lf 1135014319085289502) (lf 18144022454295) (lf 18144022454295)) (node (lf 16845873339) (lf 1144008871808794668) (lf 16845873339) (lf 16845873339)) (node (lf 123159665344664) (lf 6493884492663606050824) (lf 123159665344664) (lf 123159665344664)) (node (lf 139654890127584) (lf 990882084149297184) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 99517413499043) (lf 900827140743299136) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 891811141637423112) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 7674737322161552801800) (lf 140202833862815) (lf 140202833862815)) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 1008922877850550356) (lf 15503532199) (lf 15503532199)) (node (lf 12953575601) (lf 76973800161292) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 107761535320076) (lf 15101321425) (lf 15101321425))) (node (node (lf 11342651529) (lf 3359079) (lf 11342651529) (lf 11342651529)) (node (lf 846773498580074636) (lf 7822194192156302082076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712329) (lf 12013928496) (lf 1712329) (lf 1712329)) (node (lf 201219084435534) (lf 738668406630514702) (lf 201219084435534) (lf 201219084435534))) (node (node (lf 18143619768329) (lf 900827138058944536) (lf 18143619768329) (lf 18143619768329)) (node (lf 516135) (lf 1080973872335487006) (lf 516135) (lf 516135)) (node (lf 14698586323) (lf 990882085961695268) (lf 14698586323) (lf 14698586323)) (node (lf 8523833403) (lf 114361826410556) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 900827139401121836) (lf 122608365592719) (lf 122608365592719)) (node (lf 33538661785629) (lf 1080981571198697536) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846151899) (lf 96766150443016) (lf 16846151899) (lf 16846151899)) (node (lf 3195149) (lf 7231916400593078714404) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724715757726105608) (lf 123153356161035) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 55531042021381) (lf 891811141905858572) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806341) (lf 846753699786391564) (lf 6778806341) (lf 6778806341))) (node (node (lf 9961593097067773902854) (lf 3482023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 7822257242551085383708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925315) (lf 13959618640) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 7305703364793423233038) (lf 2056437) (lf 2056437))) (node (node (lf 102815008792731) (lf 878307490923020316) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (node (lf 16443416773) (lf 1112497972765573188) (lf 16443416773) (lf 16443416773)) (node (lf 14020088513050675216444) (lf 6493992588950267789338) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 53330676293657) (lf 954870335063883822) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 1144046261780856928) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492372788973043740) (lf 738665108095631368) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3162395) (lf 8117504231320823922724) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 12416524425) (lf 138551552344184) (lf 12416524425) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 806234502782550030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024071) (lf 7674638245168773726220) (lf 6913024071) (lf 6913024071))) (node (node (lf 14027202697) (lf 3309947) (lf 14027202697) (lf 14027202697)) (node (lf 106114751766697) (lf 8265105201110486532124) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302181903) (lf 936833392875012122) (lf 5302181903) (lf 5302181903)) (node (lf 8121131109) (lf 10335027226) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521677) (lf 864777994370547742) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 9298059827641410191404) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1112510067527876678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114587327) (lf 8191237158922709663770) (lf 17114587327) (lf 17114587327))) (node (node (lf 55528088969251) (lf 1135014320561684532) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592315) (lf 98415417753608) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701911) (lf 7305703361494888349704) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375401) (lf 8117459208518689669180) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 13356032135) (lf 13356032135)) (node (lf 4094042157) (lf 711654511084814364) (lf 4094042157) (lf 4094042157)) (node (lf 1477224663142137864) (lf 999877188910473230) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131956832239816) (lf 9529720846) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 2080579607) (lf 107215269134347) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1134992876326813724) (lf 1466515) (lf 1466515)) (node (lf 184724396580942) (lf 120952453488672) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023543) (lf 14898937888) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 878304193193394216) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 7674476113383164837896) (lf 1794139) (lf 1794139)) (node (lf 138554573062336) (lf 936845484885409824) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 125906229469349) (lf 1026927930309902400) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 1112503466297262088) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 8191291192222633558024) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3506497) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 116561319755860) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 738667312688955404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 122055186694156) (lf 1843421) (lf 1843421))) (node (node (lf 106507) (lf 3539303) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 774704905868115996) (lf 34637904994319) (lf 34637904994319)) (node (lf 745551) (lf 12617441340) (lf 745551) (lf 745551)) (node (lf 1648386739695894574) (lf 891790796242812942) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 10330428900450345598984) (lf 1026927927625547800) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515699) (lf 1144046257351671838) (lf 1515699) (lf 1515699)) (node (lf 8043744303020015894674) (lf 1112511164757819428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 114362363281476) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459918) (lf 1026927928967725100) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 95507501207548606221221916) (lf 1080987069293789256) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 8191147092427720228900) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 1035953271707844708) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 990890333708189708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 990868890009731084) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 3506547) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622121) (lf 837755300651417628) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832771277) (lf 14764925020) (lf 14832771277) (lf 14832771277)) (node (lf 2056439) (lf 7231970431693979353102) (lf 2056439) (lf 2056439))) (node (node (lf 981871590655615122) (lf 1008913529384468508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 52232641470535) (lf 990899682174271556) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549853) (lf 8117306067439661121562) (lf 16980549853) (lf 16980549853))) (node (node (lf 10625756967207516225560) (lf 1035935128356700206) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 98415821119502) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218653) (lf 891787497707929608) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326235) (lf 7305793455477668479024) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 15772115117) (lf 1080969473886257176) (lf 15772115117) (lf 15772115117)) (node (lf 7896134315035445444742) (lf 882783596854009870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 7305757406889440149516) (lf 15503777959) (lf 15503777959))) (node (node (lf 114361021612172) (lf 3441021) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953460905) (lf 1080987066340999196) (lf 12953460905) (lf 12953460905)) (node (lf 14027448519) (lf 98417296834592) (lf 14027448519) (lf 14027448519)) (node (lf 8389566549) (lf 107762474844186) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230797) (lf 963877533244899358) (lf 121506572230797) (lf 121506572230797)) (node (lf 864792845361676440) (lf 9298113870836938735660) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101255833) (lf 990906275217506384) (lf 15101255833) (lf 15101255833)) (node (lf 17114833089) (lf 8117504225823265783834) (lf 17114833089) (lf 17114833089))) (node (node (lf 55528894308389) (lf 954870335869190202) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 738665113665699848) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938719) (lf 7231970428395444469768) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506473) (lf 8117504248913009967172) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020201997) (lf 6420223628153316507676) (lf 3020201997) (lf 3020201997)) (node (lf 14027399367) (lf 10335182874) (lf 14027399367) (lf 14027399367)) (node (lf 131956832010408) (lf 107761669537806) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 5838725143) (lf 126456924258315) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 7084306415907579953182) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101206733) (lf 846775147242684452) (lf 15101206733) (lf 15101206733)) (node (lf 974935) (lf 108862657576996) (lf 974935) (lf 974935))) (node (node (lf 52228882915351) (lf 963877533915988008) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311931) (lf 1080966177230372916) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869851) (lf 5682236760618164142088) (lf 6241869851) (lf 6241869851)) (node (lf 3252619) (lf 891816085010481184) (lf 3252619) (lf 3252619))) (node (node (lf 6641602578041397330052) (lf 1135014321366990912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260913) (lf 806222408020246540) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 6051171644292049518604) (lf 1843297) (lf 1843297)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1026938375871692886) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 846753699786547212) (lf 680003) (lf 680003)) (node (lf 6913024035) (lf 6936669403027247153164) (lf 6913024035) (lf 6913024035))) (node (node (lf 1206980094170578948) (lf 3260781) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4228243471) (lf 7822203199355556839452) (lf 4228243471) (lf 4228243471)) (node (lf 1695949) (lf 13154312260) (lf 1695949) (lf 1695949)) (node (lf 16174948529) (lf 6493992582353198022670) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 7084360464600666636328) (lf 2023609) (lf 2023609)) (node (lf 12544308438262509879364) (lf 882808893070671932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114816699) (lf 120959567364166) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749213) (lf 131954482970668) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187765) (lf 8412724220483030745172) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294557) (lf 6051225685288554807304) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260687) (lf 8191201135623248773156) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222821) (lf 1144039662764933220) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 9529876494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789605) (lf 7231862344203410636812) (lf 15369789605) (lf 15369789605))) (node (node (lf 11879440525) (lf 3408249) (lf 11879440525) (lf 11879440525)) (node (lf 1369129474381430824) (lf 1080969474154692636) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832738445) (lf 738675004706947098) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 8117450176030667472910) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 107212853674012) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 7822257251347178405932) (lf 4362543145) (lf 4362543145)) (node (lf 14967038163) (lf 999906881429028932) (lf 14967038163) (lf 14967038163)) (node (lf 1139548161054572732) (lf 7674638252865355120666) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10699552943005363372067) (lf 878304193998700596) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905971885) (lf 806222407751811080) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344028) (lf 6493992579054663139336) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3211553) (lf 7674737344151785357360) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124076) (lf 6420178592157042720796) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646665) (lf 891790796242968590) (lf 1646665) (lf 1646665)) (node (lf 15504023721) (lf 8117450174931155845132) (lf 15504023721) (lf 15504023721))) (node (node (lf 5570256915) (lf 3408255) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 103362079457312) (lf 13893165199) (lf 13893165199)) (node (lf 7852433461) (lf 122056126218266) (lf 7852433461) (lf 7852433461))) (node (node (lf 120956816408716) (lf 1035935127282958366) (lf 120956816408716) (lf 120956816408716)) (node (lf 11585104751532957909018) (lf 1026915281094344748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14295834777) (lf 5239505895649074839560) (lf 14295834777) (lf 14295834777)) (node (lf 16980517089) (lf 846766893925957664) (lf 16980517089) (lf 16980517089))) (node (node (lf 88255274414894044227608610) (lf 131954483085370) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 882780298319126536) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 7305793433487435923464) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440943) (lf 8191291226307494019142) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879686285) (lf 8412471988117571960860) (lf 11879686285) (lf 11879686285)) (node (lf 13490512009) (lf 1466400) (lf 13490512009) (lf 13490512009)) (node (lf 8389435437) (lf 122055320911886) (lf 8389435437) (lf 8389435437))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163571364) (lf 7379472335485979164702) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8855446076609906966728) (lf 1112496871106445348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 206716307161204) (lf 103365904662576) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86441664369572614550798350) (lf 131954482937896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570860077) (lf 9298023803242437673012) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107586587) (lf 6936615357632695353352) (lf 6107586587) (lf 6107586587)) (node (lf 3547567) (lf 990899676335603744) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 9396215820) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332555735073) (lf 7305550241306580729868) (lf 53332555735073) (lf 53332555735073)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p39866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23343d8511386a2105a831c67b222521b6831886ca05315b433c90290cdd456e33c86770c46196284bc423097612340219096a2b3108c25a843ca2af18642e05061a0c238bc70f81451cb145563c2878f919a1e3a8a9c61909fd454630784fe9ffb108c024843e91530bac7fe486f90de22a4411514f8e5a1a128a6c2ad0665451e1f2914703310db617583eb06d9452e8a5814d02860544713514ba296054c0a58e18a29738dc0a38f2c930f25ac4c682b7130d43e624b872d21f14526175836ca28f0c7420b514587fe0af28a1c67d0d914506141913f83860982449c8c311251fa640787e8a27b1434364513b8c12170287cd0f90d0922ce45986aa8933133424c5139804a07ea89bc765152944d689686c889331264786489ba1fa2122040c89b119a212203fc081000201fa88bc699096a44d224cc499222e1cb478f51338652105a88bd1170c2a44cc88b5135890613fa899c4b70982421634c9084a2631e4c3e081b8906b230c41a487d918221f2897c1c303f944b6214867b096544a633e9128a2571b2421481c9005d44a633d86c8a24f1a6427f51258c2e1702891c8510f87203c3e1512187fe06d288fc22100f944761a58416a237108c021848b087d446626384d11fbd445e2638f1ca22b164409c51138392098a888c4b921ff011487f510f88521b2224cc49909aa39e2886c2832081442e0e1825aa213070c0fb4809919a2022883c353082d441600e813aa20712c413144998932131c0608f1ca1ef01140e190f6a18f164409e449989323c34708814d1dd1126624c91031cae09c486351039c2209bc24c90c6901722a44054797901e1e5a880c52b0b7943fe14180a88f8322a43e050db84c6436c12f50fd919a21b287dc8931186238287cc89f204a16b287bc28303ed43d605d805f01b543ce0a885aca1e3108c25e80470c8e10fa877c591026d43b601980a0a1d71f9c42750e98dfa1be42fa50e78946127c872c6fd0df217aa871c4a50556071c12e50e1838600ba86fc03300f943761b281388f6b22a43da50db83860a3a86cc1c304c5435e2a285eaa1ab010c04a50d38e661ce436450d180ca11d422c50cf850243360e181faa19742f405050c98e5a09e40a990c78d0a402405150c58d0a430e4508870a183128485fc2ef05da00ba85ed0090d0942ee11281dca1731c9434247e790f21f9a849c03b212542de2ff84f0914321e445045f3897a02a22f7c5f3095217ba85ac4ab096217b2859c04309161102858c2e9069e0c0a3ccc07b0f32232c3c1419b863a0c640cd4845908a1272857c81f109142b601d90ab814213ac854c797101e21423c3c8bb0f0d41ee1a8809491b741ec46d50a78f364296466889aa0b7416c17a50a3828a0d76171835ca1430c7418c8190a13f237446d509d8afa05e4094509ba122028284cc79b103f233440f50978a5610f284ac7af0f19424e04f843321231e5c4078826a11f0cb40c848199032206c46c47ef91861fba401c8dd100542360a48ed6a11705246ce50899dce383c843c1411dad419683282f4916322c417a5085891e13fa841c5450bd9420629286c8a0cf1bc419e906690bb1bc436890010e0241ec42e501384560c5480987ce8feb081c83c477f8efe1fd217ac2e105e9215e46a8856a0ff41cc08a507d85d20edc1a586e5060541ee46e88bc8ef71dec402835aa0f30d1c838c6f120e11f5645787d4a0ef2054460c8c3118141d608b90738efa231a183c2e9060d41c6118870120df1f5445788c4a0db0ba41a58302a0d7050476a5069868e1bc417086d303a6419e38082f320cb1fb445f419787e606420c9c1930652065a831c8cd0f7d418676a81491e21417e3bf8818a0bb18542dd4895915e2252458c7ab02251ea63d481128f031e0445886aa8f571fb43d5505b90261fb646a87ec8fef1e043fb8314a0b320543e9c8c30fa5223e46e888ea0af044c18a90130f5141560a78ecea0a71c4c36450518dd20c12827c46117cd1eb60a481411dd91df63be87aca09b0bac37c871f0d91410e37a861d20850c061748300860b0ba4182504b8e160d6e171835aa0930754115504791ba2172822cd6f1ad611846b650438892194a820c1c304b940fe0e0821a85ff0ba417f4b1f94f22c7c1bd8b20a07b0d0c19e8b1ea0771b8c39f5039862a404c4085037882a103c1995035898213442638ec31d961094819c54508ad40c644e88219176208229ec6f70a793fee0238ffa88b3109422c502f896217aa816c03904d240ae05082bb0f1e23343f1502986aa3ffa3bbc0a10f221ddc4108434a04f1e4c812c8a910dd408e20d8639007a10d2810c8250f9721e43e5501f853602c2803c039200e028280ec72d0d0d028604b80a0a037014c03e40b1813202c280cc53b0d56217c80bc8d5116520a64658828a02b0c543f5901391ba1fda805c02d003e402a808c0590161403e3c6900d91961e623d7c8cb0f5d402e25a843ea013228443c8794a00f07843c887c991761f22802c30d06221012801c5a30dae1cba43fc88110fd4006280853a9fff1bec10783329ffb0fb438f836c9ff712f421f4ff987a6069c2044ff78df23fd610b86589fe70cf41a18b7c9fe3153c07f856c9fdf029c0b14fed85a23fae053828e9fd30cdc17081db07060bca7f3c24b04760cca7f2c33706e2100a37fc6f10dfd) (ReplayFast.packedGroup 6 0x497e3bf82f2a4bb117c43c5039a072100a92dc67d23a149668e6921524af1e8c43952558cfa12ca929c16909aa02cc928c693249f22ac3d0524d82d2424a925c52b08e210f2924c27f0151491e02384bd0a56122421e524589a21a4a921c6390d05490630485baa47f063c87a523d821a02528aec23d22b948ee08d8119066546b62bb922b0bf61ebc8d6523989a21fe291bc42d13dd48d60978262a29b0aac8a65233831a063c19951cd8bf64732918c1650be9152e2a58516a45f07a40174807900e1aaa916c11d06320652915c16d0afa04a2034c6170b75019e03380690665060e0c38182907f15fc2c0852110b620fa914c5010a76148442b885ea447488c04a52258a8a13742c89224a44f2004432853b103615cc2d552258c2217b23dac57702d21ed40945223849a035a910c519116d487e088921d9002219290dc165015d486602080950482035a90bc06f066548562698175015d484e29f8516a423016426781690282483e057900f013d48363268674a32b070c8ca520b809a01ea8fcd1f9013d482612e8261041a0fa415752078cae116a902c2690141480e0e4862aa40347dc80851ff84ca43328fec2a304b947ee2698179016547e68488434a3ef1e6c3c780a0a3eb1bac18051f38dd20c1a8f8c797108947be316843490ef1ff443b51ed8b2a0dac09d51eb843a01f28f4c6550cdd479e01481faa3bb09a411291dd22d147961218678a3c709a411290ed22aa437a8f0c2650141477e2c986c8a3bb455487651db8dd60c0a8ecc78d0149475e3b7876d23ab1c4c3a8489587da1c7c3a847c5912a1f128d5c4d52355474e1a68302a3a3149c29786c8a39f15dc09651cd8ae216aa2a6c54d0215472e3cb809ea3931e3404f51c787d245228e2c45f08b1470e19981058202041401751c1a01a02ba3dac7b50f3e02ba8dfc6e70a6546f6373864aa37710fc21e91b98a4e1b9c31e86c8a36f0a4405851b5891610f28d9c065005d46c62a98456a35f151422a51ad90d616aa8d5c04d203d46a629a8562a34f15c442251a589be01ac8d1c291017546862bb812a8c93190432486c8a33f1934337519d91561a4a8bec7af0aee45f409451858f5e15dc096917d802a1fe28bac64d0e821a3a8b7c80706b54386019809ea13b0a8c1995093809a02ba842c27121d9419e02680b0a06b12ac12e503390321cba800c4df00d602ea7f8c0a1000202c27f2c2490129237614d9010910305e444088d5801a02ba469c29b0d29233e23e8458919b01343c6900d016122ee26e88ba919712ec8cd48c380ca109487048bb8b0a420a45cc03322f922de04b9092916b135481a477780761dda459c6fd1fe122be2619174914b130c8b748898da6419a443c41b2309220e30d90849103026c84e487989ba40ca329c6f50ca510ce20d8432886f106c21b4439883610e2218c41b086110d620d843486bf0b8c1af453b8dee14ea40dc6f720011c0e37887028e031bc438047498de61d22228c41d08a104b604d812c8257026c095444b883a112a227c41d089d04a604d81288167026405942f385c20bca17bc2e105ed02be04c80ae889b1074226480f879e3f9204fc097013d028e04b80a2814b025c05248079036201a3ecc81b0fb11e9e46187a68ef3203c3bc47cd901e1f323dbc80f0f6d1e8e40787a28ffb23343fe4019919a00623e3c8cd0f8d218e440886290b7220442d4839910220e243ac8af111120de457883690d3235445947ff91aa1ffa0dfc8d5037d1dce46a877290cf2354469485391aa221a402c8d51009038646e80e08fb723743ed47b991ba1ee2388c8790e21203643c880c8eeb22ec3ba482d917620b23fcc8cb0ff11dc646587709087232c4524841919621d2388c8cf0e211aae45c86aa907f22dc355483d916a1aaa310c8830c41160e43485828fff219c2c1450b90a6142a24ec84109391ff641f849c8ff7210c24e47f9907a127218ac7ff06291f163fe83148f4f1fec18a47a58ff20c520dfc7c5037d03863d280e08ee71e9c07040198ee600623bcc77900311dd63ba80188ee31dc400c5011899e0264808519b808610fa859c423216540f61a3903c88bb109422e4455884a11523a8c6f90ea1145e2138516887b108c21e40e985de03a2181c2e906053fd637d8ff48cb31bec32c4fe98dba3fa222dc42508b5115e21284568c5710a4315443b884610ea221c423088511062118440887f108c21f454f8dfa153a8c8c42323213fee2118ffaa33314642de42558052095409d519784f641028cac27b03f5464e12181faa323012425d85310c92110a8b0c58922c1438602090e0a20312ec880518f8c4a00ba8c6c4dd2105462e24f84a90b7922ae43c88aaa31318f432186c8a30f108c2958442a30b00ec13b86390eed460e38c8260a2ff01848bf51818c9a19ca8bac09722e945fe0318332a2fb437c03d8345202545ee392856f0b7545e68188682a2ef14648b9517188c200ec8b884eca2eb00cc8ba478b901e1e2a8bad17122dd45ce29a810d0ac945c6424878f013d45be23284eca2db108c25d852b009210f28b5c72d0b5945a602990dea2cf123c2b55017862a1aac80b87f88403091c19941f98402007c0fc516588be15b28b1c6e10e7d060e0c18332a2c3161c3645119899a44628afd0c30d0d4576127833290030c5440d88008f63)) (q (ReplayFast.packedGroup 6 0x13b4a07d2bd00f9503623288a5257a45a2a05c13d0052096aa04c34d05fd501e0a89120a80b0a048205403846e07040fb5027a04e028a92ec5ff029e4b4c457878f1e2a2124a0084f124ba3c6aa00c5f927ff131427753fd808611029fdc72d21794fe610493f78c3a194a9fac17321254fce26384eea7e30d9412f53dd899e4f728b9c7910f0e1e344148053099a01ec8b9844c9ffb12d47fe53ef91c21d229f6c3ff05814fae2bb8145025146d601f84bd23694fa60a885fb0ae245aa9f3c14d01494f960408682a7c700dc2338432a7c300ec21953df891214ac9c8527b8ae2210480685fb242a05d4025927aa7bb20a48068059266602bc29a9342a2a712dc8a953db83860d9413053d980a6113a9ebc7250d014f5613880a0a33304fc8cc53d3896e220a9e8c6b10a654f3e30d856ca39716b48e58872a79b1b0c35893cd096a14ca9e6c6c30d62188c21f8532a79710942388878a12b425404f533fa67e028a9e4c4731ff94f1e19d8112903703dc40d520780de481a90bc06d242d4f1625e843ca5b7055c96d53c3811e0d5408e53c191021e329dfc4d709b2153a9dec18902794eee2c284dd0bd5110e0238442a59f4b3c03d53b99166158a9dbc05308c601ea9dac0510fed4ece266844ca763090c0fc53af84564eb68378700a75744bc14753a98d3a13fa98ac2f70fda4c52280c5010a414c5645f9314a3c31e3c8f053a785960972918c74124614e960a09324a74701ac26f8456a743214c45f539f88e210ea9cec4c709d94e6e25d8442a733133c9995397899213aa9cac17921254e4e13980a4a72312ec21d538f8da21c029c6c4bf02b602a29c5c6490092110a9c4c04d0f0601f29c3c7370edd03f67e5826f1f6d03e607e80f9005d4e16233803700f54e0e1428f0ea70300ec050537f899202c23ccc04d0f3202c29bec73b0b7d22063d7900d09a622029bdc78f109213b2984c645051d045e9848116a6170d2498551f9807647e29bcc103005d4dde0e1804103f94dd63758304a6e74dcc9b18f8d84f209dc7c65373a6c6382a9b8d1610e6e14b42df536f8e6e1b9c2df536d90ce237a82cc3d1056e081c82c536b8a5a45829b4c4c901654d9e26484eca6cb42bc276536384e209ac1378e3ca4df1b4c9375361892a15aa9afc03b213610ca9aec4c309d94d6e02c804d1b9d4d66026807ca6af12c425180a9003e09820a3c14701451dde20d8776a56b0af424c87e725694d56337935384a207b41305351857a4aa4808534fa2fe0252229c54f08a615b29a6c42524e221e403580d0a69714649a35349898e1fe28e0c04d23821e329a3c4f10d06117c3168440a68b09c4342534382ca17b29a0c06b10f14cfe81385aaa67b15c426287fc8fb71f6c3e745c580b2113a2dfc5bf09461712929c29b24a54cee0a0933984e2028a99bc03b25a14cd63cb88aca17b42f4052533380b21132998d0a909dd4cbe019804d20ce02bc86f807b07b603bc159820711714cb623092bea65712942518365027600a4130532980a61132993d0af08654c9601d809ea647006c011858b02ae12cc09d82570151416619f9058a6430d9409d47ab8faa20f208ac2f70f56045298fc6cf0dfd084601790bf04220cca82cc23120b2102238bc0ef034a045a38ac7150e2e12ca98ec0b903314c6e148804b01754c6623084eaa62f108c25d84b2a62b1b4c380531387c24522988c6d70b521cba987c6d706824c361c382f4a6171b440899309a0e61c02983c3d508094c161e98404a60712d48cd5301878242c297fc12f06d94bf61e992fb86861c0497cd07708094bde26484ed258e02c294fc09902f215f494f80aea32701240e1864723254bd601c92f384ee0282978c001013d4bbe2fc84e8a5db4aec45252eb84f6070c258858b0b12410413082a522914ba614480a8a573053c95c92bea5cf0fcc3a852e58e4a16ea971c5bd0b8a15bc39292e18ff22264342528180a615c494052df8faa1fc296ec585256d4b6e2c585bca5b312c42de52d78e0241dc20152d5a5a642a495f52d380664b460a7809ea59f4af427552cd8b1604ea3c1d1c10f054b2e3ba8790a59317fc0b484c9258613aa963c7a310a14b163fc8846a587211c8069092a58305a405752bf8bfe13aa3e6c7cd11454af63c588508ee71dcc3d252bb905a212a95cd0a9013d4ade27085eca56b213c27652b380661a0c958d00901414abe85480a0a55b15dc3fe521da43a14ea955c2bb01664aa680687e0a54f1f9c16052a580460252951c59103314a8644e88a30f0e1f243f481e10582003c0d48078a53f1e8c4225099806e133c2319093213210d294ec13f21fd49f6374927ca53746743fd5299801e01f243bc8770bbd4a5e38c9148a52309ac948529589124a4e3168ffaa5234a349215021a0420782947c78b00f949562c79254a51b22843fd528b90022322944c58f09654a1e01e863908714a1602c84cf015d4a0e2a48456a50315d42b9803708c6113403d80f1086610d4226844f0a3a187480c527f865a066293ec1f3060149ee2ef853508ad49e614d80b2a4ef04dc93ac0a704b949ce255826090df21bc219527180ca109423f8878a03f135480f486f90de4732937c33d0e0149b608d914ca4d7189c22e526982ae162c933c4b30c2e49962e085bd0dc61c54364526380d64986212847d10f1) (q (ReplayFast.packedGroup 6 0x50ec27782910e8239ac2fb90f508a648ec1f294549c33556426384df017a01ac22c86570c9a115c20d955b250e537428c88991142210c42786930d1e0a4487a810727fe13bc2fb85cb0a82114c9a4811b0136060c70c555b898e137c05e806b08b2195c32a864d08ae14d471585fd0a824ffc4278847285a22ac42087410d260a4487a81650bbe15bc2be85711c3639140c18617023615b429686c90cfa0dac3988722aab301ac26f84570a82152405e84590cae010412488c3012a03a408d8183229a43d2aabd0a529b955560ac85beaaa70f9420b5551a002096c099c3eb026606525aacb5b0aa22d52aa7d3e527fd21b60a885fb27d221b4890554d8d26210c3f0554b90862262a81c6932a064ffa39ed36b0b7a1cf48b0536b8b824dac2df5549829a3baa82ac05f008242fa3d6c7ad20aa3b72917c1f5245d479e00e91e6aa8f0ba417681fea3d7012c8f59138a0d7053483555458df61bf4035845caa87053478855419dda054c772553f8aee15c46d6553d807654ee95784ecaa731bec22e55379be24d046f45535829e4732a99c4cd265154c6a7a94aaaa5f1314a96c57d0ff154ae086821d00fd544611f9510aa5316b4a93c5770ae23d62095c57d02da04aaa92c2ef05d604eaa91c46109d95486230935caa3f519ca27551d8c3613faa8dc60f0be1477e37490b08b2b16548ef51c784c2471c12e53ff8bfa4ffa857c433215e13c2a8cc8492801545e998809eaa2b008401681f6aa27138405d551185f207e2a87c4a7005d54363748300aa1714942e15509829e32caa83c6fd020e0ccaa82c6fb0ce1540e4218846aa0300ec23094f526b953fe21a90af25dd53f6854943aa04300f481053fb84f24fea08ac33b02294a7e269929ea37712248dd47b5828a1ed28c2c09b230945f604d917c9fe313247f85323897e4c8a996c4c326594bf636692fca35b05148d650c9812e432245ac4cd116942ee01a90baa667133c99954958daa5252a7dc6cf0e014f9e01993e6828f09e40a34f8d84e23e3298ec3ef26391536036854c81c30b9c0704621884218820dfc2e5037d142e20f850a91130b844445487867a521aa01c041280553e61ea94808b8b133c2e2547787b251da9edc28127b5464e13d9192a42716349095179a2f210d2a2fc4bf28bd4f1602393c4888712f422152038cf6480a9bac34f26e94c063729300a9ef13b4a7ad0af086953ce24a8678a9e30faca77c0fb033153b639285c2a9d70f8c15743978ae2177a136c26d072d21e62128878a9070b9c17191cea5970b9c172803b25964c929f0c041290546669f09199264953a620d88b6a9cf010c9fe855301295396264841b01320b9c172804d08ce00dc276877910a117ce02385f2a9c711d48cd5303890e4c0aa70c049249542ee17282e121750e5e17182e1029a0ffc1cb538580a64e12a6fc4c308ca4f62a6ec26b248549062c29240a9b7162c0ac85c2a9b309f41b082a504b5535e26c9152a9ab48ec04a54d384e25346a1d90a928d1533e26b8456a99b00b412e54cb89ba12caa64c46120454bbe26292eea9571314a5554c7809a4852a62c5710b59530e3c088d10e5d443e213910ea983122487854bfa7ca2292a5ec035044a503aa5dc4831ff552e603c800f03c152de3168682a35f13742a291af22ea17baa5ac06b2795496e21184b3225a496aa59c4850c8e3ff2a58c41d0ae2132c3fc54af808611d421e524b8976492a961c4c925864afaa56c4bf25b540868108434a95717f427554a98d3a454a999c4632665529e023852b2789505e0ba84d30bf615c4a0b54a58d3a0342a51c4c9257d528626980aea51f4a3c41352398ae248e2a4fc5470bd9452e385872ea0c3452c830549d8ba2206aa4dc6eb216152663679497868e1c02a4ac39103b60bcaa49c349271d51ce1ec9472a923200c82552d78da64b5aa47c6cd0e015236103822aa9171b6417a5489a0be1012a43c6d305e552163728300a90709040fd54818e0e1d22a3fc4c923834704870547d90fe1812a3dc7010e5e507e43388bea5e71354a0f51fba58e47ea848c03b25e6424494352fb8d9a4beaa3cc73b0b8151de3878748a8eb0d3437481ef060951ce38785d30e9151c602a80570f4d51be84f87ce893b208424e5417a82e177a43dc7a310f551b605992a9057951ae0ad85c0a8d3053c051546780820be412281f6a8cb17dc2f8546385760cfc15e5461850a4e32133c2672289517e0ad9438a8bb055c054520580724812a2dc23928b3195c81f54578b164c82a2ac76b0e6e50d2a29c73d0d9151162c284d9288943762c5815921b95146a23944f866645341b0825aa89b089413482c0a76b013c9da544b809e01e2a24c06b005d511e17c824703ed511630585f0a887099c9f65441a3560a6ca1f539589a64e52a1fd2a9057550e60229438a87b0a14054543b8bfe13baa1cc28d015150de1aa8250a86b1cc4364540f80a61194a075433865a0942a07d40f114950c61a782fea85f0994820542d909e22ac347542b89ba46baa0fd41f016150a62a293baa84f0da412d5425894a098244dc89b0b59508e257802ea58b4b142745341884a4d02a10c05502de02ba3c1c78300f544e600d9138a83f1e844558694a83b01048ca541b89ae11eca0cc06508b1505e43d87a3015d505612d9413805204eaa08c4c9009a) (ReplayFast.packedGroup 6 0x306c26195231092207c8118d451c11469615582ad247935167038d450492010402f8495012a046c08c8bfd2299351660d84c32a4621443e18849214a43f4124804100be004c24a8095021a046c08c8d4521ea127c25484e10386513c7068e1704de0ffc2fe93e90d0a06e470a8725027e44926a2c2490082017c24a80950232046c261952302ca070ca278e0d04de35148d285fd1c0a062470b544f8986548c42388291092207c5fe828103f6513c316903f086a1934000844ea9ab03ec199514584de451291ec49529a9306e60d8e10826704040994d4782da351a8d2c8510f86213c3f383ff27da050c10e923d0361351642887c3109e1f9c1ff93ed036e087491e4c1b817a35140098c1b1c76408c93895569c3300f431c826b22f1306e938848118363514aab8e18a2bf17a43b54f2b82ca46926a3c14322413516212905508fe55625f7cbed20020f941f9876a97db0fc41f1876a8027004c5f68d1d17d72fac5f784631a8d2fae233846117d5347626f954497db004c65886fd0df6117c02f845b17b311846544013802620944508bd92aca457c7958d1d17da118c6a2842500d642fca6e80451a0d3caeab28bd91e5655da7e3c26f229d3cfe21685ae9e57457cab28bd90026207441288a12ae2137c22f806b08b2195422b8425083655447b78f930c7249842a08fc709a248b47958f3eaaa3137c22f806b08b2195422b8425083649842a094dd1b8e3d947d884d1245a3cd488292692aa23c3aab8c4df08be01ac22c865508ae49842a485411bb9559605e915f9c262f668af8bd92ac937562bb957097b3457c5ec84670026208442588251142117c03584df08ae116406d865500d655e46d8926127fe3752abcc06b24c215242a08ddd29ba372c9ff8daea2bf02f48af956f88c238428afc05f017a004c8af92612aaf208442595571c5a4ffc72955579042212c41288a12aae4ffca6e8e2aaaaf5374723515f88be2f64aac4013802632b45ecc46708c2457c5ec8bcf17762f9c212806b24c242fc5fa804527fe2f54aab8848a2bf306c05e8c2e9837017c2129055217e00fc60d8c0d182a49c431c826b2a9e30ea009c01322be55bcabb45f58bea155c2f843638b2205541469115026e0d8c071820123cd52e63e58787297155de78e84631b2d55d625f957382ae43faab8c1450b555156a2a86170e621cdc84094aca8bb12fca2e556f817a55ba948c41b252155be8af8e12a6fb056430b937c9b3b070c6ce515f8026119c230915f1b294b762c284bf0c12138402281c30506517c87f956d25ba17c4a4f853f115203a48a084af04b602dc017556d8506070c05c910d04b619f497f556b813615dca1d9569a692211a11cc609097e16140ad85bc840308e41005567a87645f4423556588c2119c6ca5563909e50eaa32c849114e4fcca328694aabf038c09e555d817a3842a32c74128c9556e04d952eaa6f055c2c585c2a2bf02f48af5267a45a211a8afc461002638426cec3650502096a009c06b1b3a499c06d926100263c12795d1051e1e09d49348fc527d21cb48af401380263c9243bc16d0afa177a009c4df08be01ac22c865508ae14d4212841b0a9215046ee84d12ab6557c01b8f2b2a6e21dc112863904d6537444c889d245a1f247ab81e1002648e243bcfaf1e6a026c0b688769e57134420d8f2b2aba3d92a9bd5372ac309ac77c5537897e3be4112928729ba146445187e905820ffca9b8f0eaabf134420d8dc71b525576a6e922d1131556e20d92691b2e00dc8828f0f04de55447b28f89044a18e4a6e8899113a48e4aaac7c900260782aa8c26f07fe43147d7822529ba4d5ea9682c0a18b4fa439690c4a20b0a141b2815526564d5c88280a8aa6f056c30b873caa5b42943f15269897e49a2a81c1570b1604e243bc5710bf621daa2ac4bf02ae4b6e30b936aa4cf3674933523f8666453491f5267817a384a916c09b2a59367626f845f00d6116432a864d08ae14d4233945501b636746d884c724c215242a08dd51bba36fc94385192a0617f4263900102ca4ffc42388410bbe15f42b88da11ba6185ca564ddd80d61094141804503865544017914d048e07ec32286c901d219f4aaa4d9d88ce117c035926100d6137c22b84590caa131c3268535088a15242a08d9d1b7a37746e5928729ba146444c88a11086213c349943b09de0a44a9b85f72002114ca56922c9bbb0a0c02281c32aa20a448a68693048e229c0fd81f7214a18b417c868304de37726cec4c70836499caad8daf250e537428c88991142210c427868f09de50042fb85cb1b764d2425f809b25b63672aadc283008a070caa88291229a1a4c12388a703f607dc852862d05f21a0c1378db2a4cf131c26f84250bfa4ffc424884f108e4294455884129ba1a4c148900102ca177c2b7857d0ae255446cf92671b9155460358425050601140e19551005d5556141804503864504123836b03f619143645267897e055c933545589be117c03584590c9a115c29a80bd1c3238b426392712ab2394c71d92870c725154a81c2912a05515628c8e2d0bfa131c26f90f502ca4ffc4248847214a210434186810bbe09d4392859d0afa39247288e1d0c2e555270cc06b24c2137c05e806b08b2195c32a864d08ae131caac8e191c8e38e494394dd0a92150428c88991142210c42786930d1e)))) (q (q (ReplayFast.packedGroup 6 0x134491648198a6a05941cb48098b4610ca3dec6fd0df217ba3d9c26f20391e2639285190b7d1dee40c840487af137c46743638796094c1e442f7a9360c0c37285be84431cec3b74115847a1254a83856a8027004c60d81152b0a3c141108eea848b19b486642219b2e0d8c79b82211df23c3c1228f2505ee1e1487e93e91e450bde79283ff04de3cdc01b8cab195e3c8c2fd93e902a21cb4438887310de20343e1851d073a0e64a0381b907ae05c408882f70fd64ed488f87f6848b3c9425f88091e1e09bc0b6828321fe55b457f8b030cda199c86642219e6e3be411091051db50886a2f8f2506de00dc08f816d04421e143c490fd0f62207c3e08f2327d610cc21a85fb028a54a46558caf01be1474317812b036a1c9c35583f922dd0886a2f8f2502da047c1b780371e4617ec0a28cab195e21bc28e851b048a0444087822100fa003402887b327d5088601b8f25028a21bc28d851d195e32ac2fd816d023e087411087b30256564421a88230f8240940da952907f21c9c3bd87a48f671ecc3d788210f7a21ac21a81b52a5218bc1fc8727202d09160a2807b0366003412287be86c70d8c7754809aae63b6a1b1cd971e6e3be46cb8ddd24c60d8c76d8591103a20a478e9105093218447cf43638452498c01b84350c5a0d8c78783ff04de0114791872d02a23b6c0c4859119661e14404839d07320bc41ac9115027a029cac34363808a0a34aa38cb11db606241b14f9f89c2014c22685351db606242f64ddd9b2e3cdc77c8d971bba106c7918f9f103a498c2bb809b1e3a408626687f89f3f15dc04d841b24c63c747cf8785203313343fe4f9fa4c632ce78e8053006e32ca6eecf371bba3be279bc037204618e41358225104e40843c592989bbb047c96e4cf98a3a146c80c4229aaea4b7208acc1b002656142638115045213b4424881f20463bc2114c1151dc60454114841b09da21244238ddd21fa33e47838f0927d2441477f4ddd822a363c11480450836212442390a5103e4f8c28c8cf9097e055c2c580a924d2170a67ccf09245a3b4a114cd8f09da00dc424881f086a18b493180372b323c0a08ac2291c3204547704cc38a6a04346614115822a08a467c806b008a109485f8d1d09be498423e845708b215242a086551bb933e69ce8ee9006e212440f84350c5a5662661c6170acd32fe196811c996710d403e87478c5a562a114c115083608a437e8d1d1c3232cc68288a50986212442590a5103e1e1c9f193850a3204342b386171a223f1c67c91052ad6330a114c115196632fcaab939d1c32106c424884f108e42944558841045217fc7e384c72ad6137c035926108fa115c22c85350c9a1a4c148900102ca0e5c3a1cf39220a3e7a114c0371092207c21a862f27c61b6c70c841b098e342c68788510f86211c420884f11561f9c26f806b24c211f47d9845708b217f491685350c9a3cdca168693220a1d1c3a18291052a3e7480093ed2b360594114810f0bbe200428186aaaaaf04546598cbf1c32555c45290b71f55555e6598cbf109242942638e1908363bec7e38ef3220a555a65fccbf2739566e1ff91451e5606da934c265217132fe65988471092207c42788ab2b36045401b84350c5e4f8c36d88411c32498c26f806b084a165c23e845708b214d42a0864d0caa131c34786930de60a4480081651dfa17f443b87430bbe140c29088550f020b7c9348cbeab37045470c8cb31dee00dc424881f086a18b49f186db10961e1c42388291c32165c20d84c326524f649c2864d021e48a49168c871da2480ca2a558da5320772659c1152b364e7401b841b1092213c423884b103e1f9c3c384350c5a56340358cb3219a087403e93ed00165672acfc4a5221956760358f11267a49847894cb3898e00dc40f84350c5e18b49f186db08364334882821d00fa002c9a48cb32ad64cf49308ede996732dc659883f1db9563601b84350c5a106cace958ca7db09bc9f6559d898e4334882821d281e3c7cab58ed8ab374e7408a80371092207c21a862d108e106cacd806b09be131cace847d0506433422c866316995676a2f84bf008a099413780a924c23c4c0ab922d1da9566e01b8849103e10d4316884f0fce517c01b958dab1a3c34accd58b281d565e3268458ab2b1cdc2dd4115822a362aabec09b2af9563e2fc8dbca277161489d4115822a38646c64115a73a131cac78849022a000caca90a51b223f1c6cc55959092563c20d87fd1b3215dc8828d88822b072c424884f2b1e21443e187e7103e202421984350db618b4aca95970bfe364413783ff0229565eac68ddaab2b106c6cc91052ad63622ac7c84f0fce2124852958f04de4fb4ac9c21d0d06564631690ccab1f517c6c8558d84de4fb4ac5c21d219b011414190cc822b1cb4a03815103720e740778114ab1318b42185587805207faac2cc1b01b50be612382f9288e07e401891ee983702f46008c1aab0714649be4c1b817a306aac0cfaf218a3ec260dcc1b1c2555fe1de81fc9fcb010424a8fe4983702f460d557d8aee4d22abdc8252af32284344557787ca0ee420b5571870e2222ab2c0e3005d555e77d956b1da1554601e863922f1499e7cb8f2f24ce52aaaa2c5ff1f91513e0f5834d077a0bfa875d0eb057541be8378702848b1ec49f54237848a08dc1994d45892a19d260dce0b0026) (q (ReplayFast.packedGroup 6 0x1f7626388910fba4fdc91f868f07ba0a828f7c81f23dd576e2648849108e212c3c7900d0f0e4384849819d2415576604e80d2abaf03ec08e55d585d60bb413153af868e4ebaae9c84f273957461938658a5634ac434455cf89a61fe2ae6c28705b955e6abc8794ab97192c33a55c980ca116aae3c63f2b8557161d58260ab871954901541d84825072ae0c8b9013d1e0e0268782ab7f025cab4d569273956f63c2879b265d56ee0e1904104b612941d585c2ab730ba417583c4ab6f13249b392c7016556d613d8260ab6716149ee55b19cfe56be9308e78ab5b00ec86555ab886a56a63169194ab4f43b48aa920aab4b1be43b655a3899254ea45cc4d5009a1e343c8900d0f0e02bc05888b900f54ac601d92b0ab43485c43c559d9b8a11e46e3559bab161dba2cac59502795666392876ea64f4c9c27653fb82a64feaac5d56d0dc219e2ac3c2771ce1561602692f2aadb19e433b86230c9522e607783db053a22e2aacc27b05b9555e31c8686aa8f191431f86c8a10314b4840552980d6115aa87c6f30dea1a3aa62c58b02b21702a1ac6990cf106e639285a30ede0fd40dc537d881a4d963a7876ca3c31a6430d91e0a24f12dc30c9126a28734746a7506384c6418c8a151698492433a856c4c726c94256263953a81bf037ca61483f8bf653122c0c577107d004e2c080131e09216642c81110faa08aa0e2cf2510463b6a009c1c5215a004a79bc46322d133d64438ef8838b1604009803b27aa1e5445081c528692c460c19000838b3cdc0e2457f8282425467a41c5838a160477541c5802609c42c0803b27aa1e544509529002600ec2c0827127aa1e542bf937d2a8e046424a88a100be106c0208249296e4f543ca88ab0f1a027404b8675038a3c7481094b11e4619d432685c72232555c073854f0d1e17542e585d90c2e2c420e2c1c50cb23fd40e0950e838b10a40e2802eaaaf025c78e8edb0afa4082aa3c01300be16047f2827100764f54a95c795114254a6a068682aa03153c2b4537d802600ec9ea8795114209c4341857f0b024df431c8ef90026160405c9501029a05047878d9d1db5540605c801300764f543c987c102ca043408c85c70b0206cc0d885f70bf60fd41ff8f0f1b3a065479183f30e761daa9bec57f002600ec9ea878d0f2a2284138805f0b02025c7f286830b8e18e47d494b126f950b60a08edaa6fb12549be8faea81b18e477c457f802600ec9ea8795114201cc2c0809d0afe5404a1684e121ea0a44a6e940caa03004c2c0857f2a0200ec9ea8795114254a4792550faa1e43d2a94c271013a138487a94b70492046408d84950cea1bec7fa86c52299540624a803b27aa1e4441087951142017c039809d1fca50b427090f50522503494385190c2215b2a06d40d1f511796308854726c115fe009803b27aa1e4c3e0858102ca1794086946f03620ffc792858102ca004c01d93d50f2a22843c68271012e106c0c48f1d195632bc76d84cd0d0640849a2917d0c6a18bc2bf546f82823c940c48edaa86b537477c542da9ba3ec22f2c01300764f542c08f2500be3f9424a879110423be494385190bc94df630b937ca81b00ec9ea879511561f9c4508271099a537434a934528c60af434982bb29f21944a37822ea4d30f9c20b52678af61fe26eec58b027933d60a0922a8b03004c2c090ac99b3025c05087950f1a1e3c455934910921a3c2e584ee95ff22ac91f458180262bfc22f8581281a106ca168cd90f1e21243ca88ab0f1a131426f805f08b2193404b926899b3347401d80a104ee33d466c95591eb933d601d80a104ee027c26f805f08b2195c68e93370282377467a8f8d1f2a499c797542da4e23c22a06caff08c2160478154078dc2192a9bed3610ada4dde08392af8a1a153a2c0c013013a160406d52998c9a0a4491fc4c70d251606009803b27aa1e3c4248795115622843c68aff08be025c20d805f247e137c93884590c9a160494c92af098a49a693484eea55f53747b4529980764f543c7884927fe49c43ca88a129ba3bf2934d3490b961a3a2c0d23f084a415457f845f1a3a55622bfc5810afe530a91fc01300764f543ca88a115fe118494c923f29ba3d8a91fd23f002600ec9ea878f109249a457f5299a47e004c01d93d50f1e21243ca88ab11421e341388aff08c2117c04b841b04924a647c384c509de4d2434185cb0c5a4834347529980764f543c7884924d311849ff8f20a47f004c01d93d50f2a2284a6e8aff08c23bdc263805f1fca046408d82490082004c57f845f00764f543ca88a109c21e3c42488ab04e2027427785f703864d1434187250c5a19d49bb81fb0c9a1bec17482810d1e48fc3a08327082e1daa933c58b00be05641b290dd0276060c0c3801d049e48f28f0c56d2a5619e28b7c4c72a79447e957935c95ff004c57f90ad813a036a3ebd40d29be4e141a282090456148442d87d6a02f19f412e4f9f86960cca659c62d0cf12bfe0098cb315fe00ec9388887012e106c7cf8f971eba131c2fe94ab24ce42b485788491f1a146499e937d1f293e7e6598f3788fe377668e842520aa5562659c01315fe3c0c4438ef12a0218b424a8041049219d443881c1038a196260dc2490cf12bfe009803b27aa233e3c78849273921c601d950126ba18b442491e103f517962b685e50ad121bea1a85329047) (ReplayFast.packedGroup 6 0x38434e803b074a02943c88821187e10d21d2c3bb05f222dc5e983a5029a215245bcc931b150e9609f83bb04f6038417c8bd3029a05046c882cb074913ce27988b704ca038434e83bb04860b7413c82f9013a070c12d8c8523f218b433f81f9073e41f40b18aea990b324c6d98dbb1b3a422a45bc0e105f20eec13282791b1612dc34e824305ba106c8cb84b110aa47e445b862d0a3207e483e905c89e72f4c14882f909e6324c1dd824301c2099417c803b013e47e43ca878d0c5a22ac80691391aea321480884d71b29324e0a78d9897af4f6c6c444f38776090c070869d05220be401d82cb17ae027c8fc8795115618b464584c109e646043494c8b891e454a642cd75202213546ca869308f2565a5ebc27904ca04fc0a08d91074b56e45e383a51b112f4e17c8d8a874b0e949ed858b06ca191431f867d0276039c36443bb81c2031c1dd4b4b867208c2284c50929850eee5e983bb05f200ec5eb80a50f2220848118d7b05f200ec05287911042408c21a862d08661e3407084e5012e106c26a87f90ade3214ace8b4b05a250d2642d00d00b248546e584d90c264f725a5c4e51b8a567426b91271b92166430d8b4a97af0be4070814d110e370413e8c8497a70be48b743bb85f2038401d826504ee09e46d78bd717a637046bd869d190a027c8fc87950f1a19fc455900d1916123c26a942115862e6c5b583c107760a7414f8b81171a3fa419b90149917139414884d50d264044058864d1b8a567402584d708b132166458dae988b0d949f8825b0962504a621cfe70cf130fe247862d23c922e60a78efa8f330ba47cf42f981c20be401d80a10f221e1c9af85190eee18b424791e085f3038417c8c84874b12dc2c5824303f2479c09d83ab22ad0be6063824304f20994158803b08360be404f91f9116e18b431a862f22721e6428c878d0076025c20d83a51cfa48e473f848f0c1e45ccad843a59cea1a742cb83a5188a056473643a5896e310c61f88232a1639fc73c84d925950be61d2827904ca221c158803b027e05040a78c4505f2325c649906b1e22135486f42f98386536413283a50486053c09f888709aa22e43d69509196a32dc65c8d9d27b60d94ade82a3096204ec40f80e305f20cca45cc4d504ca0e940a0813f110e0ac401d91ef18f631dc45c8cdea3df00ec6ce83650b160a4409d906723ce47bc3cd4cdf896e13544438097083631ec63b8cde988b070c73a8c451cda39f462094d9272d321607080c719094b2e3058c8988f213fa642c3a504f2099444382b1007639c47798c8519125704645cc8b190e04fc0a0814f1da23bec1b2932b21ba162c09d802901c6039ca6c8261033219ec3059264a1bf162c25b88b928591e6602688870f31337eade881f0ffa15bc9654891891e50d21d2c0c7110e09e444882b1007639bc86f83a519ba337caa084d5117212dc975942dab7a207c965c6152331437e026888705621e6601d809708364b2c3cc809e8f5711e48a947998f2a22ac45c84d52a1d0e9644882430d3a04fc44881c304ca1e641488d9d05ba465c12d87ad094a12c41d291568f3313540268887056200ec04b841b2b0a419c3cc86f30f361e843ce881f0ffa22ac3c384350866140c38690df0c6a18bc3498345041231f43d5822aa72f36741b2858b054604ec00e80e3288e0cca910c2a71b3933d6050878f10921e3480684c92b4e424c0d2939681c333d40708d96a343090caf14cf580765764adf942d0eee18b405087910f0e33d407091a1054e465c255827b054e47ac05d51a1a342090c01d80a10f2a20349af85190eee18b413d82a7232e070c12d81f9094a12c433e835905e2488478792ff029a0e6c392872d0b863c8a910c27b048648828d0c243007602843c687af26be14643bb862d0312171c0b2827b054e465c0e1825b03f212c433e835906da51bc1d48edb2b7646847914cf581c233d2a85c0972bc150b644380e1285a090c77c542dabb20384af25221a32e070c6ce84a5096219ec33e94d904b606540998331020e48840fc862d285a47e2910c2eb08360bf41d483ab0d92542c28b87ad2441579613c8f0f04ca578e15395deabc3160481055df8d360812aeec69b0ce156fe0708eeaaa230a9c800516f910e36ba3eed09f0e91038607095d90fba00ec84a8887007609e46c682a7119e027c42ac1411b2236746c447dd81c2362a3ebc61723ad0386070916e8b3f1a6c33c40e1abb22154070859f01560ac43ee459f848609e413282a7056200ec20d95bf273a15bc424878f103e438421a8433027e18b428c859f03f21f5c7bb95bb1f091f5e9ce88490f1e438420d95bf0076207c219859f0a0610d431a884b0f0e211c41488870fad0386aec9511056202ac22280e0aa2357640358d1d10aa090c13c8265054e516480082430076106cadf939d0ade21243c7881f21c210d4219813f0c5a14642cf81f92a223de48cb84a50b8641f434d82dcaa2307e4174813f2a22060cadd87ac90ab576405582b111221f76443803b0836131cadf939d25aa2124423884b103e20a43c38435086618d428187d701c1081620982dc81c300ec04b841b098e56fc9ce92d51092213c423884b0f1e207c455878721c210d421981410c6a140c07080510fba215c29040e180fa01ec087852110aa215c07087dd040a1dc2448c8871dc1))) (q (ReplayFast.packedGroup 6 0x3849cd8461014a072c15880372bee14742cb939d281e2124423884b103e20a43c393e3086a537ca9993850db6194442c85008a3b00dc23081cb099a0ac45fd8bff1c2a4e742ff940f1092213c423884b215e207c41487870a36147421a928129be4e1431786510222043c11582a7038609ec12d87cf06b21e043fb87270e8a1c42affc519198557de0708e06a56f16440c492b681c303849cd55e181ce484a9cdd5e1014a464c70752e589764644024939b0c5a1904340916125c957d63c088850c75578605295f52bc2030c8c98d92abc3119401995f72bd64254457826504f2050478595e11dad57de23284cd25aa464c78c55f5814a464c77355eb8c8e4f7a052c0a52bd63be40708e08abd7029421595eb2be20292af9c69b044157c623090ac8e73014c2308849108e212c40f88290f0e10d4a6f807d0c5a193410e867081c3118406180e0814b57dc0528ef901861ce46c653d78c5a4f5a39cce0908ca13340198ee125aa57c477d84bb0a56122421e801f04f222bc77981412b7e3b42052d5f7014a1ce401a95f304ee099401a8275281e0874af18e0cabe711949ce94bf281e211c316821d1052537c32684890d3619caaf8c46521291ce677587391c2556fe153827d06ca096aa0ac2c701754f9e25d852b27be10f4321863d003a32ce8b086170d3616ec2b685630e6203fc364811d24260c641a991d68e73029401a95f7099a107404b93e7196232b479192d309121e543c687910f2622844148787204a32cc81092390ade15dc7928edb08261a6c30884e103121db43b7937d2be2527c3a587390a4e3f9c364863d0cf132ce2448f23195a32c404b841d1e1e058ca0a902127d232cc2b785771e4a3b6c30884e103124454a4f85f107da3f9a659cf230e5a1a6c6598686a7cf00d420e84bb0a564f9c7878cb1195a12249ef863d087a18b400e82772bfe02843ca878d11420714343872529b54f9e2958035099a09cc9f3878d0f2220a43c384890c2e57c2052d5f7014a57ca274c01d24250296266841d018656fc0528bbd1aca2eec6b8960709d20994153956b1ac6558e1b293f104b6129433e801f237513a62ff84cd2ac613a442784892be9558e266845f2ac657d645088ab0d0a1a0c392862d08261a6cafa8768ac0f35c46b284cd1ad2580613a872d0d0a2284ab140a5818658040525605a1a61dbab00c03904ee58046c556038c221dbab00cc93014642f43c791ef8e4a21249f985f708261a6c3b740a5899a030c0b187ab007209dc052879511421a0c316953b08be1a6c8f78a94ab7f030cadf8d60abff49049099452ab7f14ac01c80970976133420e82772bfa04fc97185f72b7d57f601c8277014a57ee3ca88a10d0657e631693deabef3bd40618d932b7a57dc78b8e0f04ee447aafbc4651e2d57d68ba866eabe7030c6cb4621837a1882af8c0530d36158c2b68535021a114403c864d043a19daaf5d5eb018e02fc0618e131b2e57be23180e0abdb09f49f855eb818e3c5aaf4c69b1965579e1a3822aabcb1cb42d855e1854e4d9e2c5815926cd576644c8682ab971f3434154c38846010c85f457f8282025c2bf809f002a54bc3c6539380724e4a5acc6370c62530a59cc98903ae265a58dcb391636075c5ac55c183ae2222adfc0a1215342a49f955bd9c1e56ee01c8ef4ab731d042f550ada15a408aadbc04119bd56ce2ff85f91c71550e0a79542ab6303ec0ca412b8f6204aaad3c73b2989514e39a9452ab471bec35686b92b95567677481411db1565e0a78f22ab0f09f412e5585870e2a62a85d331014154263ca88a10d051eae3d58d8aa99f4a8c09d5199896e4b2c305878d103a4662a37c5250a2d08fe8ef81f6846b08fc11a8332a84f0a94a1348d582d223549f5545780ca11eca67542d9fea19daa0acf0f04e63be298cc4c32631504e0a78f10a72f14fc85a536786ca50529afc4ab27e14cae34e83baa627460c8e34c8989ae3222975cff50ce14b2e26c860b2b65415e1a2804d20ce02bc1039056a3df0b4433c4e8b82da3a2a632cc6118ca1b228f3c4b10b85479601d95a2a107183c26b9082a0af03bc1ed9056a3c3071c131518184b619f498951738c5a22428b7c16927d5455e24084568f0706840d58782987f403461f508b8bee13aa7cfc17525092f4e07080cf01c23e7c020824d17a600ec8ab90151e1e09e484551579f3e0384a0e862d007642b421a50df90964e72845c0a50f222084ad5506b829a39d26e2c62d1b894056aa48f0e9f3f40543bb862d1f3d417662790111a053e7e7cf80e0a02b2f4c13b82791de52f4e0708bd30eee18b47cfc24d1b8b1a6ca794cdf85d20bb40fb4bd381c2030c5e94c978df619da5e9c0e1019e2f4c66f8c971b8908862098220996f146428b4c9781c200eca0e862d086a47e440e8141029e403465b84d51db6325c7914cb7807632da6e2c0e10076507431684351042212c9ce8e7a99bf2f4c7378cdf1dd5325e6ce8c9721b9337e01d80e1283a18b465bc4351042212c9b34c9782ca30fe14880b297a709dc6429587187e22e45e98ef8987f09dc77c827704ca2f4c09f81411da2162c86e836502ca04ec0148c3f04b5321613b8ee0987f0a44adb4bd38076027c42ac78f10924d9a1d2c2912bbd038607080c707491eae0a68d9089e70564a2b43bb89ae1eaa1d2c4f30776) (q (ReplayFast.packedGroup 6 0x43845e14ca5a5ea3304adb828704ca33140a680a298f331e46528b072c22585ca0a8cc708562f4c881845f049a167ab0bc2eb05de3772b08c321064a49c40cc4c79994a2c1c04e832105da0c9417582ef18f24a8c0b19271033204f4258827d04c1440e36286b505de230c3254b0797fa0324b0b84c9160e440c0268bc2a207403417682eb05de02bc05881650522440c09e4b07960e2ff4b08961b2c2e403426482ed05d62f2402680b105220584145825aac374a8c63c5617ac22211cb0b5619ac2a3342b0bccb52c2b17fc9f9561197fa2c1c9728c78960f13245839611186e5826b0485ff2c1d46ce01f91b2ac230324b085613899202649565611996a2f0cb06c4c902d2424c3cd804d013215dc3da80150ff92c1e1908325023e0644b0681692c220bb417582e904fe096c16582cd192a2c0c5868383160d584617682eb05d2056c14583c50596096ab06c321064a047c0c8960d1842050c0b4811f09921b1435a82ef2c22493494280af177630bc02588c329863054325815d184e18e45355611a01a114cb07c84727e5114e80688470f3642942fb85fd187616148c68c2f273a118422f8453184d58361908325023e06440b484c905da0bac13e825b04c20a4425584b101661e8480688ab108e1a5427793ff0e8217dc2f88c3aac17118484b8c58ac1340343d788d4980b059417582ef17ee30140ba813d0b2230ea951c321064a0bac177813525465492863c2eb05de05940b48175198e431c69f5607a42a02bca6dd4db17e9357617582ef19a2431c6ae55e584f656de12095b6aacf559c63f504fa09e2f842328d2aa09f119c82755e389ca0292ac1d087209e2f4a093c1270ff9559e64780bf2a55552624493c4aa5713940e251b385da0bbc21291b2a5cb055c972552980be530aa6dc165218d51660ac92e4a82b0194a6153e78db2452a9ebc11f02bd4b962c59524a4bb020c0174f5382823d4a910c2772343542497a50298e9e40a22bfc1410afd42f60a295668017002c0089348a10f119c5e94ca9913221ac34185ab0c5a1464220457f8f5e208c00a922a85f30544af242a99fce562a0e2c0a501860be46ca82f9014a07141548e11098e32cc2bf8ca91e3d32cea7e92d2995332a4652803309761614295860924824404392813f217a438413b87951dee22849724453897614ac22992408aff00cc79093ff0afe212476c878f21c24bd40a68ef724423c3217cc1c500d64f2c17c82a9038a347406184711786366c2fe93ff210e15c46598d98a10f01ac26f84590c9a54a429a84c7109e211c4558841247e3cac2ef42f980d607149e582f88bbb0b3480042f98552071403584df1a3a131c06184712a52116429a864d05f22ff470b85fd27fe213c42388ab108248fc148900102ca0e5c6598e1485f301ac26f847108b254a468e80c300660be42ee93f310921e3c96980a104ee464c77d45dd8bfe17f479342f98066152423884bb22da4f7c29582f90c5a17dc9f988490f1e429487080a10d0205340a082770e4a3bcca6d8ed088a74f5c9c842f98caa150417c435785221a52154c0c31b2e07140528f1d1c2601ac9e580a51e3a01ac26f84732a5214d40198cad19623c9426884532b2e3c8c04f85fb0ae21e343c98841204a0e5c2ee93e902ca1d047879001282a104c154835688a7030c0528f1d00d6137c23984590caa32b465884528faf1ba436443578d3601ac26f847308b2195432b95290a9215041ab85570fad32ce24493e685f3108c25d93df0a56190c17c4357866619e43b483570c8e190c86983068faf347481b91d70eda0aa41f9900088a711cc92584bb27be14ac00e864319650be6229811d062e458436487150b7507160e280a501860be46c984c70186106c6ca8d61178e2f0c26f806b00762f4c22f952908b215242a2864d0cae366c2bf8cd91b12099413c96071b22092caf142f9838a02943eb8f150186119c17c8e108faf131c8d08e0f00661f5c84a953b09da3bd413c88491e161e3c1538d9d210e43823ebc06b084a497478c8033193a137c68e845f2a5211642a4865724c63c6c2bf8ed72c0e0c6420a869b0fad468626380c308ce00dc17c90ad09da212440f84350c5a38248c0c24308fa167a0e2c0a51e3a030c6cb81c51c252fee15387db84fa4d9a0e2c7db038a3c5c0199597013e1e3404b841b17f507168c08f170066106c77c827701421e343c881c51042560c94351819e2e3c3c13c8033202a54ac04f47db8fb60a1c8d04bfb9e4648e49318f24838b498c0e247db814a1f6c78e4a7588be57a23edc7db04861a6c15381c3232e09ec8c082dc8fb73c3c3ed82791c251f6e7878a7504860ac415381c304f62fec3ed825a85f7150442c41f985f619140fc47db85d6072c0558d1d00d64004a2c92ff0312060c44a83350fb529d6aa48e128fb729d45438a9b040e0f7415087db0455581e0c18333055202eaafbc72d2bdf1a14450884f11495776abe88468b0720042c1553388c22f4a84ac277212951be43a863aa73718b43269385843a57723e6c7cd03c54a0645f86fe97ff1224070c5192789029605f80e1014a384a5fdc2a703860dac12d485981ce51ba3a2c7250ecd0bde1a782f68e23062405d451d88be45b2052c0e10186365c05280c32bdd1406244859e814b029407091931e2d038607080c31ac2) (ReplayFast.packedGroup 6 0x114c13880a3267604fca928cc6816b02d40948b0785622bee27280da95eb04a405a82b109ca036c22981290562139409380132a52338c902878f10924ffc69f8af500be1b1435a81cb0c9600e4191909508be57542579263217e1964045867495eb04a422992050f2a22ac01c81cb024e1b1435a8291205a087457a95290c96425491f845f24192bd60948453052240b411292050f2a09c43f382bd0f1e212415884e5024e004c5e78be1098e4fcca1d81ad2bfa2fc2229c0b517f9049e05a812908a6049c14d8bf6824f04a457d8271188e025c229829105de575426384a50962049c3ca878f114221243418685287613b4277872518da17dc2e085bb027e14ac62c917108ce18e46308bbf1186313a093c1290562049c57d8271188e48140518af5189d2bee229829b02512bd60a6828119291ce642488470f1e40347f8445398fe04a4158812704ca114c62084c90e723fc405987950f1e1f9c42482bd157b069c27747398f361e84806878f0fce211c05182bd035a13ba229c1290562049c13280b506420c946068bf7099229e4a3680b307fe40346108847287613bc61b873908a529e65fb816918091ce6a2c8190811b1d443b34087811a021c01742119fee19da05bc0370e7102d610891b3016a04a415880b719c634ac26180bd18b2049c8638059050a02bc68f86bb8f421f9c1bdc29b228902de10891b302520ac427286c50d821ad4363801306f6319405b84611c32313a1bdc6c50d6a02d4094821123661aec53c81cb0c960ac4272801306420c5c0938285082e0dec556c4611c310dee17582e91a4618e41ff8b7d06f62e1253cc2b109ca004c53080b71a052986230885580b2099a35dc129056213940098211236633ac09384610506386466b426785364bda12dc4671c31084609482b109ca036409482b1016a13940098c9c816f0a0c09340b589ca04a415880b504220a1405b805f024f0c8c19082ed05d60abc12d40b5825231fc1588321062e105c108804b097a0c8c17682eb157a29e405a91b300be0abc12d82650506049c35d829b189d049e24c86c50d821ad4363826705362bd463286831142213c42a40b5825212c415884e5016e0a0c09482b109ca03641ff8265062e0c8c158825115f608440358b07083a131c17582ef016a029c09e8b1f17aa3304452809b02862124556812714c12c7e1128bc2960f2f9c1128d0294f304a463f82110562139458380b704ca0a0c53c40b784220bb4175825b016e036253ccbdb025233dc53c8225006a0a6ca078c5500d6348a583c21100960ac4191832105da0bac8d9805f1a46315415788dd0536096c3cd92f704ca429422f92930d052af60948c7f05620c8418b84170422012c17682eb22820984131826505222af453c91b300be126462a80b1201a211ca1d90971a4d29e667b812900960ac42728323062e2f6c1288225006a29e415d940f0fca348c3c3806b00f231540d184c925552af617682eb04c60a4413082652282084402582b106460c5c1ff8abd04a22bec5838bd5228a1f843f3900d109e2294681806b26fe313a583c2ed05d6098c148804b044a45143f0900d160e4dfc5df4b0785d60bb405b8262957b084415883230642017c15746bba0ba4aa48a2426787fe1b1436086b50d8e099c95a84990fc21f9c806884f016250ec35d8c6494f30c8418b841705d60bbc58c8b21014e036405a8a79026a2bdc0908cc486f70dec0538abc95f70bac1748b19014e2c7a57ac62d223504a66479567025231fa42ad35d28761aeeb058c6c8423108c02390be825331042648b07042205a40a0947f02521aec5e1826505da0bacadb885500ca2bd412d94c3052233f4059900f26492bd613282ed05d600e404f878d187e096a42ac2771a051aee2648b07042204a4132809d09ca01649089533000a00e43da80d32b6e33f484b8d0c82530c841928211023e0644583814102d21324051878d0f1e40343d78881109202bc94288d5001a04a42b786bb10aa13ac5e985f715ea34ac8c68d3e95eb505484b8d4a90ab2c1c108814101461aec26481690f1a4034057804b250a1e3c424888106420c9408f819110aa010c42a808b0d8a1ad442a80410c96117c1748bf516022bec57a81d718f12fd642a808905aa0b4c52a8bf527e531e668188791a292fd60d78b0c90ab0bb4177885505aa258c0174855928e42fa35dc21102d22c1c0a0878d09924034057804b250a2204a3f8be724c22fd2108cb0718f2107402c821110aa1aec019846519e91aee35d8bc890ab084463c8059160e1324643878d201a21540574c87994a028c09f92a290ab2c1c63c95330422016420e90c70d7632943c790971092586235dc4c901320bac17792a3027e028c3c6900d015e0594b08421198f21114583878304ca09dc10895b7190d08461918321062e0bb435d832505d60bbc038958317aa2f8412d8049084608423c1c4c900661194aed885509d61e0c8704c79960e132463c8d5d179233248438cc708e2440c13b8cc122da32cc6685103809a1324876878d0f1e4034424921519a64f2c00d924b287633426aecc79160e132404c8321064a4a8c09f91030f1a1e3c80688491aba2f9cb03804b0022585c9308198ac2f0bac1779611827a15bc3fc560785d60bbcb034d5d809a51fc90a81652c2e58546ae5103827e))))) (q (q (q (ReplayFast.packedGroup 6 0x12945d580a90036007cb304f2995a2598c12f8baba8620d3c93e80910eca07ac2b08678959704fc8308acb21b52e7e5cf85a50b4e2e8a5cfcb9f0b522eaa17bc08f0ce9079e17b81e71efe050c7a642f79f9a3d140a28f7483cf05440a58f288123479c3cc83e52cc65934568834f060650c408e80410dd21acca4d809101064f0c2b181e71166400417b889101ad0bde1a783030dd24334a1841e7827e0bdca1891152cca533c83080a903ce00bc25384ad0be12cae59585a9165d599624f84a30be11e661a78798acc70d3c1f187998f321ab41815661869e00bca1880410239597e314847d0cb159761f28194a99f0d3ca67565b86fe2a42b2cc2a3038e508c13151e7a3ce59561a79654aa1b442ca8641c1838207eab2bc4a1095a16f2b2ac49502394ebe10393aea75b081caf383470da24eb2b28c0a51b6d479e34d9650959712948f34aaf951e2abc1bf8acaaca7176c40d5651a1621ba435682e90cf2103c7f3564f84f6442a42ec0f70bb62172b26c6f907ce1e6210bc3e30df6085c3cc564b949248bab24c135032142ce859811c9bbb058c6ee815ca99f0c0c35980e8826b533c09a53e195ca2acc1bf8a9295a350c41a783e1082e070c13d93e0959f1a6c3b34a6784f21cb462a45d194ce174456785db15b917462e985d115a1299e5348a670b9e29cab23c26f04e23952b22ca911532168c54756438ab211642a753e1869e0c0c08e86e927c14a4e10680b9252550ce1aa93c3011e50ca070c45f01c15766abe95d8ac8300e48654d3f9a7e21cab1fc4c9109250ea88bc613222d58f6352835aa7cb4f949ce5187808e12fc8c3563b89b6220ab1cc04d282d58de25c8882a687026480687f9015e15bc9a156358f46531a8fbc03b23ee48529e9c4d927a546662c29198ac53162cb145131a5a6053c8985613899205a43da80af002a584c3cd563382ea49e2b18c45f273958be264881d10424034414884b250a4e642e884eaa3ab07ac8ea562d841a0aba9ddc64927161b2437581fe8ef30b941738778832f18242c2854510f246349dd806d032d5636a8480a2a5b31d3c1f785f083cb129496c41df806a1f8c3f287c70f0e5632003c1e5000e077a390c721238d58ae35786bd0c95179e07d85e7032958a621284d70965589e193831904a1589626488d5294549ee269814f24f54e960a093a4ac1f4d24b0753a591021e349d2562390061c3ab10c591231952169f293f2a59f014c96753c189b213fa944c67b28a52dfe31c9220968f0e1c96b4b3d84c600a409e4b3788464a248dd4395884206f43b8438f980a05249e0438987122cdc1ca838f16fd2cde1c48b4707262cda1c4c389071a0e1459e5049840e0acc824520d8d7a1afc2a7832d0cb147561a6948488170834906440787e24752184c40b0612101ab0fc33720b64c1ab0ec36b20c54d8e25484ab0e4541963698f8da0ca49ba724d3631f1a3922a55d215201a211c22f94aaac3752ac9639214ac33485496393fea03700d4112901aa997010c23a806501294f9e1be93e6988f0d0462353cf891e4f3a991c0272645234e26a88d290b30304a65470f87b21c3a2c9c58710b107e612381f885f7164c17d55bb807656eaadac1c32b690f5e03583d6a91f0d1ca47531d81f64c72932c4b124c9585e241916cac231364b05c60f2751581e2c8925aa5e31364441527ba4f6505c3c692f0abfb14646ae4cd78986335c46e55db8c8e42caadbd00f25a5560e2698099201a1fe40089214a0431074810557f88ee4d02abcc14909aa05a48be878d25a2000400287b4a68f4cfc3ca878f0a3222844249346847f070c11f51e588c24792ab3c47500ca092432390d52363538c9fe849f2361544e24690f091ab212446a8846aa0f125433b417d8f7605f2a65c0bf0025530e27692bd241552862448676a8ff21242cd93f2a8f3421c00952cf89861194967528da51a1a0aa2cc683214e2372a1ac62d2869512626b8882a87f149c21e531383864c4a93cc4d524f1505624194a6a727136c9e952ed89ae4ba623c9126a5bf153c2b5513f850244fa95ac15327254aae79d8fbd02f23ab2954d57f03f54a8e19c8c3ea5270fbc157520d87de541a881c839118d431e72d80591bf9417613b82711f1d415e725826b1c7d4156a1f80b08c4f10940ab858b0c2a0bec259932324ca189c22c4ff180fa415c9054d5daa6a053c92c8873000234fe3cb92d09a570a142f94d278bf215c42d59025109a5002691c62d0885347e14d82bc9a07004c06a4cf782c6445267ac591084a532a66bd00d108e50ea46ac7b1201a2352668c03b0836025c2bb87f90f1a3012664c7e10579331e22f94a6998b4f2c00d924a998306242f84cb3a876329642490a51f8d32568049468990f05248704c7982aa50e2636c05f2a2531960b4928498ab55e40514c4783464c1261fc2f325be08ba610d00d236d1c3e387835a980b052404f41038a2a040c0744bf5808a4ba25f8c61728f12f8602694a097b702d46984bd5a5da537a5c2c06b09be11625bec4c920cd2c86233939d258e46aa58fc03717852bd617682ef084a5122229c0c3002504a69da8810824f122421f40b588a604a415884e5024e004c17682e904e22bd405a952919fa010458f879511420924a5b81fc963f049c05a8af502520ac427280132a5233f482a84ad19c6) (q (ReplayFast.packedGroup 6 0x2ad634c8aa495670a6c26a90549563455479b4aaf88ce5042555d4dd1553131c44c88432a1e228c3f4900d0536234c80f80b3057a518c1ea800b0bb251c438693ee954f131ca87900d0536234c80f80b3057a518c38383d500161764a3893ee954b02d46564aa3a0421e32550c405153f205454ec8c10e052a6e02c84cf0536415254cc5a70e5d2a5e19e906483bf0e4c0ef4a8b88a654a46984a8388ce00dc02684c909da4bdc5399411108e081c1a2900d209202bc3e78a6f87b603bc3fb421788ce29ca041c08315010246252867d2375020e1a7809114de020c541841307660e7c10b4a879ee659847b8421783de191c24a910b05d2085c33b869901ae2a4c650914c9507020c1a7905101220ecc1da803f015212941cf913e94d300ec84d843883eb109c21184a10b8214ca0f4c1f503d21ba4174922f284629a453ec723221d29be1a79051010529ae211864a94bf507c2e845bf8da21bfa2d2cf851ea6398a1ecc0d914ee03420b3ca991c1d02263d681671c29020e041937501220d3c9e1811d0112433a1dbcee7028a3b5a0e0c0c508a505c672f86391c89059e70381451c09020e1a7811d0106022403990b3278659542df809107660ed41cf83b706de19d433c821705b61d6c3b281c102e2059c5cf8a6f0cfe07541ec86cf2cd629f21eccbb10b4a2e920b3ca5f14d60f645d08b8b176a1b5c0b343d98d9a0f6459186ff14ff507c8a543d98d9a0d1c38088bf10ce0f642e88b6894d72e8c5d98b3116e61b441ec4a5f8cfe297c5ce8b3316ea2e94159842d1f75297e3678a5f164a2cd437f96231179297e36781d5068e59ac3808b6f16da10b4354417194be05c433f8a8303aa2a1a52fca7f15c62b9455286cd07b3081c15990788383158c33c875b0cea1bec1d983b5073e0edc1b782e914d6103491e81c10cae0c1435986cb1166171c1ec8a9715163ca454d43d9953a2a7c5a18b6516ce1c2c2e883d914bd2a7e36786ff117e219c3678a9f16ae174459f4a9f8d9e2a7c5a7842d1e312a7e45f88670ba24c443838b44953b2d845a98b4116be2c7436b85a90e160d1ca3d4a999e32053c7734a9381b6114c06b4a91829e09c47714a8f88c62f4a354c8c5117e21d442b863b0d52147a542c6310f012a061a7811c94fb2dc42d28b6e94f701cc08e4a77897202a2539c4c9298529aeb228a7314d62d72539c5a90b4e2d42537ca7314de169c2d18a7a94e72cb459785a5150529c6138826b1c8929be5958a7c94d716945ab4a69895a00ba531ca630cf1299601f938c8b7f185c2df4a639ffe19ba2dfc091076a0edc2df9375076a0edc1cf8a630b82129489f4a63896244fa52fd36d0e91297606b80830175296e08180e90a22158a470d5971dd521f6233953c81230d3c8f380910f330c9c20b417f8b8e05fa36dc5d307be52022e8c3812295156637f887d0c0507c6498802e812341f40484177acca4f020b3d62311a2452a048d49b15a259343cc83e501222b2cb34815d069e297493e8a7702ce2acc5358ae7158e2b8c56985d32ce63ca20b3d49b01222b2cb34815d02ce05c636786db1591059ea4d8ad123ce59343cc83cd07ca0244565966902ba297453b9663069e49f452f8a69299e059c0f5828e82cf526c0b8816703e205dc53741f1a93605dc49f8ab715de51cc47084e5051e070c0f8925d01b505de37f8f29117a2ae484f948082cf2bc45668abb15e629cc54286f10dfe0d1c2d182e30e16081c45e88c710061fdc43f860302ce0d7a0b8d49b0b7e29c42e8855914b6081c53185d315e22b3455d86f10dfe0d1c2d182e3117a1fdc0b881771e59298ea4d8a6514de298c2d186ff085a231445f887510ae147c3549431039618ea52dca850ba6296a534cac515622b6c56e86db15ae1a2c56a866314d22b6453e8a8f15b9297e54f8a5f153a2aac5528aa30db6174c7948aa694ef0d3c52e927d159659a40ae80910f320f941e696632c9a479c568949b0eca2bac5408a9f14be2aac5538aa50db62a4453b9497117a427ca4085db0aae2a82540c34f24fa2b841e68aeb0daa2ba455a8a6d15da2a3c5408a9183d6023cb134a8f8e160b8cb2d4a5d959659a40ae80910f320f94b31964d23ce2b445498a8f14ba1d94575867f15292976a4d8aaf0db62aa4548867f14ba2a6c54585d31e522a5a548cab915e629c47948aee951f526c56f8a99151e2a6c545870b2c4623448018a9095bf442c7244a93959659a40ae80912cc659348f38ad1226e3bfc1a7950d154a2b9c54982b315c229fc345866315bd44de565966902ba0244b318ad1069e54349f04a91a26e2a42b39c6d10dae2bbab38c8db0dfd59a685886e92cd250c2b37c347040e08bab36c347209159ae15993aeacb7081c3798347292e22f4401909f0fee0d7c0bb948091c73c3c6eb84651f95238647088e3118221fc37f86010b462b22538cadb14e2174c5794aa99562596c56d4a87950e2b8c577867f152d2a1e37f8347118a1f541178207154a2aa433f8a8695971e641f28ad129362b2c25284b102724c0485886e9286201a40b19669a7864332b33c02904c559862fd85f91edd440e881846aa1b73dfc2fe8fd69e531bfc5d5c8db28ed2b2eb318ad121b250c2048c79907ca598c568813f012204e4a1884b121b1024604891e70ec604fcb318ad12936533c5658f29095e) (ReplayFast.packedGroup 6 0x497297cd2f913160e444f152f986f20df44d14d4b8bfe352a95fc4a1004250f2537ca6f0f9e08aa94bc4cf012e45c28abc9f7139e0dc44f14381925e274c1c089f6951b01948ab4a89951256145465273897614ac9cf45298b0a108c29885291c9149760168260a4a300ac09b83ad027946be18d8303280542368468f189e5346bc794814d02a2385228bc01b003a150428b84a908ad47ee1988198a31f10a48c746a18d421d228f3d667027540ae1388ab3053600048154a998d9a1c1c54c51dd86320c6c05c82aea3b741dc83e51d587c60b2c8835065869241925bcc38d070a2de28e9caa90d09470e0e1828128cd46beaa08e06a0eb1c6439f4b7786ea0e145bb43118d9a4bec380831120e93ca68d794131e5239628d7d5411c5d01860309564998316442708cc0a2db03bc1e987f691630cec36c839311612d3e1da906c858b0b145a75155a92222f28a8c0b901ad14862d48520a26f0d0c3815135898e4b1236bc12f07d61b5a86bc3bf23a942ce1a49074a13707aca0442cf86a20b3c20b507d87a2100a839c34b0766105a82ac20904614126159948ca07f16142e05033a6f6028a06ac28501a9403e90b845c95e31bdc18a88630a7905ee3858af081eb457424a934e80cf019c05d40ad815a03d40bd4121824206847674f53924a24ac0eb8938876f022442c83b71e3130fe36e81d7187d2bc62d38af09e6f4284aa94f2d971a2e6c1bb8b869e5305447064e49a4aa44d243dc099267a58fa2f0c87b0bc1354e1998235207e084c0fb4d4b899223542774d2381f65972683d1ab053613549284ceb83da4102669c04322b132b637e856a98ff47eca004197a682065a634c03b27a93186264950a986b127c2548bf0985f4cc49024c15a6624f525fbd00d0ff2004480f473da6d61cf4292945297cf18ac5e7c6fd0ac52f2637e86fb08a92efe9ea900f203d18ae8c493de8b0f12ec2c38589231210ec29884a90962458432a862b004a11625dcc31d063206625dac5a327cd2ece07d83f31ffd2cc614181c3166243325d8c34b06a207f25d2c3e107c6098a5d1c3a904c12e8625084a711052e7e8c186c8973b589c8894b1986020d341a58b189717130c23292be96eb055414585f296e711cc2949390958f03fcb21451f90ae219c563851e96e30f940cc4b6f840e0adc1154b6d87a24bea5b4c4b508752d9e26480af258e528a5b2c19724c213749914b6184e21a0c44c88a3201a1e5c80f800127a92d7e032848101292d761358efe96af09ac112944096a717dca424b5188ca47725a7c351041a09422c7c58f0e964d8c2f84b4583fe091c8ed4b438956220a5a0c36b22812cfe230881d10424f7442585f72631072612e825f03920d9c8e84b358cfa0d9c89f4b338dca0c0a598d1d303fd2cbe2cd9344965b198c8664b2b891a45b2592c24321992c8e13b90ec963b0264ae74113822641cc9374af38b4e14861c9852095e30d24577c6cd28f5067e0cf930495d706a497d4ae983524bec188930a94bb297406d4ae7835a169c819930695cb0d0c0d692f9271d2b8e1f791c295c30fbca6a42f38db20e1c1794adf835e101256dd43303962222569c12f0172064a084c10926f1216e07c80828fe703bc0d293c68daf0ec494b45218dae0bd43f9877f10b623642908ac78d4a1cba53cc5191a4511ee26b847b09fd1b1e2428135193911e623193d885df11dc22c4135954a323c0668aa505be323c563813517a62eec606803705de11e43638435103a403453c8adb274529e65fb8a79009a135405746c785d218b431c93b118290bbe647813517a6303416f8bbb158e0ba461782ef17ee29e456990990c5a4ec2177caa5018e323a09acac7154a0b7c64786c715be2b845f380c7179e00ec190832505d60bbc5df921100b22f2409a813f264a1e34806921529b64a12570c45f08c633ac0638ab505da0bac5708d4b24e6322a570cc61156a0bb417592d30f1a4034a638d53284a2b5256fcbbb08c630ba56dcab5077630dc29a8545187658e40638bf68d8f2a9455a83bb05be121435a83170d8e0c9408e8533279d2b1e64784850d8a1ad4563827b0c952b1e64782d1158d2b4e5dd8c15181a30bc5fb863914f24262563c89115492aee26a88448c43013494f450388ce42b216fcc8f0192121436286b5191e57943258ac715a6106c0618073156a0c8c16f8adb012e2f4c22f80b5177231a46838abb25ea135431c824d14d21e543c687970ce622843fc864d0cb21a1c2818621088a1b5c3848869106611b256dcad3016a30d2569cad32bca323a569c4850d6a323c55a8493049a55b2563cc9d090b323c24280cf154912165e18ac7090a31fa563c317064a0472242cc8f158e2a94063832506422b4c0cc8adb064a323c55280c706422b1c5698199090a12d455a82eb05de17dc27f84c1095204f456f92d30bf61e346388cd3201a493256fcadf15492b6e56d8adf996a121455a86c7064a1854645852b277e159256dd2d30f26409456d8add8a324f3a56dc14f05d60bbca9a85ab0ade15dc09e8cd295a7121425a8ad295ab13648a84ad389b22ad48a84ad185d60bbc2c893bc959b05948d74acb8c22435a564c55b0edd2b1e05a8bfd019a32b2562c69900252aee683827718692ae655c8684919b23348764ab99142574a55bc59b20412ac60198ab10141))) (q (ReplayFast.packedGroup 6 0x12b421384a7084a51dca6a89fb271e22f482395712602270c1b889d50dae17c44a988b32ca627f2ab8c36f095a12840168021004e00ac0f885bd070a0dd44e189d50dca41d2a6ac36f005a0084013802b2d42526c0f88385138551de214802d0042109c013802b0ada1b8c65686c90e3227541ba969f03e10f661ec8761140d47760548a9297db0b2cac24a038596565a3eec20d0ced102e33b8429084a0c6c32c43d987b21d6c50343d9941628044ff84ad0042009c2538a0d081625cc5f685eb13fa173c3ee8a0314121d9c36682db0dfe22f484f868b2ae25204a3b89ad12a60f344ea931d23ba2b4c05c8417012a0e841ec47dd97da28344ff89fd0b9e282c3838a09068e08cc38189ad117a0f743ee4bed9416283438389ff17da280c504834704661c0c4d688bd07ba427c3a486db0b8e5a144a94bed941628344ff802d0042009c0158a090ece1b3416d86ff117a22fc84f88670d161b6c4d6895317da5a148ee84170b8e0dbca3b8a9913aa0e8c0f8440b9416283450089ff043a0d445038ab529aa282436696c12d8622f484f868b0db626b42058952ad8749bcb4189c3121e03fc04156c194121b344fe96710d1655c44d68cd312a55afe4ab866e94032804503557187be176ca40530f88460a0cab64a01a61e25cc50483470eca1d7c3ac89e7141628341ea86cd0e02231446487d520be5b0450095712d7d5b064b9862d0cea08cc4d6863916dd59b650489731402263cb3689ad046619d2987ca0921370874a6a87650ebe1d644f38a0b141a0d0c3668701117a22fc464909f0fda417ca7c868b135a334c4a985db13fa155c2a8890f13f6311c987836f0716270c84d898eaae31d7c505876513ce0ae44c7969913863864ab856bf88060e2c1c3898f2d32270ab5ed6b9142d5aee49f8385139936e66db84611b715ae6504842d14755ade487842d122d4b5e1a1837125ad5ad617486e50d911c3e1b8870ead671b94a04876cad6341d413056af84a6277ab56c9cd07062682b55d6a124de1c0436889c493cb0f541e789e4932726844d28991128e264cb54c34310b95a9e2148a6aa62b094c4d941db93de270498a81cb03b60a3c4c656a58852109c86986c9095a00ac38c873102764182b51c6e328115a86371969f8846109c2dc8532ad3b29343458a40ac930f9407d9648a0e30d1c1049070ad37166c3fe4dd188c63742b4cc1f328e55a5e10495e69ba311846e856958da64c52b49ca4b13960e1c4f95643ac86260a8abd23722ad5a4651e89c9070e27bab47c9cb11122922b46c99f0722272ab45c98911122682a39c429084651ca3ebc429084e0ba43eb5689931a0e1c4c45237acaa48daa77c6f90ed1255e2148425041d244e4ab94ef12255a1e257802d28254c5619e9314ad0b109c21281070a9d554e256802b2aa604f2b41c3490e015a061a4834113e959fe36c86cd139959f610694eaacf727d4b3b89e0acf3108c2128eb708c23ae2b3bc70b079e0ddc1ad54fb949e53ec51e56758c723ee2b39c3430812205446087010d9a1b3c51e566b9d5a1184758515f884e1094083854f0c22457ab34c423084a3e4c7c884611f1d599e51e89ef147655c44e45665a8ce267a5a3c3d106862d1a83cc07320f1598e21484230d961b54366864b1475598608e816101f6557ab2fc0fb16e1597636694970e0e0f7c2ed87dd1179596e0e5864aacab0e1c1bb89beac9b2a5c4e55645879e0ddc201564392da0e1c4b85171812e45c253ec3e714f94ede01b93b697670d545d940ad87b602b2a3cc6df05e92dbe19f8b6e86770cec17a4ae9871a2ba2a2dc4e528f1445e26c9116a793191c9e442ef89ae0bba949c2132cbd22ee30488ba99a70b1c949448780de516a1f8c48719a50b2616483f08c4f11dc313487188c221c208ac24f022949962529264abcb325c8ad5171898645c284ac0392129499e2689266a8ab4b94a2a5019883a4062ae9c4fb01b5573e00980d8ab2f12bc016958585a60972ab2cb3912f625b40ed896aa987530c5075541840e08244db417982f23b3a2d2c4a1084610947e785a5287258aaa48c423084e16d4a48553d88ce37a2a94c5970a650e7e1cf81e894fb12bc256832b07c229f2a86ca19085a28f250dca0d147e10b450d550b936a10b44d754db92ba10b44aa54d59406198c4b954cf85aa029c52e45e787e6179aa66d4a30aa227342ae8a21123a06a407888b0a98710b451254a38846109ca48c6eb0a6552362119088a64312b40159320a87b108c09f84a1004250f4846547b856e4eba1f8c3f12c5951ce374864aa6f300b401086e126f151c62478ad4a0bb12bca665057a0ba415aa33ca390cfe292a846d08d1c1d514e1cf8260a84b1b8c2994233885210947fa422d84660c2c1164b399672074c0ea89c89f6b3ed46eb82251f31508e8268260a83f25fc1a889f2a8270f8413154098df21c4c88742f3866e0bcaa01c9a1149e0e2c4fa53ef92fe075c4e553e182ca483a9ecc4231bc64f1e21184251fae11947e953bd82ea483a9cfc18924a1488e01080272445494625692508beb12b425385f4a6174c2c4ad81af12a1083e1078658a6f31b940fe536d892a036a9b5c2b9140e4d8e335897ea6631914887523793820df44e9437fa46e27a21b9c37f06e60ddc4d1437f931a0dfc4fb530b834a068c4f6525d895e) (q (ReplayFast.packedGroup 6 0x56c448f438186861d4c1588fe913460e04a4381d71306180420283d1079e26f412989e28c0306bc56d891e8703009c253836f07fe0e141b8894113c61c7c12992ff137a02ec14d8e6e83b72ad40f881db13ee5a8c4ea837e83b727b40f889f505921c94366860513de10b498f89e9117e1fb443381db13a6253433f8a0f070226320edc9ef085a27a42148427209a1bac4e0833d292a18044e086cd06de0e4c4c6892f014e0ac40ed460593da1b3439282b10df210a421386ff117e1fb44338a010e3e41343eb86e7138227a419e8af3125e18141b78391176a2632302c2b1290e072c135898d075a3faa164cab503e212b42508429084e109416489ed13ea181432d89f113aa27dc36686ff117e1fb44338a01209a1b9c4f485bb0b4619a434d89711f82118c8384bb5814e4c22500c9f70d9a274c5008a0f2d320dca507c70b2006452c4f48597294528064e089d30852108c91b8bb5290e27a40e591bc8c0b0b240f889f513de10b44f4931f117e219c50789ed156a10b44f496a3263e231c43f88bf0fda27dc4e0894d14020cf4a4a8895131a0b543024a0f956a5a8c4fb89f50d9e27b421484270dd641344e9867f131a0b541c0914b1dfe169c1de892e870300ac1b783812936029c6ee915f0ad5280655a96a313ee27b425684a71382253438f83ed112a18041b78393229224bc09789510bda06942a9890c929b270491b86018c72521a164c1f10852109c3a982c9146228cc1a186cd0c022894380842d117e232450787ed20be59144ec904d0dd6271c1c3949520fa4c544ca460194621d4c51986cd06861be438088bf11921fb482f964513b21c7c3eb89c7070e522a164c1f10ea60b2437c8429084a069c0d7860112ca24741f9915f01f628844a6865b1486112434d869900262a4c7df819128aa17fc7e0494d8c020b240d38965035e247407d81ad127e4f0c2578429005a109434d86990cea2a4c7fb92748c030b240d781a7035a07c455a87530df210a421383430e06231446487d520be18044d4894d07e628043a586c90dd61b9c34d869900262a4c06c8073005a00842b5923b011e080c0fe82312cd2249405395648437086c91d4a9f8042009c34d86990cd2004c06c819901f60252500c3f30d361a640098199135b03ec2b5494d86861d4c25684a712ce17b4b228895129926a68af8553120118060f883430e06232482f88c710fe22fc43388bd111e0b240d38753084e10944d4865b135a1ba42b1915f1166259c4aa895f1296171c2d183870c02100c8018461061e1a8c32949ad956a1be42148427084a1b243a593b8935307c43a982c9034e256e97e94da85932ad40f882c914620d0c4ad89a9141e1b4438088c920be26b24eac6e1281126b618484090ea60f441e78a33136627641c58253132926a651883430852109cb5186e71466413436689d90e0241dcb22495b94620d0c55a8a25085a1b3c50796a32ce61c0418783d307a222f44ad89b3111e457c1198a1d2086289a164c75305920cfc1a19681066e2604527891d139a224c4f0870b06ee0c2440988672006285c9ba81eb03de268433f8a3a91271be421484270e3e41343eb86eb2d790b263a982c906123fe4204836f07a20f3c44989bd129226a41c6871f25fe24a2449c1f10ea60b24184840907a20f3c4498703118e21fc7fc82cd0c0a22544a6915f263a15aa302c4250b8e18142308f6c9127500c1ecc9bb04a62782164c1f1102a224c46087d30e060f640f88a3b0852108c21282c91486198c7fb89810d361a644dd8b6f20b2119cb3a42c9935a118c9fc82c8935b4154164c98105b2108c34c8013059226ec10593f708c23744b3a82492cd10f6640a88c10e061f4c212865b14860f6482a866913010f6623384630d323e0a0f8ca0113fe0f644f38a07135a28241a186a115ca1d4c505938f153e00b40108027005659141848ff913aa0dbc1c689530e3e4bfc0f8538f9416279c5048343095e00b40108027005606b40d381f112a60fcc07d87031192417cb2289d50e3e33ce09792ff03220eb44e1c0b904b91a864f389ff14120d0c0168021004e00ac3b586a1035a069c0d781f112a6243c98086d713865aac4ea9077101d1a8650683d513fe28241a18ab50852109c204881511824e3c4fd8cf30d421bf4869869b1dfd1a86408909f102a230450489fd0b9e1a843804cf3a9aa51da4d6ca0107b2281c55089e713fe28241a1875314162b946798703117a2324401905f2ae226b44a9930506de0e1ca4d89c2935b28041ec89e7140e2a84504875314162b941a18703117a200c4d65571834e254c4d6c0fb278625cc15c82b7131e26b4129967713a933ce5048a0b13ce0d0c4ff89fb0b464e3c463887f19e6069c4a992fda2be158a679c9ff084e109430185c727712b962b689e70ea6282c214842715ca0e1c1bb89c313aa1bac8264ae593fe28244f3875314161b3448796831192417c46287d5035e0d0c214842725fa2db42028953135a0f3c4ea8cd3209a094c373966c95432ad44f389ff141a0f54504876b068655c4572890f035e2a82572c9ff141a12b4214802d0042109c01384a700562b944fd96a10aa607c42f589fd035a173c7898cf321a52b961a183d5005a0084013802b271e2b9445e88c903e2417c98381a712a61b5cb1189d4aae328345048343156a) (ReplayFast.packedGroup 6 0x1be401087d70e9605fc1a586e9084a0c040f781db2bca483419680830ad50b2616480ad0df20d8c1c089c10fae1c7c4e9844703b60dcc1ae4447884a139a1c0c2c906c60e040568425088e139e1fb927c888f1be43eb871f015a076c1ae838b06ee262a1fbc31b069a57921b1c2c906c60e0605689ca86c70dbc05681db06bb10a42128ff712ae27cc52489b912fe0adc179c6cd0686476c38042c9815a292a0edc6e9085229ac0f7867682ff104c1d983b523b902b63ad875903b60e04179838706ee02b44e6889313c102b60f8838103b60bcc1c38377071a0d741c582c907fe0fdc1fd836f06c659544c48a010e3e0fb445492ff04a622f408f894b134e1ee415b80ad156605fc3a843638d9a2ad437c8429084e10942238701117a411c1b186eb29361b24181874b0c09111e37c84230fae1c7cb1581f313150d8e36681f1084e1094a61891f0e3e4bfca6d8363085a168c2ac949d0b8e22cc50f43639322094c4d782b7289e25d21aec6f90852109c495892d0e3e41343eb86eb0c010bce1c081f103b60b242d2835d06c60bcc4ec43d98dce07d2179c1db03e20b241c085a506ba0d8c1a1967f08321c0c45e88bf118e223c433887f05e623ac49581ad0b4e4bec5b686070e5e0c3c23084e70d461c24329929a85e707c40ed82c9070216941ae836306861c0c45f87ed095a12843a985c105e60f642d385a3126607d4373863912710f6638188bf10ce59fc3a98ab50df210a420c8427084a1cbc38287090d922344a6e851915e6226437688e70ff2196c273893b0d32111c7ee4363895a12843a985c1084a28c449f89cd035a169c19b83d9033e10144b283d122be26ec5108233148611241b18fce87b30cdc40a87ef28f22344179435d87021694b3f81db05920ac437c8429084e0f644a68a31139a0cdc1ae89e10e3e41341f686e714761dfc38588150fde28423bfc1db07a60f444b289bb0466334c33a470b895e00b4202895b034e24744b280fb19e50d761e7870b0efe28ec46b914b0cfe18e42cb89a105e6029c3f5880306b9235e46b88d90fde417c179895b0396075c48e943313011dfe55a84290846109c37386c92c56072c179877f11b254a48a5494d87021694b3f81db06861c041ec83810b4a59fc55a86f90852108c21388bf10ce253437386c90e0a54a4397494d917e076c1ec851907021694b3f82c9141e287451189c90b2e22f440187270c7219fcb4580a7129a26fc1e7835da7ae0d724a6c71f075a094c97f89a7129a252a511c8bf0fda0d0c17a4a1d8fda28944e38a118c720bca507c8670fda59fc3a9872f22961c14468966705e619fc4df968b075a094c97f89a71296271c4a6c1a716d92346943903129b90f661c085a52cfe07c40ed8753059210a421388d1085a0f6437694c32d723fcc82685a30e0629fc48f43d98592076c2d283d911ae2304500926f056219a434c8981057225344d04a01a26e27321ecc1db0702169416483d911a1276654b89c687b359fc33483d9138e25b42d182b9056e452c4c489a704a626fa1ecca97146226042d182b9056e4f9c1ec89a091a359fc1588a17138a0d0c38088bf0fda0bcc46886690d3225d415c8991129b029c54948d18c7228422d2c38103e22ad40ed85a5129a2344a618a01142e0d0c3668701117a2324401905f2cee247c38f89d8940307c4b5c86d106861c0445e88bf1192200c433905f2cee400c48f870513b30ea497f94db13af069c982491f93ae10b44ed48d18df210a421386eb209a1b24a5187050b2e23441a18aee91a3528c2cb8a3b0daa1cbc48f88d092b75a0456f494d8b4a1d4c25684a10b822534b5c94a3142d25360ed87530b4a0e041a186cd0e02232482f8343095a12842e081f1294618040cf895a8c0324cc21689388b4b0e040f881db0ea61be425684a1084e009c253865b0fae1c143a5871f0c0217044a683430d9a280456385a50e0622fc43390030e5e169ca5189328b4b1b341a1802b095a04ec3828a2713b224dc50e83cf08921c0497d88bd1006428c2d24a019402276448a8937079e2baa500c6cd06861c0c45f88670e5e169c49688ff079e06bc97d494d805612b409d8a31127e27840d685a7079e280448e968112992806521893f084e009c2538ac7144211242d2460183b61be43eb871f0dd20e041648601140242c4a3a83bd13020ae44d04a0193c20f3c518891d2d0206bc4a6c4051022247e401967a8c031be43eb870506861b343008701117e219c3978597294615b2300c6f90fae1d2c382865b084e009c2538ac70c022a7446b46018d9a1cbc2cb94a30ac50e060f881db0ea60b2437c8a4f14660d0c38188bd118a22fc4648803106e1fb482f83810cb629144a68a0113c60f3c20281ad034e06bc4a08967123e0fcc8af8a230892283c4e787d70e0a1d2c3004a0f8562521c0e5943313060ae411289a308da029c2728a9294030d0c3a986f90852109c38f904d0fae1b9c4e79479143125363a982b10df212bc1b7894d13c61c7c3eb89cf07060e144d1894104a6029c4de828f056e33ac4c1494d86e20dccb4c89ce870307c455a8753149e28cc1a187031192417c45f87ed117a200c37c8429084e109451e842d14320e044e786eb209a1b244f187050e961d34300836f29360c0c302c31d25bd18061e7835d080a047c0d381af12ce)))) (q (q (ReplayFast.packedGroup 6 0xe8c2e180a90d464c84044893f124a41a449546a393422a5c4c4468da0f219d630d95ce873f009c015839f2a2916ce0bf842908461094370864b0b66090c143942d2bbd16ce0bf86e10852108c32584a1094e220c27343258852109c192833121a5139e00984a115260364a1c828d04920f04a8a4231853600ec900417f82fe1a64253817f094254720bfc17f015a07c42148423084e109411886e30b6619d4273876d156a2fac43744e782fe08c43718423084e139a33ac2310ec216d22d9c2310b661bec337875f05ed16ce2d9817f0462181637184290846109c43745b3956a16d2273c5b30a650bde37d82f7195910b634d95ce846308c4056817f095a10a40168021094e109421687670ed60b6c00995cf00e6139c2a9808f0bd619d4b2f8659065a080c04181fd0c021a343028a3b143e28f44bd965d12b91a364e789cd138e25b44a596630db6236ca4b46058dba18144c1898112f22514b3886da8c0b0ce461f460194a228fc4e895c11309139e34680ad085a1dac3b382db002612bc016967d282602b4216876b0ece0b6c009967d06a2198c55a823102fe12b425080212b9e2a4c20b807309ce02a483981f50d5a1b2c2b5915d020e03ac3038601149e247449f89cd116206ac51846018dfe22f4463909f0efa180430246079376241c83289a689cf01cc3b38663156a108c213815b0a661ab4365856b22ba041c27386ff117a231c84f877d0c0a18044de89b30db62522302ca35124218144b446018d16291451386db12bd139e5218a510d1626ea216c42d09cd15661d180a889cf05fc2ae81f1015a05fc118868d0ed21a6cae780730492185c1278a93156a12bc25684a10852008421384250c0202a427386390ab21bac8fa83a70e461b2468484611a0915662ac89f5111227022acc6070ab2293a303c88913a2273c484892b07aa2baa300c7690d36573c30886170aa22a4c0098ab52922029c2118427004e00ac30084610c0e3c3a300c0a7027e14642118427004e00ac300860782aa0f1c29981930d5a042c1b0915c8c0310947898f0f1a4e3f3a118c0ad02fe07c411886010ed2181c34682d92b9e0924ae78073084a185c30891190d4618e4b34826f0db211847b18cb31f551b66ac08f648d475a44a4884e68d1b008401380950b3e573a303c2310aba05fa300c231085b1d942da437f86a6441c1f08a7d2aa614b40b04231815a1d9c3b582db2b9e0dbc257802d04624754a099106846312b43b3876b05b600842138027094e109404a8351082e0ca41f285f125bd05fe0f880ad143616d4303869b2a1a5af4010802704621a640098a9301b205fc1bf876529864c7c45e88bf213e219c36d94db07ca10b41b7910720f6105a216c42d0cfe2a644c880a70c0105fe0f8842d0d9a12b4015834307aa1c0445e88c9213e417ca7c867f0b8e26440538601071a067c20294db0352064c0bf94f1027508c62da8699015a181cb5e81f12a1a1b342da8a1b0d361bfc00980d9117a200c1188663047a28dc345950b055e53ac1f4837f2cee247a118c0ad0c0e5af40f8950d0d9a1bfc46287d5117a427c03988f514361c1c2148021084e009c212897b0cea02541a382330cb20434a85832d04060c9c1ee868d2cde08c43a492910b8e17642ea854f1225181e2da869b2d7a07c42da876106fe0d0c3af94c30e4a2ad40568a1b095a109c25384250c0e15b42b188b30b8e17c435181ad0c024c0436b96ab1756247a351c16507aa0d0c0168021084a1c1435186d904ca0ad4135950b1ebe334c0fd470588123db440b846128f91b6613786a38d0a22648069279158a39ba303c429084e2f3c86945b5ad7e19e20bfd6b7122102b60bf80ad2d7e16d2302c3490e2d16d60bf80ad0cf116968ae86788ab3533449f44e7947a27bc51d891712720d0c1c681a90621111e35a83738846109c2ac434b8852109cb5a417f815a05fc1a5875713e50d2e0bf89d505d602b44ef86f90e261f5c4e5834b06e21b8421484232cb622221a5c0ad149105fe2148423084e05fc178834b0eba0dcc22384e7142e1b9c82683c90b6a14ca2acc6170a65139e0bf838706e5111e1b9836f02fe0d2c3ae8447152e27d2223c0ad02fe0dcc36f836f066e3e3452443d9811e50da1c3c36f152d0dce05681f102fe0d2c1b98a4b0eba0f644fa83870c36102e7878461084a3c321ecc6d905e2009c2538a97070e0e4c91b892f0e3e094c97f80a7017626ac30d80d701a60ac416880730fea590a1b9c0ad02fe0d2c3ae8a4b07220dcc524439185e20e44b444373815a05fc1a5875d149612bc214802d084a0dcc33b83819fee09721b9d26f111222fc3f6837304d627cc1798eff058e26e21b9c6d9095e00b419d890515b60d8e163825c869702b41a58a4a85930b4c8838021004e0b221a5c0ad145a05fc36c80ad14920cf438188bf0fda0d8c0568a4903e205fc19e8703118e1df43b782f1084a0d2c230846706e6267cb469069111237644bf826b049a3bfa1b9c0ad07ce0b4c20b82cf08150d8e1b782f486bb12b41ec434b815a1dbc1f384a7094213fc0bf8021004e3c3c1c9837d07220d2c169910706ba0b24496435d8852109c82686e70ad90d2e257802d25f2249c38f92ff04ba251c8ea87f3120905fe056817f13950b2605382cf012a036a0bfc4a7015a1284164875d09fe) (q (ReplayFast.packedGroup 6 0x114c30686d90ab2521478743e9895e00b48e3436d8ebe19c2197c6ad015a12bc0168027094e0bac3af86a306da0cbc12e80bb075e4524195910f0dc2036404994f2865f0bac214842707d245248698013065e0aba351c6ad0ebe0bac2578429005a109c35182c3058e471ca8a90d30d1a5412351c4af005a0974ac386d286db12bc250802d00420db41d780a90d45183639b860d23f6443a356c02b015a12b409d86ad075e1b4c54995cf0126128487f868d0ebe53ca369c4a100420b54924893d0c2e3ca2356c4ad2a4a00ac09d8719095e10a401684250ebe1ab4369910f0dc2097416392ea8da71ab42508021015202b422f8bd318011ab62508021015212b40158137095e00b4351c9c301ad0e0615895ce81ab035405683810126573c257802d06c50e0606a86f90e260d2ca8a868d0ea612bc214802d084a0e04338468d88521dfa273c9c112da0adc4d3440b80420f0c05393aa81ab1be438980ad08be12bc256802d004e129c21280d5014e0e0c68182b105a20b0c09a910f26f2098c36b80bb17a638247098df31c22408c59f962f1c2d035606a82650df21c4c1a580ad09ce1b2c3708737092a102cae780bf05620b441618f291ea6249449493af127d102e20580d88ab30e144958375137d0e161c2837112591486b5d89f489cf1d5438980ad08be1c9425684a128121cfc2de8519092a2c7c219882511421a1206ac6f9015a10a421390d3026a0ac400982b1092a0352205c27f01a50e7e5bb89f287234fbc51c4383892a02b2101c4ad094e1d2c2f541ef895e00b4a1141e9895e00b438c8a930586098a0e0c1c113ee0e444e041c18382273c1c189a283830e2cb44417f850e139a056c4a10042009c0bf81c10d3602b4334869903d25a640f78095260247720f7c17f03821a6c05681e92d321b8434c875f0942008468180a926025a7c2b641e9838205fc34d80ad0dc219a4b53869921ee2a4a056c4a1094e220c0f4839f094200840138a932b9e02540f780ad07c2441c0e9c3a10ab102b61cf8021004e0254056876b0aba074c053840b13ee27d44f489c1040624ba205c39f06ba0cfc20589cd142e293c290893e88170e7c1ae833f015a1c0c45f8867081627444e789c512561c1c1c6931088170cfc38188bf0fda102c50c89410ceb0e14a3c440b8da60cfc38188bf0fda4c321aec981130625b44ba8925040740f429041d3873e00840138095015a1dac2ab855d0c2205fc0e08ab5094210a4211802d03ee02a432595a30cb61b2c0f881d30dba0fac54f41d380e6080c52189a1139a5ab410481d32545080e3088021004e0d741f48ad3247a264c10182b90d1907c64fb89f512e227044c681d3072222220f7c1e92b9e0e7c0108027012a2a4c00984af005a07bc0f8826086bb550434682b9130d07c6056817f038207c4256802b014e04ec1ae876b0c2215742ab81930dba1b64205833f0e0622f4464880320be19d449589430e1e24b233ac67506ea2de233aca97033e252a1aec427005610943b2964906ba17d49dc41ef83d205fc92e8a93014e0a340f783c883d305fc05681f1004e00ac21294730cea07a45ec8cb08ceb05fcb4c86e9073e128401080271526573c0548095075242c21cfc1c10cd205fa097c12f04c107060568021004e070435186ad0cee0e7c3b48767070e025433a439f873e00b425786ad192e05fc3708429084e00843858cdf173d1c2e35684232b151ab63be824f011e1a8c0e0817f015a109c212870b0ece1ab438b86110dce0ca4a80470b82fe10a4385877f8846501a3bec70b02fe1a8c0e080ad0852108cb1394070e2f444c3b4470b8d4607040bf80ad0c8a092412386ad0e1619d43b6470b8942129c3b184ff2b9d1ab63b48417064229f2351c17f0e161a8c1588429015a1ab4a3981cb0cee009c01584250cb2080cb25834720de579a385c0ad02fe1ab44bf47059fea0b72356c42908460b5c3b486e10486192a351c39f015a12bc211802d004208740fb958b274e1da21cfc17f0852108c21386a30dc2192c0f68c970d5a0ac409a86c90e6214cc0bf86a30dc210a4211839f0d5a109432581ed0cee0b0c32c8203192e109c15881350d921c640e5969912fe1c144fa89e9275a26aa382c33f04561f4c40a89df101e272a205d6bb08151b7636e89748db327d44f489eb13f21b644a846ad8942129c44186ac8dbb26044bb8985128a1b6681e885c8da325d44f482b7135d1ab60bf84290d461b84211864b03da4c3c549439f82fe10a435186e10846192c0f681c1073d1a8e0e080ad095e00b43b486a3174a0b3a351c1c1015a1da41cfc2d3073e1094af245b392aa248c2d48966888f02e479b439f86361e621c3c429084a574488341c182fe02b42d98769070e07040f68413081a41cc0f7c3a1005612b41dc813b0852108c356864a83831da4209836f03de191482e967d03820b120f7c42914d6072c0f7968e870f02b42d987670ed205fc2148021192e0e7c35a838719be29aa1c3c2e9095a0ee4a9284470d460e1c36686d114310e7e05685b30ed2104c206817f095e12b4214842700560e7c1dc9073074204ec39186c90d5b1b2c37383870d4712b425085c3127e4afc044438787420ee41c389c5139e26fc49585bf0b52297a1cfc0ad0b661da41b7817f095a12842148021073e51cc53586e724ba) (ReplayFast.packedGroup 6 0x24f40b381e7017a04ec09b83ed033103ee089856901f6023c64b81130ad203ec08d808f070e0b3c1c282110c2e10a421390d30cf22ccc0568763095a108c01586e10d1a41d40e59515067604ec0f38374864b02b4211842506e634ba07dc42508460b3c5038211015a0e1c3b181130ad20e1430b84ad064a238c35a831d01f62ccc290966120ea1b842da4521815a12b4211802b0a4204dc0f3892f124624d449996a912851ad621281130ad21ab608e93c30beb0c6caf243258852109c8698325063e04721c3c1130ad20b3c1c284af095a128401680210ed20e1c2fa82d701b64f0ca19833107060a34a1c83a3076a1c8c99881fe8beb10941c381130ad21da41a98cbf2bc90e1e0898569011e19dca79862d0422185c1c380ad0ed2108c064841302c6059c49e4387815a1da408c8083011e084416785f708460e1c1b78f17149225fc4e59069290916de05684231e010ce60a793bc843700b4013808f0435084608984a1179e129c27f83850672158c2b6876f01fe0d4c108811c8a6710a42128ff70fb9084608984a1094e13fc5e7838506721d9c21384250ac622cc3a7856d0ede17a4214808f0422129c1a984af005a14cc2098a5d03a6098a299c4af005a561420b4385815a108c5ed43398226109c2128339221e1b842b1856d116603fc81484ad094e1db42f8835307ca298a19cc4270852434c357871306710dfeb4e89b88673044c2118021084e009c21285630ada1db445980ff0bea0d4c04191d507ca105c16b82d31aa655b2089c113140d0b3e25084a72a39044e08981f5884a108c0568f148227128425381130aba13fc0568423059e2f6c33c86e70aba10942a98339095a10a4211802d0042109c88782032bca0cb418d832723ae020c08e86050a6607d43b3904d070a0dfc1dc81f714d50dfe015837f019237721c2c4a11a46597ca6280c306fd0b3e089808f015a108c2db84a1094e044c2ae84ff073d044e08986e70b69044e25084a7070a13fc08986ad0ad60ce430283390942129c27f86ad221e109421484270ede1d9c826874b0b6a483416786768d5b02b42118425209e34c2167c2d706a212bc0168427084a153c1969352822710a421180271fca044c32585b4822700840138095070a093c35a86e30dce1bac3b787670cde0f9c7ff80eb0ece1dbc1f3891b2cca0b3c5168a491396044c49e4385815a108c30b861b0d5a3c5c21180ad1dce130c0108027012a108c21385330dce1b8ca5180ad2cca0b4478c8f0119660e12356c0ad08460e7c2dbc4651b250e7e05684231e2d0e16b268a4886e72f8c2328d328673108c0568ca083df0cdc19c897081ab07f41c88fa0815b02b41c281ef01aa0e7c1b982d12cc90e161cf81ef01aa0e142148425015a1dbc3b486710ac23fdc36c89ef147a28ec48b897b136a0f4415b82f32ce60dbc1c6837703461ab44ed85b712b91b662128429073e03541c2876903de19c47fb86d90daa25fc31c89f3137251ec52446dd89864c6495d844e816f130c05b84ea8db30e7c06a8a4a8da70adc4dc46ad873e24f2351c38d15cd18360d581af125d16de38f92fe8ab300dc10b43e986861c0446d94f8873f1a6c1cf41ef83de199c05641ef8942129c44183e92d3207ba216c97f2d2e29020f7c42901aa0e143b4842707d21ba40f743e981aa0e143b483e9112a03541c2960287d303541c284af005a0fa421685591e1d10b61f480d5070a02b4257802d085a15661e383c9014e2a4c1619586885b03541c2876f0bee19ac22f862d273a212440f842d2a2a0994a42442da0463bca1f4c38501aa455a1e2c059282d0f0650b85a3149d0efe25084a711064db21cfc37301590b3e01082d30772029c16793aa82270d240d58112870b02b450183738942129c441837287070c7489941d3894200840e94375927e24bc49585591111035606a848f01590db64f9837513bd0ace4f8837513b905fe4c382b312fd03560bf80d5095e00b41b6876d17da02b41b9c4952b9d0db61c1842c860324dc48a81a913d907a680c879a82ff07a40bf836d077e1b9418384a121fe07a40bf836d077e1b94181831f0ebe0ba4b52893c83d305fc1b680a706020c7c0f4834a860305fc1b680a7077e435c3728021060249f48ca8a9286db05fc1b6875f0056008425080a90dca12b41b98303063e0d2c38c87310276418449e437382fe00ac1b680ad00420dcc25080a905d2117c2568429084e0eac39d90d302760e14316808923f230021c2c02d004207ec1218a9286e71b941748429084e0c1c182831f21a50db60bf86e50b6e0f04257802d2d610ace15c82b313550cbe4fa82b9130105fe0bf832f067716dc1e18fee865f0e0c3b1875f095e00b419783632b9d0cbe21184292a2a501c21284290ce21c14ae7417f815a15843b1817f065e1c642ad8933125624bc47f86df070a0cec3f688bf24de24fa197c0ad0ab605fc38c876301aa1d7c52689cb13e60e7c48d8a150dbe06a4b0f417f954a0cbc0108027005605fc1c196592b9d05fe21484250cb21d7c19786ad0ec605fc30b836d06e60f141f4437385a2573a1b6c67122c61b842148423078a573c32582c32b9905fe21484250cb20cbc3b180ad0846024c1b686e106e60f140bf864a86e702b4370910f06e60cac37e862d01260cbc35687630bee03541f4826522c6))) (q (ReplayFast.packedGroup 6 0x3d47dc8fbb287655ac42788471e7622ac806812f198206243a08357017504be05684af095a108c016802b01ae3ab480892850522059493b4115895a129c30890e501d62ad408a817f038217c42a9829281eb07d425684a7015a1844872842301d61a6c0898ab5095e00b407a826504e209bc12e812f017a02e41558e5520ae527ca8f412f8c2212b425392d90d3658b4157832d04ca12b4253861121ca1a6434d823325b2351409785f10eb61d2c3a982110fae0ae40f8412f895e128401680210172035c0c8812f015103d60fa84cd095a129c056861121ca108c039811301ea079c462883708de086c14882331a8a18b43419485113242942ff900d28ca237408a80b91d7d086e14b80ad084603ac01380f50042025426684ad094e18448728699156a128410d864d06ba1d043ad87530d1e261c45688ab0f46213c46e943b06ea02eca67903f1d7d0dd625684a7015a18448728423022a3c621aec0eb095a129c056861121ca2ad4010802701ea025414b821b0cb6046c26684230d3610a421385f106ea0454392876121a61a144c38b332756226445080bd201a213c46e943b1d7d0a5e010802701ea025408d84ad094e02b430890e5084603ac55a8429084a0c9c3a792d90cb217c414b8d45022a48cc2ff862d1a6a0cec75f41e78042009c08980f5012a046c25684a7015a184487280eb0d321a6c55a84290846109c1ae8385064e1d3c96c85f10bd60454919818b07ca154c06b876b130e1b4486980a70b7e079c49f43858042009c04a8119095a129c30890e501d61a6434d8ab5095e0e141198d450c8a443c3a585f10172035c5a0819086bb044c07a84ad094e02b430890e5084603ac55a842906ba0e141198d450c961a3436586e70dfe070451883c11e310e160138021012a12b4253861121ca044c0758ab50852109c10d865b070a17c42f58375022a154c3b090d30da2261c7f785bf127e28c40d689f4870b2ad43ad874b221e1b2c37f898113760adc4fa4375823212b425380ad0c224394075869b156a12bc21185f10bd61dac08a8553220e020c376910f0e46074c1d083a302ce249a1aec611095a10a42538425064e1d3c32c85f11a8a0f94346876a81eb12b4253861121ca03ac55a84af005a0084047824f26c2151c14980f50be20fac1f7826286932cd43eb433b95521a0a167ca0d141628244f382c38d9a0fa214bca35144e1a2c4d942938c2203ac3ad87530bd215b498589a9122a069c486421192f225c44be81a7089225142f48976838312840e092408407119482241ed884602b478d41db895a12842e086052cad04560758ab5095a12840bf85e9022a16ec0e0c7310e6e443a08ac0eb156a12bc25684290042009c84085530c0a1c8c04a915f07c204520bfc0eb156a10a42b182032101044e05684231dcd03ee8828ece81d7109c2128113140e0844167861101f6155c2a780eb1492070450382cf015a0844308861701f614d40898557149207b44628837094e5a14013817f0176076c161846b08460a4c7ed8ec11bca488c0648cd71f790a4e50382cf015a0844308861701f614d42539685004e05fc05d81130aae29240f688c5106e076c16188bd0de2109c212854f01d6108c19d8d351bc63afc9118175019224044a48fbb06920a4c14b87f68677281c16780ad0422184430b80fb0a6a044c2ab8a4903da231441b84a72d0a009c0bf80bb03b60b0c23584c31192417c2fb842300420f146c08fe52446025475180c9043a59ac277826b1966246c4b1884f188e4a9a161c0ad084610949e384651faa3decb1c8eba83b702b42118fd71efa3f6423796391d7905fe0898a07042203ec2ab8a4903da232482f8427084a02b4308854f01d65a1416786170bee108c148817f043a0b1c0e081db00e64f1c0f98f17015a108c21284651faa13142778cb31236258c4278c470fce0afa0f6c5bf0e060d2448841db842203ec2ab891b042203ec21384250c22153c0758a49069241fc38141c1815a108c2128f7b1efa119450a891b2166524a0bfc427084a084430880fb0a9e0cb4af240fb842202b407d875d0eaa044c2b482cf0c2e184450384af005a009c253817f27b207040ed81ed0cf20b0c19d80a701a602ec91a85e686770ac4056875d0eaa185c25684290846109c01384a7005609fc06980bb0bce04ec82686e902ce24ac4a0892f127e2d1c49442c381b607cc0538a4b0da216a449e41ed895a009c253802b05a2036c06c80a70176179c44a813a83b7070407d81130ad210a42128ff70a660b0c33b866f03da0f620e0ca07059e0844056817f01f61d743aa81130ad210a42118427084a41747fb85330cee19bc0ed8355058e070412888e30c8a41341e341f3815a108c2128dcd1f7211947db417f842203ec3ae81130ad210a4212808f0cee3fdc19d81f32bbe05fc2db41f3822615a404794f302360d7437481f306090d7619d8425085203ec0898569011e19dc7fb8211015a1d743aa86170c220b3c211837524a20d741c280c902ce057c49e4385894e009c05d80ad084629747dd92ab014e16ca1aec4a705620dcc52e80a706b90dd6212842901f6044c2b4808f0cee3fdc08c82110eba18441f98199018616dc4bf83738da627ca19dc425085203ec0898569011e19dc7fb80ad0232084430b8611095a108c015905d1fde) (q (ReplayFast.packedGroup 6 0xb4010802b052205fc0fd81fd25520a3417e83a7027603ac22f80f5098e4e742118ab5015a12bc2568849109e1e3c45586950e821c8ca46910f014630aa0bfc0eb09fa1bd422f80ad084610947d08cfb1f463e3c26184ed0c9e1944424884f108e42943f388ab10521a0c34282bd28c61a5436a870707aa18ec442909f0fee1d2402d85390899045607580ad095e12842118419005a00842128265022a05fca3384fd0cda07ec12e8261059a415c05481e7271a05541d495651f423e8c7d28f611e6207b6261956a83cf02b421181db834a3e3c0e0c26f1f31069613a8b5c82ff0454326817f0ce20994257802d034a076c0e082eb04c1070613284af005a0d8c0e041db834a099405684af084600b401081ff048634648c1834a834b0994016802104de09ac0d281ff048e1b940ed8302834b02b42148423084e33f47cc8cff21a505fe08a826501d600b40108ab50cda1d4c3b0869b03f605fc0e0832f057206944f741c1815a10a421184271a323e3c86982751dfd069605686cf03aa526430e93a10c7505fe08a80ad12f626044c289710d9e18741a183d50e022314464887520be18ec13a826b0805045608a821d04ca044c0bf9515038206940ed834904ca12bc016945329dd076e13284af005a57120e0c113149106961328115043a05fca8a81cb04120d1c837811301d6117c115904905624dac4dc89f307c644720bfc113022a082421484230c9651cc3658a49292e23143ea817f04de09d4af3417f949241a44e5411582264d8c07541138cce03aa07ac699073d03ae0758699073e03d407584e502261a6c06d411389ca03d408980eb015a10a420c8115098a17f40bf832509de211caad81db034a51543af93d911e648e20d2c0ad0846109427285fd098a1a6c0f984ef108e1064aad81db109242940d288e303821d643b2861727b248e447e88fb11f223bc38383d50e561bfc45e880306b60d9447641db815a108c2128f4908ca36920e0c4e5015a12b4250841911e64cf4a3593d8834b02b425684a104de3f1c9ec86170b82029c4ca417f822604542fe80eb11e227fc3af87590eca282c5048a0d13ce1c1c097838b071a263c0538930825f1b341a18701117e219c20c872f0ae244d208ac11509ca03d4075812f0d3607ca097c4e5022603ac0d289ff025e1a843a981c0825f03ac056842305b63ef468c817f025d07060d289ff022603ac167938f15c9045626381130832045447884ed1092213c3fe87e7034a27fc2ff81db1416070450441db81d61d4c3b08aa08383044c07587090d9a1bfc45e88bf213e219c39783ff228a279c14c875b290228320d2c1a501d5045627280eb0562131c07a8113156a02b421484230832109c2128325022a05fc30893d9287617fc659956b109223cc47187fd21a628cc2d0893702aa3b5a0bfc0eb156a12bc2568429005a129ca2a861702fe07040ed85530c0a056c05382930ed617c4223825c822b02b421184251bca11947ea40f581ea07b4075811301ea1a6421280ad2232108c34d84af083204547e88fb70bfa13bc42488472ab61e3c8068f492c663aec05e8e5b240a0a047d093db1f9504560758113022a1a641cf80eb0bfa4ffc423900d1f3e07c4479821b01d607c410882c903ce03ac056842327fe21243c788470d362ad41198f0b015a12b425084230e76170409f80a304e23c02119c0ad094210a42118419084e08cc61590d3298a556c71042c9815a12b42508423013a02f41198ebf052f056c5f8421181d607c4056842327fe21443e1884f0fce21243c785fd0d3610a41408211017a3ab462e8ebf1a8e5154743421181d602b434d84230422397a140c14d04f2028a108c36f015a108c0758ab51856392c0ed964707fe45144ca89ed05225a1c16441f1815a108c9ff884921fa1e3c423869b042207c411993e9050202f430b8e5e850302b421186171d7d08ce05684231caa02f4b3c41f1812e07c410dc4190ae24d22108c0ad084608cc10d82111e0108ce0568423083202f4aad91051d0d086e05684af095a108c20c802d0056556c7108365027a4544131421184e251a40f8c61703cf02b42118f18822b03ac34c80f5022602b42118425022a446450484ed108e3c6c47880eb0832008401385fd13fe1d6484d8a0d012a4d242ab85d513f906963af87590eca0b3a08ac11501ea03ac05684231fb234cc7eb869b1f7203d408980eb156a185c4ff81db03ce023c9b0890f2d0a06944a941e7941227fc07a811301d600842138027084a02544b98119068e153c381856313fa22f4b5085cf1006282c506875b2ae2279a08ac113015a108c78b80eb0042009c2ff90b713fe21443af87590eca1f0c5058a09141a279c84d8343012a04342ae855713f627f442e85a9036503d608980f501d602b434d8699022a18444ff812f084612b4253842503ce3f4c7eb939d1092211c3c793dd1d7e02f472f8271212a028c4c78fa50502550a0f3c0ad084603ac34d8699022a18444ff812f11e212b425390e5156a10a420c8427084a17fc7e884cd03ce3af49ee829b11ba1f848a2879b1e1e5a6c8698a0a83cf02b430889ff0bfe108c075869b0d32045409780bd1cba09c40a790c9131e24c4787939f02bd04be05684231f7217fc7dd40f5822604540568611084603ac34c869b0832009c25381f5099a) (ReplayFast.packedGroup 6 0x17407580ad084600b401084251482199432e80d480bb108c0758117073e00ac01380ad005a008402e88471052537c52086650cba07f41c88dc280bb05fc1cf402b873e099401380eb0056017416980930bee12540fa80eb08be02b421184c309d6211c41494df089e35ac00090aa80bb03ac24a80db00575a6401380eb015a108c212802b00ba3edc520866512fe12546ef822505063e8202ec0eb08be02b4211842505a6032405f80931bbe3dec75d8611009a586c7ea402b804e03ac22f80ad0846130c08b802b00ba0b4c05f80930bee13ac423882929be17146c0409385d25acc3b7405d884602b45ea8dcc8057130c01380eb08be02b421182b1149228e45208bd509da1bc498f866517be211c45e897f10520d1c227805d00b61fdc6da83cd07f241cc4f9402781d6009c3338027022a10a42118a49133e5a644e5833d24de22fc3f6802b0d1a192c3738a1528f2292c4e5836f2d260e4c1698feb127900ae3268027149204544cf9699005625fc10489cb24de23143ea833d0c5a072c3228889085a08bc158807301261c9434488a30fd203d44f9837306e25aba07ac64d07ea1d5cb4e82bc8127272c0758429084e292c1be839313be24f482680a72ba61d9a015c66b01d5009e056812f149228e4367861d004e18ec4299280804f04bc3268671025e03d4b328027039600ac158828f014e24f4525811501d6117c05684ad0942108c10e80932c4e1c5c0bd876f145a17041fa85a71f9a378c0ef82c082f7292c52480eb0ac21d7448d89f315922ba450a402b81ea04bc5259665004e1934075802b0ce23bfc10e8fed127a0e344f9941f0126589c20b412f81d613f408b802b0cda03d4013811501b616dc097817b219a109424c80ad0846067c7cc8fa319663d820cfc0db015a108c212819f1e1e375c7da8035281e3f2a0cfc0ad08461cb44d18983014e08944a081511b6905ee06d80eb08be02b421184251fae378c0bf884b0f0e43347d2901b1fa504be08a80ad095a128401680210c2e01a42e0852d014e26844cb896b03f61b3ca4b861d060e231459c946e822f1254075402b822a193434d802b133d03d6392811501d603d427e839f01d6117c55c40f5804e04543268a491472267c30e86710d9e02b425790d713960cf493788c5117e232443a87ed20be18ec0e58fed127a03d41bf95d50eae5a8c4f98675142903d60758093058a094c669836d13e6067c4b1402b85a219c2013c027015202b439d8115095a00ac4cf83c3075e24f409d943c815302b439d80eb08be12b421484230832109c2538ab509fa1d7c8698d3321ca34ec6a185f90ae223cc89a402783a603ac32680f50396009c336836f022a02a4148868b022e26844c689a3130e0bca08bc29101d6117c08b9095050a05fc42380eb0cda0dbc05684af095a12842118419005a098c1b283a7075a3884300957d0eb2170472f4117852203ac33684fd06de02b425784ad0942108c016828504c60d9472e83a7075a3d2c3008f5302921d642e08fd6815303ac32680f50396009c27e81a903a619b41b7811501521d043ac81170d2a157c0bd812e835302b42118425098e13347e8417b81d6117c0568423114e22ac3c7884f25ea4e741428e5c825f072c056896b1342265c4d1899513220d1c09786370b46147c45f41178eb203ac33681cb06de045c4b589a1131a268c4ca8905068e04bc0d788c90622417c1128308822f1d64075866d06de0b5408b83a704a6181a08bc36f022e029c1df80ea822f06a40bd8117060218340d688fe82f726044c1896f124a25e40bd8902835327dc4fa89d3125e24340bd89ec822f0cfc08b8a3b1462293c49f89e10c6e169c1e7877b0ba1045e19f81cb025e232482f8405061240141e7822513c6242cb318116825f53ecb3187008153074c075864d01ea072c013866d06de04543b58561015226944c2860113f2294451f8921067e0ef41d389e52932250c46481a9291102a607585f703a6193407a81cb004e19b408a84af094200b401081eb025e07bc1429565174602a20f7c0ad084603ac27e8e5d205a089424a8de0825f03ac2fb836f022a117c056842302fe4254424884f214a1f9c34282bb025e089414284951ad507ae075845f03de42540f541ef81d613f405684230d363ee20f5c36f015a108c0bf8849214a1a1409782d5050a392a097c70701d6117c4d0898d11d204bc16141d381d6193407a81cb004e19b427e811508be02b42578423005a0b6c3ad81eb03de3ee484a81d31c9507be1fa80eb08be02b42578423005a1a2c15e87e30fce1e3c42792f5273a39740e9c28503a609820f5c36f134a0ecc300417fac6203aa013d66501d610a4213802702fe0e843b78769209a156c376417facca009c33882d101d6024c257802d02fe0b14131417f81d61dbc1e484fb014e036a013c67105a203ac0499627095a009c253802b07660d341de83a70ede094409d84fb065a083430880d9032a02ea07ac36f0c9a03ac257802d01ea59940bf867105a2024cb47834d074e0944106826282ff03d4b32836f0c9a19c40f5968e81eb1a6c075866d09fa0dbc08a845f015a12bc211802d084a03d40bf8fa11f463e3c26184ed1092193c85286830d0a097413186d507420e9c31d84e7111a07bc92f417f81d619b401090ce81eb03ac3368115095a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x548c12d8846842705f46778e9b042612f4a89911b05e63d9a149cee302fa139406c82cf058a0a4c6748f7705863e12149c2c5097a05f414982fd04de12f488d862d06021e6c46e4301a14a407217ec4bd19ba544c88d8f5f05e718b416ac26b06750b3e0be8213059e0b5467482c31eed0b560be82cf098e07ac5308ce105850b3e2638e971d263a546529522859311847734213898e084c7c242c582fa39ba161cfc704de2aa2159c1e911b90a4e6778e9b1ef209bc88d862d067508ae1f7908f055d085e390826083d73a4c0f58f7484273dfc74d81eb91ba4b1ca91417d817e03b405e8db11b6e21646da817d1b76331c07680bd008e36dc0be8dbb28c236cc137939d1092429434181cd8c5a461a0bec021097a10745e880b502fa4e74a00845f1b7a3fec9e284e124aa46e20bec849108e4294abe8fc71d9e44146d9412584ee09d471740ed824a03b47748465212a381a092c0ed006a3ba402984c308ca10740be859703d60734aa8939d2bde52fca078bd51092211c42581cf043e089c37a900d10521e1c994807b01e2084c04c92f7250a40640ef8771053e141c09285d70e12160a109d2471d290756145938c839b11941328275215a4e740e6938d008e085c74a41cda48e3dd20bec0ed006a084c77481eb02fa52fc3168bd50c9a4e14a07417d806a014c2618465083a09d49ce940f17aa2124423884b043e089c0ea81cd0dea429480688290f0e1a04994807b01e208ac12d809925ee4a1480c801903be0a7c28381250bae1c240be858284b73a6cabe80fa84573de466e817d1d250866ad98e36842f026401a80530986119420e88471096403441481df0f0e404494294df265201f410583db01ee1bd4113831510c61fe428385d70a7505f604c80350986119420e8849108e40344149011250a4ca4a07829d053e03dc11387fd24721e9c2bb817c83df164c295938b0e6a170a0f5c0bf042503b6076821323263b820dfcbd504161194a078a73068a29ba076c0ed03de38c46708ce5040e084c77484c308ca4d7488f8847109640343c3932f03d63a52076c1ef040e084c1588ee900a6130c23284e5014a2f4c6fa8c0f181602649ce8bd529ee4c9ca0792f7042e06fc42486510c9e18d414f83450a0a03b480c85810ee507be0f78ee6837f014c232841d114a2f54a078a73109208241a280190456187c0df87d083df084c10c824303de3ba210cc21304323ba210dd4ad1d9d07be23284c3006e07ba10ccf61098600dc2328bd5281e4e6ca7b42139dc63ba4a5e8ee90466084c10c821b2bd638aa119c46500660842117c6471661086e7748213248e086610d94bd0431086e23284e5040e084471888a50026211c6fa900d11b908662cb84c308ca08646728ce11ec22294a2f8bd51092211c7ba864f214a20a41378683265257bc36a87290c76221444588530f0221fc45f85370a0e1bfc30190190c2e28ba10cc4c308ca00dc99395210a32211c42588290f0e4ca466193b684273ba410982191c5a3dc40198465223e2a444574219914a21243c790851c0d084e7748213297a3dc4232841d273a211cabe8ecf220a3bfc0d295f684273b8c7748213097a10744528849108e429410c8eed2afa3f1c7678c791dc9086620e8f672afa3f1c07d8f5e8427119410994bd215a3daa109cee3042600dc77342138426119420e84e5281e229410e8849108e429440f900d0432433431684352afa3f1c76791051ee908667b0801311ba3a3a109c4c308ca3dfc7b8803704b6503ca7b87471ecd0846138911e840f00cc01b8e3083fb054c8b541f585460b1c0f9c2cd2bc907c62b681a90ad507beac894f683d713940528ee883cf030cb2841df85ca0b9c3b841d38dd60d3418241a98dce44f20cfd45728364c0c1f8865f0aa6532a0bfc25f06d646ea0bdc037087104be7de80131d69045e02c84cf0f6a00149084115a58e58ca089d0f501ad03d60108213043200ba075c347067a2c9ca3a8b7a81ab0b5c5ce40ad868245b43d440a988ca406a049c45f2745017604b8b2f269100b601084b709b2182c259912d21ca4992015c4752745009e23b93a2804303ac0158661015a108c01580eb09fa009c22f842500ba266416a80211f6e3ee42618bd509da373442388290b8a113c7568001017a447c7254021804e290c0498a450d9a00ac02e80eb0cda25f41a386f1015a108c27e845f095a128421280a907ea1d943ad8a27148e008449d85c10b4e3f4c7eb8d35098613b442788470fce20a415e844f0e02081c1ee805b251500863ad8a470eca289c52286cd00ba266416a80eb0cda25f41a3802d0042029c1dc828f0e0222f484f86db12be55dc3338bb08153009c5218093148a1b34015805d133203ac336897d13e20adc4db825313ba0ddc1e79155292d024e015802700ba266416a8a4301d619b44be834711ee02b420c84250e4a199c3a987610ebe28dc52389f1144e1b3ca4c80a907aa232482f80931276029c2059301051e1b9448c81cb2d3e06bc50984090d5212642cc92e0812727c41ea81ad260e102415982b704a626da02ec0eb0cda25f40568423156a12bc214802d0042109c132811303f628dc0ea867f04ba33fc52282cd21a6079a015c02701d600ac3328a408057009c075802b0cba2902015c02b085210943388ff520b900ae5d0802b004e) (ReplayFast.packedGroup 6 0x82c06f80c91e0e072425e911b0c5a0e1e1359458870b4414789436782d251b20e4c48d278a00fc1b380592c323ecc1588d11097a02ac26180b511ba0e348068f9d108e13bc2fb81c92375037e06f83672be20dce0648fba86cf03247ca40df86ce2ab469a8d3904d6016404c84c3083a2374554838d06762acc3cd87fd0d0a3f34318863703b2073c38491050032037c7a64367856202ac1b98fa48457103c9b2420b815202f473e41c98cfa441414281c906ce1ccc115858e83eb02f475f40a981da02d42728385015217fc1c380ab0782082c1df84bd008e0f541ec8cd727e6212485283c507922f740fa43d996ea03621eac0592c2617fc05a8cd727e6212442390a5201a404414883c91b4209fc5e58da3079f011c25e848923764f1433e81c8878f058492443bf81da0164b0985ff1b4a4fcc4249105214a0f246eb41f584fe12248dd867d06d607d412f420b80b217fc2618dc32c26367c1df8dbf16ea3bcc39693f3109243f4852820a878317fc2328b8b2592212487e90a5033a3bd466b8ed11de22dd4779839f8e5a082e17c8a790d0106765c58847201a404441494df04161bd423284c32652212c3c3884921fa4b0c0b7817300b2586c04c85ff083a00d49ac920b03be089c0ce9226870f03b405485ff070a130c20e839f1b2655ac9f98849214a0f041c383c71afa35dc5ba8d7f079309d48a743c7a14a13940528da1220a0f160d2914f1dfd0e1e07685ff070e4fca1e0c4c3083a55ac2728d7b1b3e02946df83bf996644146e043bd8e5a43ca1d9c6f50dee112a1d3cbff1ba90e8e8828dd6873f17fc20e84e508ca2e2c42490fd073e0d8c1d383b3014a0a4c736848916ea4f141d18e748767011c25e846506c610741498ed3091210fc3169105034a52fa1d3c3a71e010eb60528e76874f02fc73b439f89ca0e7c0528e708747146417c439f9716212487e84c31dea17fc244839f278a14646ea439f9de23b446598393a20a3bca054c0ed01523bec6cc839188ca4e7423280592c3600d404c84c3083a211c425900d1052077c3c3901128424fd4a6f932926b21bd410582271002219429d850720410e3635d88dc81533bec05480bf1cf902a60548d98870f2124852826b252a1a0a054c46501521e1c86f40a981523c1a1c2c4c301da11841c385ff265a2124423881f201a20a41c2809900b2586c5b39011284217149cc817304161bd41c694c91b190e160768387070a0dfc05f8e70870f03b41c28461070e42b423082b11b92342c6878037037f01649ce884725ee40340df9284870f57c405f8ea8870b118426183850bfe4cb44248847103e4034414837f070e026402c961b16ce4044a1085c5273205cc10586f51b1a0e3620e8037259e4f8c0ef921f10350e1e27280131ce10dfe1bf932c870b139400995f106e50dfe424881f29910df600e92a486ef1184996803d29e90dd62b9853a86e73e545308ea886db14648d6436397164af4054435d8152364a167c151028a368a108c09b255908163168b6081db03b477441e789c202d4272821d049e08f415d92330522044a096c7af001a04b207dc287040903b616782112326084407680fb059e3b8497a82770f2a228412686830c5a140207dc0fb059e08440f391931c55079e10880ed01f60b3c608848d06b603ec10880ed059e425c71b8c11091a0934021841d016a079c280869b294218b432195e52bb2071c07a8ecf01ce58748c441e784ca079c092435b849a0b34151915a83cf0934aef40ed859e03b427281e7042203ec6b28d79012e464c6d78039064a4bd413b8dbb0f1a318486584bb0a5640842fb917a80c317e47774021804201821abc0211c9104160108104869b0084571434b8042216a084c0210211021e010808681f3008407c4349804248ba1a3c021217d0cf60108714865f008492a4311804212ca017c021005d0b3e18880ed04220b3c6c590971ee20c947ae90c91dfe010c3239168864b025c01c827725ea432c3c6878f28fe4082188c0ed04220b3c6c5909700860c4432382491dda43248678ee48623425c1388ee100723bb404b84c3182a4f548658ab70f190c260a48ece8307087411e824f0576060c8d1430186ca47840c142fda8ca0a446364211859e0844a998ee685e757a434142c984f23bfa108c2cf05923b9c01d82111dc50b3e07d8e06858b09246a24293abba4e720f5c62d164903ee07d80c901da362a07dc0fb1dc505f696d93710e6242042de40fb81f605f427280d9007e518407d817d09ca036484b81eb1dd1096e18394310a5a15b20f5c17d09ca0364261817d03d60b14137825b14c2338454d8aa92b25096e137825b155a338446e829b15362aa434187a1043a18b4455923f0c9a351212dc85508c23d82109c249219903ee771829302fa139407d80d8802f005cae581e081f7131c109825b05e6026407d82fd059e2fda17ecced19d202d442384ed08be3fec9e2862d0a4e0cec1358f63166a192207dc0fb04260bcc2bb82b285e705f474b80fb083a12f4a89911b1d1e18b413595d884b7084c12d82f3220a00847bd841b053602642638ecf0aee55f463f929115764a6c3fd88471f0e3d8c3d1864d115613bc93c901f0d2a17dc0b2804b0e8209242f78d45020648bc87b42f385660b3e2bb80fa85670264159425b898e05f474b8e95083a)) (q (ReplayFast.packedGroup 6 0x3c6402c809908c229840df952125ee374c5f98849108e0a441448243103e40648068829219a41042b78c65273218b432291291b5614d4218840b81ce32da1edce7d08160324261841d2ad639cc1ed8e6c8817102473b82430bfe4fcc424881f008a11846ba80372b55102627280d887473c1c5308e7c86b70064261841d01da02d4272835b074610242ff840f08520294ab593f3109243f421693e90092191c2058049177a358c6b4809127b510b60248e531ae6191c6598249219e3c4a214c4e500e6029406d44278082070c8e18d9d00424532212c39121a9102600c835b1c2a0e8e0768409298217fc261841d09ca109c052956b27e6060c42490fd084a4fa405e83a31b49109e261841d09ca2e2c42490fd014a55ac0c1842527d23b5c8828f0a884b3ef47a78cb30709108e01b953088135304204435b80320d6c20780ed09ca071432380490816036a207c4e50306383a205c48d00be09249fe80950723433ca4d912e86b703b41c884a5097a102c1ad80bf09861394009840f196602f46e6440f89861394009841d2ad6103c9ed80bd1b49103e05e8dd686b7102c1c884bd09ca0294272801306b5102e1c880ed081e102a20cc0131e01103eaf1846509862e2c4238829265214d425e841d09ca004cab58ed70c224ada205c4bd0813139405284e500263c621c8c39101d90f1639686808723530405f839110b2130c20e8f012ad632cc76b8c791e150e4642c8f1886b702f46f141d9aada02a6359852d277100660ec80a901da0f147048409072202d402c96190032425c6b986090815006602c96190b2e00642618d6b1c96398424a824d0c121a6c2cf835b04421d9ca83862d1caa1d0432682750d1e552c3414409878a382405a8e0f081217dc2fe840b897614ac84b848927be10f45e7862d0c7a190c00e91610b761c9434088a1109e22946b992130e6218aa204c4e527be18b4a42826b1c1602946f942fd89c20bf21eec4e1049e08f49198c6d293e45321e2c461215a38221bfc5fd09de448c6a3435b892a0934ac5430184ca4e340d241bf94c2130c230939d109e22aca8790ad006e53940df41d981520c0492380ed06fe0d6c1c88d930192165c780801980b2026420e826b053623741c68ab328b24bcc3cd81d90c6218dc0e786f3214a406400c86850e1a0b9c284437f86b60dfc92383c487ab1c9489243c59b2602f473b437f89ca52f41bf80a5248e39da1bfd2471e010d6e9238ef4860302a42cb84c301da1184180809900b2586c530939d215a21244278847214a4064455900d1052543c63294212732141c29d885f0ffe1a9c38486850d022a0c77880c91b190c0623084e5215a060c7384297850a29920cec4bf052d060e052801281bf0894a2140a9830603b418080a9016a0f741bf83c501da067402c96130bfe107405a848901be21ec9f98d731c5230f44248043012242941ad83c91e25037e076819d00b2584c2ff8099016a4fcc4248847214a406480683c90ade4a14808816505220f5406f8409184643a413e935e88130934021848901220d6c0b19115026e0dac07391890b3d037e02180b51812387c048827d2b0e097c01281c706c2037a1eacd63177a35a413e9562878b0674261943b1092211c80692852022059414890a500b2584c04c8cd72032307470e8d67078a15bc021836501222cf21bfc37f00b2584c2ff841d07aa335c43d93f31c96398442488470b22429480683c9250a404472a816505220fb613e836528150f760548e0886c718f47fa41838152060c6f9435b84fa0d6c9f8418386c602a40c180c31c15060e1b183dd060202a407683ed0bfe38241358c0103050fb6076830106c60f7405485ff098613bc42490a521fa1074ab5848d180e386c601826b0d0a1a0c393872b0c5a18c49fe85190112057c8e685ab1c5215cc308886915b222fc98f43dd860202a407683dd1bee0dfc6fe43dd815213941b184531c1d0d8e0548df301da0c04054836287ab38841bf8e1a86c713940528e0b1c120d8c6b04301815238520c1c0b5091a017c06184e527e65214427862d0fce466c9fe849f094a060c86a8119023615749ba914d1636044c180828e8307017c0c140e180be030c07041c994b645340178c6d038e48ca085d23d247645742a380e30215038605a81e70312469463640df816a48ec91e85e522b902a607680a901be07241ea83dd097a17fc88d862d01c2032488283e9834a5212070c0e10192335c76943dd81c217fc24693c50a320f748828ef305f2409442693f287bb032466b8f2e87ab072406f80a901da130c05e83d507b6032473943db9966441473a43d5891a4f1428c84c30bfe13bc42490fd03db375473641c981da037c05481ed07aa0f6c0e483dd220a0fa4261960087d3032477f43dd81da07b402c961301923cea1edc0c91de10f5666b80ec83db07b41ea837f017a032475643d589ca0f042298e7087833a8c0618f8e83db130c65981ed155a0f0405e91051d6d0f060f68aad0bfe130c2778847083a55f476b41ed898632cc27281ed04160ddc22991051f3107b620e81ec877f3e9c2298eaa86ef4414750420b9d02114c79840e18bfe58940708c6524ae37520e4c4c32876211c806942110520164b0c80990bfe10742308377007a1b7485793990c66077c37a8cf90aea4b1206fc0a901da) (q (ReplayFast.packedGroup 6 0x1cc1ee80190482125411684611cc2182461580b520224a141488165283a465c3229397225108b6158844700b60164b0c80990032072c261841d273a55a4423900d105250849cc85070a7621843ea822d0d362ca21eec05b015602dc1b9c4e501ad01a6398806880b7016c0c1c37305f1016e02d84af09ca060a1edc62d0f65080e272844504050dceaf5801886bb02dc6b58a611acd029670090971bf9016e05b8df28033111400c805b2a66111c1ae805b0f0602941b190e10502050445c8e711da22fec779436388ca130c9bd435d80b602942238ef509ce3bec6c6844506ba0a04a3482650d36093477994f32a0e0d8caef435d898653f2192c5712c1d029613b805b014a02ac05b84e501a61a6c126803901421e5445094b729e5029602d84e5014a0d741928e7c86bb09dc1ae93df0c5a46821aec44501da016c1ae909508be00e4050878d201a01647cf878310521e5445084c306e618246c9824d0d3653cca83956d0c9a1b9c8d4845086e737941268dc50d050d7622280ed00b6425401c80a10f2a228405b84e508be0bf40e2837285fb093417942958d664ee2074c1bd03c5016e07483db01d2016c778426d8c5a467a02dc05b08c2221a074c44b0986016c230803b045d016e222805b0031038699e951880b7016c77880e100b60c9478340e181c2016c074826d052a3e5c6df85850c12440409f88ae852b03a4070805b27be18b413b94bf1b1d09b602d8ef1088a03b42fe80e127be09dc0f3c62d290903a684b80e19e02016e225844301c203a417e8597240a1e3c42493f30bee09a43c6900d11ba1e543f38097016e107422293490ade0d740768f1b1cee138487281e704d248143ca88a10d0a1c9434186370c5a10743c6809726921c242b784c31156543c3c7884927e617dc414880d0fce3514326923f0d1e0a6414a87410e9217ac3b588df11ca14d41fa886708a20b04397805b044609b4400435d8886112c902878f109211149ff80ec85fb0c9478c40e98896110c90280e10f221e1c1ae40e18896110c070920504d257ea070c4ed04d2130c01c953b08be48143ca88a10d0618b49fe841d0f1a025c9a4856f064a010c3c7884927e617dc80688dd0fce02dc222852701da02d49ff8f271cfa32e407083dd05fa017c0c7818d247a351407480f489db2d441928d988393046c08c805f016a03840e444439dea110c22544eb8bfe053ca8b44438466110c273d0971b19110e261844501da09c422144b384e2025c261805911ba0a6ca2c879b0f424bcc39c878f214a40643f384ef01461a1438682bd28c61b5435144af816e383a256d5bb1829129e31685a48887534477d4431a40a3bd21edc0b71c1508be138953a816f1114218822f08860f6c06480b6845f10c4222809d045e0064a2f9575017a12860e18283007e09240fd90f70c8a0c0c8d78319055e405c8a4910a838306940e044998ae217e444d94008897111400c422f8862111411783da888f111407644438862111404e80192a2608ba218c09d05f3111417c442f817e35fa216c5ff01d910a6374844286bb0d7477a442585263622207cd8d018639c21edc445013a00621d1cd7d002637321bfd0ad1d510d6eacf90fe845f0114a2f80b7232208ba166c4e10e2102dea2f804509860d6c1448243017e517405b81c3232a43dc322863f23be0c0c18e831b063201c432c802f020603a435f85112292593c14882cd202219dc806845f108e422c2b340b7817e39dc05f8373008a0a24a2e824328be130c20e81c3232a43dc32291df06060c7418d831900e200bc08180e90d7e14448a4964f059a159c2fb8609263202dc6c38847245a35da1adc0ed09ca0d6c06c437388c211946c0435b89ca004c780804505065174272801328be130c96e8ed71e160dfc78d434b8c8e12349fe82490082017c21242f9803203b41ad834b016a0be4272919301ad0be66f9837307b617fc9f98847201a4a140b290110522130ca10884f1156543c04c8849203215d42b78829103e107402c887b2c2610a4124840f07da01041ed85ff27e6211c80684c32842213c455950f0132212480c85751052207c85290fd10a2107402c887b0746118436e93990c9e10b417c83c519f210bc3bc442d983e33e4ac4941c881f01647108c0308c21b74a0e93990c9e103a1edc5ff27e6211c80690110522130ca10884f1156543c04c8849203215d441490fd083a016443d8cd72c26392c60c8e1d1b3a118436e8eff07b64e62214cd61081706fc70743db8c9e33e417c43a39caa56a41e2437380b2026461c8e5f08c229840df952125ee39446b88849108e0a4440f9019201a20a413d81c3283a15bc6329399202e18b4322863f1c4e14d4218840b0d910d2e07694c107b601641a585ff2c26335c9f98847201a404414883731e02090c76b90cd21ee4414322906d0d3655621b9c5ff27e6211c80684c32842213c455950f0132212480c85751052207c20e805910f6335c23081bf0dba4e6432783a3049203246468372881f33e4ac443a388c2363c5e083a286e733e41b943a399f2090c1b9d58921990d2e1ed80b5081e0e8c1b98d3b0492016402288dd071a0a6c3cd87a1201a3f3497b92f3214a22ac423845f0e8248fc9f9864d0bee351431686810e4a070c87b91c30ed60d2c206934e8747103c06483a2881f) (ReplayFast.packedGroup 6 0x3b322aec0650aa2157422d865f16bd0886076822100b63f847638cb3095f3c4c6a591051ea90a361118013051a491c78d428d8026088c79280b5095e3f6c6a18f8100b63f542c08fa7008a131c6598f13051a11f41eb93a30cae15240e194508b0317fc13584c727e632cc4248f13070a0a147a7899d042112be7928223016a160422cc4bd09be11cc9e28ffb00d6116432a93a30352154c321833d867a15443b3871b095e0c422c0c05b01da3f842ff805b091253047fd8fad0acf18b4235c26b2909088e784822308d6035a2b0d1d30fce22ac553455f8c2e0a3c1ef83b91869145e02d8f2087731cec1dc876e88d7004c78d444b9f02119c6de43df88fa2f2454694190a82195c32a90d30ede1034208844a84473c9405a82230976016c84b83df08e60fee30b93df0a56492c31e864300d22f3c28b86c887bf39946f582712bf64212111c0db1e4a010c1ef956707f6088c06b43fb9ed23ecc72384c729a5088e792804307be12345c2865700563474ab38065088a01cc21580b504d615240a4855b1e260a3c5a68b6308d620e4463870324de1bfc1fd822316761b2c58c455b8a822e1432a8d1d21a62fbc20685510ed211043a6918887bf03b402d8fe11cca10b4138814f28d253443ca878f092e2284424934b267d0826138829b09aa2d84815901f11a6237493c94630d2608249fc805507be1f122abd2790aab1e8c27d454b89aa493229dc03708ce53da1f0c3e104bd14e62ca80290a0d14de02d8fb68a672ebc58a85db174d0fde23e83f7081511562a084548847347458841c1856207021a1c467084503ae1a180ea805b1614016450988fa1422283c6bf0a0d119600e846487bb1be41ee452989ba2b2a034c58900d1148608c85e483531bf40d442178962085a28fc58d0a950d8e26f83628443130c11040198396006228ec049277514562628cd88a2702645fb42e785ce1dca288c4d70c4d143e25d85288a134d045b245078d6e5872282c4c72ad51406239858689fb011459844fb81322aea276c2211fbe134c76144e79fba54f47e943ad9e260eb478744b381da3e0a257c6f90e3a1b24289850f0ad1119628a81098212153a22ec1791d163a62226c44d1d823e040b48f4e889b05e474a816d1d0d112e03283f708fe102a223c03700763582221cbc9081510de54385fd2a89102e90b928306650fde37e953887bb1b8c82943b38bfa36ea1d6c5fd0bf23de21d1c51908e24f121ced1051e910d8e0358b850aaa11720d1c5ff2b1d02b60d180ac86bb013419c434988be4bba17cc0a716010bc642887c3108e05d42fe8881036a3d141ff8f3a8593353c6a58cca84cf13247e096091e7908ce7e096251e7908b60ba946c844313142648ec6840718b421b41efa1623f920efc0391df106fe0538afc82f305d40bc4149a2ba48f2091cc0525a23b3a072c57310d102de178839c80bb00dc947843480b7006407295eb003203948c9805b00ba08cc78384c300b60174232844525aa03b202ec0e5024602dc00c851d1b32039400c919301ca048c22f80190092191c21f84a500b602dc20e81490f2a1e343c788a11092363c02e93f28293363c13890c9014636440a48bd68247048c00c919301c9048e467805b0986048c0df80b70f56016a0e4c27904e23bfa0dfc2030592028a091c05b024606fc050800109864d744238829089a14d405b8bc7178604fc072805b0032111407681411926362425d858b03dd06fe05b805b030709c46c74123816e016c26182031b1d039607284650306048c0df939c83070d8c072412380b602dc091818309ca0eb20dfc05b21da00cc0298465012e00640e584c3083a211c425900d1052077c3c383b3265d048e07281bf01ca016ca99945b046639ca072c0e50392016c8f282652a664a5c09f805908c202dc04b841d2a42211c133900d20224a1413c956905223bfc0918c451b11072602d8461016e130c5e9803b09ca08bc1d141839b2608cc78040e59b2602de07280b70032111413d849504820104a0e91090d3619141fb830281cb006405b9193003202dc02d9533283a191431f82870482010488491c3166a070ca6c82b105be32848bf86c90692039419982a32bbd02de0e481830032191c88d84a51656016c00c80b70f5a4f6c7944183888a03b411084c300b6006402082490392191c0c1878f10922caca1d8f068443016c25984c300b6072400c827101461e3c42484ef088a03b42ff822081eb03d432c422196560d2c73e41c9845a3c0411081c8845b0064124805b003201040e1887083930724116805b003202dc22280ed016a42240a68e771942109c785422d80b6130c27284610076004c1178e728393016c0e492971e020724110c4b300b5072611084611e02130c02d827101461e3c42484ef0bee08842308019016e111407685fd01461e543f3845f008239dc6508f1b00be07247f2422180b6130c1018f0122e2016a101c2712065060e8ff80a280b7060c02d805905f2111c00c80b70442080c116939d2c364bdc4238291201a20a4942939902ca14d42058d73232e182485a422d816e0884101805b00b20d740df82671c95088602d805905f2111c00c80b7088a01ccb0c83dd0482125411684611cc21824221879b214a1a6ca7995e5044218b4322868304ca46ba221c2f9088e016c02c9619016e)))) (q (q (ReplayFast.packedGroup 6 0x3aa47b385b7822a4ffa16ac26b0c720b54a4245b58b4a046c00980090ae2106c26294011092211c85285b529ba44142898e8f0a0a3a022dad401109242947e3857129ba16ce75084ed1ebd04262b681090ad516a620d85552355169602a8f171e46004c08d8e7b0ae23bac276c41b0aaa58ca22cc79b01650f9e3b783e70ecd061e2b5856d03e2143422c41098a1a0422004c4ed001201540c382088b43016c72d420980b63c520c3c4ed023600240098187098a09c401d805b270230543ca878d0bf21f9c455900d1a9a35241048ec489db13b470945998aaa2372276c2710ac2004c9c087950f1a1f9c455900d09da355c6aa82091d9113b62b0811b04e24e04004841b0026025c3c6879709d9158602a8f1689db15c4a5884ed1089002654980db0ac2046c26280550012397c2b89401108e16642898dfc8b33397ca0088470ae217e426f8481151a09b45c24595933a266cb0740098ac2046c02a80091e31164e20d80e08013025c26285f90ae23054004960e8ac301545498f168a2f145c289426d8c9a14d4136411389a6044a1fdc47307f5145629584bb0c2e01a45f3435d80ca1582089c03306b9015628a90970b2a044c023924b022612f428a94e30c5a02f402380550236544c16a94af29c611d42228073085615742c942d58bf217f47b38cef05aa3a6a28ac113248e14542cac11300aa046c02d8f1f01da4ffc42490a521fa17f41cf954900b63c3428c8d27027e34aa001c0030012038228bc8d30bb249e228ac0d901d6044e02a85150226061a253ca2914564d220c3c05b1c21044e06b80db0086492c06d85990b2a145402a811b098a00ac29a82191c6e13bc423884110ee389c42787e714e2137c68e8475016a152428b8113030e129caa7459981ae046c2b880550bf2036c23a802b170a14d4326940104da211a28bc02b0a920a4468e82bb043a49b4a65451580aa046c262805b0b32145407685fd185e3bda28ac0d701b6010c92580db08ea2e1432684df023601542cc85a10a2a1e3c28b451584e202d4262884927fe13bc7b385f700720f7c147899d0a29168613884c50bf253446178ee08b33015402d827101b6046c262859501da534484b8f1e8b2b559c06d4593972e440c19a43fb89760fea10cc5fd04310ece2fc83b28b034e8c40c90008aa328acb074517a40a3bea232c6792c4e475a203c76f080e1db20fec153204e07f222cc62502110cf626f93a3170a15442a98623067a07c2170d45d08ba064c58141d3826600ba075c04715ea116202ac0eb2982046c02a80eb1b2e12249238ffb0c5a3c8cab0857109a23be400bc225006a005c0e9426d89a2210442185df1e564912107c66f041e19e20e9c683251a555444e40eb81b6015608d84650b0202f48d9848d278a3fec31e95130086491c2ae85931cf6134c2b880650c7a010c2468055240e572437d865f23a248f40758f650a2e09ac14d851307ea3322075c5fb02ea2c5419a886d07e60fac45e8baf2c462e2202ac4d3091a010c03281d30a6a1bf42a4855316be45741e680551eca09ac13640558bf605d4a0b8b15066a2eb45c1805500ae2dc446486f101d60b8440045939f1235647d78ec902ea474413584d3053651b41fa851723ad160623285810235163e132826f14ca3c3a2c0c48d0b0202f473d93c50a32164c25981750b1e21b40068f0f235a44147a845938a320164775858fa4b204fc0a893830be516069238f228ab7156c32b814884db0a6c021848d16be087415d8ab30fc61f8400780010f8e210c0f0826d0d25119624684650c8e306a232d09708c9074e9ba81d3012911962328f228ac315240a445178e9a1db2232c51700861234039842b023611942378b4d051e035c545805f0ac20f5c68e802b0cae15242ad81488ac3158478e44658a2e20e4463846501ae046c54584df0b0217dc2fd83df1c6a4324787458195160f5c32b80651a3a010c0158549029212342ad828f16c616fc5aa44658b023c72014c02908c9160608d85619c2615c404b81df15464f5219acbad263e1c0c9378ba9066a41445c1451784d609c472142e5ab2214ea146c27110f9088e3ca878d0fce22ac80682088427482487b41e7909e1584423411b9e12145c0f3828d04463c9408d8e9d01b233c42408581067618b47fd8f810c72084c7b4411b9e4a145c0f3828d0446036405a924705ca131c2c7829b0236517c1248f130b0e4514326954c8237160401f80b51a2e344c30b85830236474c12787250ede49a43b3458f80ca3aac2c182491fca53cc8ef90f685cb491c2c08e7f1e3600f631c803d0442537417082e50f99046e30b848116be541cab6958b0236046432b93870ece0f9c19945838c2e067425483de8b0309941378a651e25145e28b8f2483cf0a3406c81e71ddd08861358aaa83cf3c94111828d0442079c2c085830492131c2c3864d0b1e50ec6ad8ecd29e6494c3168f5b067609bc1c2458f909e22ac73f8589853648fa2c3c4810ced160e7d38fb3098e106c2828cb30e85160613585810bfe356c7ed8aab1d99160613593f3290a212442788470c7242943f388ab1d8234f4553868483cf3c94111828d044211cc7fd862d097a4f240f38cf11d3a0b547b441e7897a11cc7fd93c903ce0994135826f0be63ecc7558f1302aa352c79c41e78c5a079c2ff8d5b0676) (q (ReplayFast.packedGroup 6 0x3dc48548280810f15c477f805b1c9a559c71d828f04ea1652041c57d2ad1015677f8fc51c9e3dbc2b881c90bf607f200bc1c90ae217e40fe4009810e002402a811b01060bc45ed80d90436005c04993ff109217f4262819d0c2e15bc5148a2b0ff9024e076815b00b6096c25f86170e7a19541eb401781060154043821b0236002417880d917b60cac00b85fd27fe21243d8805b012604fc78a806b014e01140e1802f01ba48ac76b40a78382185c0538b5a812712fc2fe805b04b6185c0be8a2915ae095c26f912d0ade154200bcecf0afa026c7ba826f01da01ac00b80450506070c017899d0206024cab440179d9e15f47ba826f1b6a03b42628f610c2e005c316847d08ca2e7433c417d8c2e05f2195c21b05e2020c043800900aa046c06c8d9302ae162c02d825b097e43fc19a93ff109e1f9c1958fa101be3f2a19ac4bf0b16016c12d80ed0657137c896945485e3020c06d42558ba629b2041c083017a0954004808328be12fc10d811b010e01541958193089a0cd49ff929d10a21f0c2fe82f122423ada19acf7504de0a0c581432b8012020caba82548107095410d811b010e0154195826301060cd470784c509de21243c782712112028a19ac05b04b602d4213425b9a3a34ba041c25b1bfa020c718432b8436046c0438055098a098c27788490f1e383c77382811e15096e26284ef108e403460a80011dce485473b425584aa02f412a821b010e002402a811b098a016c1a3825b065617f49ff8849108e1e3c42083351cb6388426f88770a6a2a3219acc2f26763cc2195c0b5098a03b419584df0bee0f7a12dc34706de0cd4262859706ba266c4ce834d0bfa4ffc4248847214a12b46148c251c7e1654a42868524ce096a1a6c4c506990d761a380b500b61314ade834d0bfa30542af8e5a869b162c1b290dd02b20cac39d85f7298a129405c91e6868f131413184ef065621243c78e0f050230bc7cc432b9c6230bc7b042638bfa3b9a12ac0d7007e0024a30821b00b6002406b808700aa070412a8193089a2c0c0538a6d0152095e0768fcb02863d2212ac21b01ae002402a803f28ba162c0ab8255004202d412b914703320cac1f983eb07de4b3413180e722521cdc3b44257807e51742c584bf2a06095c18884e302ae02a219ac26b04e238fa12dc57916b1086e043856083eb00dc557413388fa07d2043c0872b9d04261958cad220e5692043c133010e2a4c00480b50236004c10d81090bfa0924a2f84bf0c2e09b424a8c9728aa05f40c980a7162a2d6c0b6826f1d090426a2f8c4b04da042210dc133010e2a4c00480b50236004c02a821b0bfa016c30b8495066a2eb445f87ed1cf202a42c180a704b62d6c5c1826b04de521a10dc41b1d1e537446888990a32556c30b821a8267046c0048013010e2a4c02a8132830f05e405741338c2e12fc09981870bfa05d458a95730325061ea2f80ed08fe061a099c617016a00fc25f84c5068e17f40ba93ff2c322c54423804b032640342c5815728ba52b40598bf10b821b8c2928291228e0954ad2802f0266418a1a3c0b501da02a40ab80a7032605e47678b030afa09ac13785830b650be602d8dfe85ef016c6ca4087810e573a170c27104460282043c00900aa021c08d426d892a092431f8678849f09245af40878026021c549945f092a061e12494f3192e18fc084d4550941021e0098a93007e163c04380a9014e0b82054d1b300ca12fc01f84950c2e02a49b7956d0cbe192c127823d2832572435c867b0c4a463c254835d02060da4a81834d23cd02a624a861705ee570c0be4087807e125430b80a92ada04240ab8087281a09b2043d62b0c961ae43628625030e021c08c8a5a821312fc01f84950c2e023c0428cad26c204241a3802902fa463c314866e85ab55ec943426d82ae064c22e82f883eb05f431f91e8822b18b49014083822a4fca004c055023600242d2808304da3dfc9ff8847201a21243d8805b1fa6436c0fa8045038658cc75f806b005e037416a826f1f9a44147a6816d2ab648ac4b0813f01720d6a16ad3ff108e0a0c42787e7133a5214411862d1e9a4334882821d27da3f320facf7f27fe211c42787e71f4a09ac0fa8de3044a4fb47e69105050a3d344ce899b2a5d07d67bf85b703e909b604185a500aa002408d82d506c6500442380d904da016c26280ed19663f2c8828f4902da42f21b1c0bd00b613141b180ed1d760e766598d4b073a3f2a1b1d40110921ec426288c301ba170c74a8cb31d6e441422693eb1d0d0b5608d85a5010601540049401108e0b54289826d8ae217e4253847d06c609b49d1451380b613140768fa1196609ac7e585710bf20a142ca42d5a802212485288470ae217e426285131d4609ac1e48595050a3ada041c5a50236002400982d50b7e573c022841b00b609240418e9b1d8a4ffc5af88472ab63a342e8d0cd21ee44148ef40838492011414181c3219a43dc32285d116be03e48588083220a064c0bc8b0315f20ae458645d180b616dc7c245c5806e14ec23387472821170e2b884c52802144c42345bf8b4a046c004801308361314a0088470b8617142df91050a0a39b22e2c41b1cde16d62b885b48b875004423900d1092429426285c3196658cc73a45c38ae2144c7e38e928b7f15c428945b5a8022c7442342d58b6a004c2d2811b05aa) (ReplayFast.packedGroup 6 0x50ac7fd93c51792188c19791d0874754fc0d184c709de212487e83a30b550db60f68047097a165c1b683c6885f10bc6d98d4b1b450db60f68397097a1b1c238836d27890e5e26381a309de212487e8d911b364fa46c541ed872e07b428984ac8a9b012c9a145138a260a1c323824322724f2a289c4c71b1a00e42758d8a895b366c0018d8a872f357c1cb8d631a9635921cbcd5f072e35cc2638d652876211c80693cb244a0f3e025921a872f026407080112c3235920f6cd61219236420bfc0e303da02fc07181ed02fe13940e28471274614d45c294b5079e059403093f3108e3bbc4208396879f19342ee900105220b2c91f88ab109e4fcc2fb840683db05fc26384e50d8e0f7c1e784ad05160f642f9813f0a2617fca1d884921fa11c49e2851903d9144e02384bd189611c49e285191a4e115474e44ad87be12b402384bd0b2e0f1a271d0bd02d6112a256c6c702fe0f7c1e78047097a492409f8471278a0db428c8d271cfd0f3e1ef817f09ca1b1c27183d908e64f1428c84bd008e131c256828b0be604fc693804d0a265834a1d8cd5108e30841e74513851617cc09f8d271ddd138e23993c50a323fec31684bd008e131c2cb9249027e349c0b0836d1e263bbc396943b0103020434044ad89ba0cbc5e491ba89331294238943e82ff05fc05f83a789ca071407642c98a3216c20bfc6c70932131c076943b1092429487e805b085a13940bf8dff073e3ae41ec83a71d1105fe26380ed2876211c8068849214a43f402d842d009a583425380af26fe059414884ad097a011c1cf82c91e8e349413f809102fd0b26076805b0b2e139414583d905920f3a256ce231cca16448c983ed1c820f2472b4499898e00cc27580ec869317e4262878d0f1e210442483490b010e5e26285f9072d11962a286110ac5115604884dd166d0db62c884dd1792496a071cd9306da02fc0718ee6889715dc26393f32c1e21244238421083e43f48c285ad20961cac22a40e38d8e0db4071844a88bb059422e44558e4e201a225c44b2c1a3b5a225c4c700b6165c75d8e87217a059422e844c81c702fc0714415898e50eca0080ed24c63e02071c4c70b2e016c88280e303960f1402684152876586442490a5079234847e582a91e25105626383c5009a165c0768f7507922264450900d109e02bc9ce94010d36059420a844a878b3a54b008eb681c7441426380e309320a44232827f078a3d840768ce7008a070c121910d095a571c80b81f7095619145a786c908fa556432d8454878b0a4402d84c7287621248528f1519423c2c1e2862d1dea12b613f80450386442ca138131005e01b411a90cc88cb1264148804d098e0d6c2328f61287658644238fa7201a16448498165026e008c9304499809a12b2071c05b1d46317474a8ebb1d6e0114144943b02a21cb44248499214a3b041e281c30c5a509c8ca8235030a038c07c854c895b131c97b937f08be1e8480688ab108e48fca1d94010c9a03b4a158f80894f15c4ac142a9a4c201b4037847d0d361054308903703160aa43b7446580b63e821b6c36d1c1d117634d841486db0db422e84651bae370c01c93fa88cb117423244158c221ef4115847d0a8a4634ad085630b1a1054a12876e88cb00cc86484c709d63dd222ec36d08ba370c01c84651b0213242758db488cb13940e28db488bb0db401984c709d600cc7b0827725ea1e3c8f790ca88330594912436d9c1e0db46c984190bfe42a496944199b6a00cc9fd8f7486db13941b683fb838a034a1b6ce3106da0f7e27280d286db131c0e182870b2e56fc153908d22160d6476791850f1a321c6c94363a9ba429c93c435d9f8e0a6c45187e922890d3639682d58c720b521a3c41d0ae2166219ac05b1cc50cae26e832e84af198c33490d1093e538a119d2711f7907f681193dd1039070602d8fd28267016c73c411b994e328c17040eb80b62dfc77b40d980b63902054c4c9098a380a049c05b24e23c0a046c4c9241d005e1f3808c8013036400b80a90012024c02d80eb1e05036600b80a90012046c06c8f0500b6011c9259097294e3abc076935b295503660048f07001239cc054801702360024049813301b20264054801708e24f147fd811b0ae2002421b80470aba1542099c05b1d5e03b40f48eff220a08cc79e845f2c264f14006836c821315f4b0740a980123c0400980d90026046c0048017038207f47828ee30d8e3c1c73986170bfa05d40548193162902a62c184bf0c2e11fc0ab80a9021204ca0e0c00902360704782825700263dac2fc84c52876213c42388ab108211f41eb92990b01095e08d8009002e3c1412b8eff06560cd47569619002216d219ac41b066a14148828e82866b106c2da432b8bf215c47b58e9105e3106c10d42578e5a095c74881510931095e2fc857104ae4fa487e963e84af02647b5841b2c1d07a62b893e92b0621aa0e0c1c10012046c7b78fb91f7e004c7588175013215c40f4928484370264b0741fd82fa3c1200bc0db0126005c00486c701ae05f420c804308fe4e8c2a48b851a3a017c2ad4003829e17f426280032a2d0706004817d80b63c0a053c86b2a69024e0048f04802f002408d8a93002e3c1406d8eff212e392c7b582810f1e21249ff40878df6116a02ac6c707f5005e02a8437002e392c06d8e51086e021a00bceff002e))) (q (ReplayFast.packedGroup 6 0xbdc22f827f085613745e4869b0c220aa42a28879045615ac02281c3048607dc1a79216810317fc39690ad010207ac6c641a981c6020c0d484e50686034a0d4c14b01c6020c02a81a9052636cc6b48d7f00760a9e26484ea852743246b0421b90f215142a641a9aa560a9c6b28db301da054ca8881890525052e04180e300aa06a420d814b1b5637c404d857d0766583a0a5c14b017e54fc0d1841b059e086c1a2c5051aed0b3e10d8d788297139406982a702960b3c1a1d52b1b750b3ea9582939aca03b46de8349264906a604180e300aa06a4149846108be09fc05f814b0856139430882cf1b7636ac6c284c709ce0b560b484dd0a8a21e4a1580250096193428a80ae859f118420d84c7085e1cb416a8ecf1aee369c1a1943a852702fc149414b8296376c6dd81431b55052e0a582cf1b650a4e02d841b0c220a4c6f48d85098e4e741a1c4dd0a8a0d0c423429380b6106c263939d0526211c6d38d7709ba15141a1d343009649820d4c0e30106015427281a901a60154071808308c2117c215841b09ca12b49a08db90a0a139a0d4cbd3035235c219ec4c725710b9613a924285ab106c2bb957d113221ac79f868083eb106c21241a988362f4c1498d62832f069416a40838106038e27295cf00a9020e04180bf00aa020c071952b01da065c12190871c72131423e95e90a75065e8438467215a38aa071c0832a56020c076806b05c9020e02a80e303ea0cf40cb8083035239fc0f583428353020c73f81a91ce1020e13f846708363a741a2804528ba3b3c04d8082868b119c1bf433d832e038c0fa8509026507d602a846717a607d402a81971c0637d41a1862d00b637fc31c91811bed065e0cb805483eb01548438467098e42b49ce884b0f0e065c6fb805b1bfe14ec316803708ce09ec8f59260832f131c233939d109e22aca878847201a42b402681f50ab2539497b909301de0d1414f829d2025038e07180bf032d04169498104835318e41a14197832e038c02a81a909c600dc233833d1cfe090cac894fe89c7131c19e82890486016c29d862d227256ba19ec46706790dfe8568e8e867b42b473842e5a4c203b20d4c055032e132404c803708ce106c9ce9569264e14eca728849109e167485288ab0d0a543c5414197832e038c02a81a91d9a119c74d83430c5a42b45928ea8835301540cb80e3098e013423385c5215a0cf20cbc05501c6131c0cb824305c9065e233837f00b6171c2638467009a140c7b381971a1e342c97b853b0ab211f42a2829f053a2a0c088810f15e209fc5a44197898e016c76285c51f55038e02a8197074e421c19a84c7006e119c20d805b185a30c46ff80e32739065e02a84c7032e119c01b94f70c5a46020cbc055032e421c23384e5215a0714715419780aa421c263803708ce106c856939d1c8a37dc6098c1701c753dc993884901322a0c85287fd0b3a1a1202ac1970352016c6e78dcd01c601546e941a9832e3c04278924709e2138c0cb80e300b63f0425e84e50d8e11cc7fd93c5170a4e8c31e865b0352002402d8fc109be0cba278c19702fa157ca70855f09c6065c02d855d1c9a13c47c844e389c6491c2af44e38abe065c02d84e31d5e37e4a708e9f00b63abc13b92b30c5a49ca271c50f0abe065c026805b00aa138c7e1450f8abe065c02d850f198a3aba287c1970abe57ac02d856100b61b1c2a8850f1f21154602d86c716461e348068b7d0522160c68d85508b071b1c2874561998a39322afc19701c63c1a2a1d619000231820cbc543032e364a2a1c19705ee065c07180551b310bee1ec8d5e832f065c05f82fa88530c1c298842885f7065c07182fb0412491c28942fb832e038c36382fa89d344147e642fb89d23c6473b804d0a860bec2af8ee685f7055c2c582fb097e13742a2860919ea4c8c872926b24c9150e0268509089a064c2a1855fac323c6a2a1cecf1f024a7c34d89608a2b1e8480688ab108e1a3c34993f30e820a442fb902f04b913a6023924b1cfa013402384bd09d258649258cb908aa3c9a274c04724963bb21efc52b097646ec274862a83a70504870419783a60f7c27281c51dcd008e9308023032d092e304942883a7038c36383df03a6157c244852b0d36145430b85630ada150c08e831b049657922afc4e500b607147c241d387be038c0e9855d8d8e137c68e8501262e11cc9d192730a82190c894455b91723d9a0e9c55b09ca0714a5a855d009201ac15395110386074cb27455d898e00cc7b3909504ee4bd422f90cb0f2a1e3c5c287251156212432693f30d1e17dc3a08ace8ab713940e28e368aa314ac25d92410a3f4f7c2448643087a007400f921320c61c64315451380b63c7a011c02309e5143e26e8473179211cc25d84dd0a1e0cbc21e9391003a147c8c444f184ee57e495944e3ac3203b21b6d0dd09e60a94080433d9f6658647b340878dfa021a080c101033108660bc8be083db0864735417f828a138a071c0e302fa05fc0718f0082ff038c0f6817e8103020427841ed9a3a1b1c2398b8515f612f47fd93c50c86196c19e414b82a2052c767417f8812038e0bf82f702fe038c0f680bf06d912b60e28ece87b307146b2436d81c605fc1b681ec8747165c45b436d89ca07146c541ed83da13941b6828b07b217cc09f83a2878f012c9e543a387461b1c26e84bd08e2) (q (ReplayFast.packedGroup 6 0x364a02ac00100aa026c04e8b068137041c041805b1ada03b40cc808300b6026c6f4800100aa17f46f58585294e06748c3845f1bb218b406f41998106016c04d8de9008e000402a94611bb209bc0e69484813710b402d8083098e2fa427781a91092211c6ec87b1220a36dc6d38145013505fe4278847115605aa083c10703e905ae80685168137131c04d9483089605ac8be410788e22e1468e84df0106000402a82b109ca52d40bf8bbb1ae6131c004865b020e35c425d850116e64e4418885312251041e5c2864d280217e4427884711562104083923e8213087487b40e384de08a206fc26f27c9020e0cc81f5041a020c0008208815f011414181c301c5020e05783d70106000402a82b109ca002432d8b2c815f0f5c32a847d041a020c05793a30a6a193400084c701be098c000805b04b613bc424884f108e42943e387e715fe2104148900102ca178c2ef86f30afa15ec2bc810928aa3b3a084c59700020154084826b044a42ec342868328862d62084c05b0002096ca2a8f3081bf000478d40af88fa0f5c326820d010600042638055045e037c7b08f7f04d6089405784150212211c14888410b01037e9d18535000201542fe93ff109e211c3f3884110ee2bfc14885811f4a3d3406f84e8845f000426380551fb634f46a08f811f4e02bc659826b044a0e140848f4f0532026c0a2844a841b020c9238489298205fc9e285191ff618b402d84e50966083421685fd1fc10836263805b000201542778849214a08341178fc71a4e04fc2f982851e1908be02d800100aa11ac7d5420d80b6000402a846b1f5905fe2448ffb0002015415884e507ae196c004408381060662071c0e3005d020e106817f00020154117847d010639da117c04702fe11cc25e843f0c7a13745e4843d016a0cac8e842299966054487c420da4c605fe0bf81f580020154158840883470cbc1ef417f8346016c70884e10002015402d84e502fe161425f84b3016a07d469782291f4209ac896832f210208e49208fcb0e4a037ca96868483eb491c0bfc00100b607d47e984c70002015402d8d2d1a521394259842d19663f2c8828f49013605fa0fac4e1008e12f424494c11ff618b4000805500b602d419791bb1a9e3414216846a8353000402a8ca509dd068e04e819980022c1c02a4109a1d64fca083c2910b01038ea2e8102815f17e42ff8f80811b17fc2fe8ecc800313941c08000810721e4a15804b0c9a407c9278588810315bc0ce400181060204071814b0001020e040808d000216140ce400181020234882810701020234071828b0106106c0d180990002117c0578dbb1b5606a40cc81091be106a602d8de9098e0b52057c0830002117c08381a30132016c263841b01c206a428285ff2876369c6d6960f109e211c43c84dd285615142b788ab201a012c32680af24621a3a0d4c0830002041c0d180990836038422f86c701c6131c21580ed1d9e36f443c821100961e6c22e80ae8003041c0d18081011a038c1458083098e4e748568847201a06a46dd8dc91b5605a4960936900020a44a7b835b2c9e18b41d493b08353020c0fa41a38106106c6bc83451b09041e083808c83330ecc0d18df0810713941c08082826f0994342408d8332139402d808d0562004c0d48d6d1abe359409b820d24f21e8480688ab108e234c9ff8741049635ca106c16502ea22ec6b94137833206a4272808d0562004c6af8d6500b635b42638d712876170c42788471ae622ac80684dd0b12407c326804b238a04da0d4c4e5011a0ac4009805b0332131c20d8097007609c411793d5182a117c3ca878d0fce22ac80693492a1e15bc0d4829b044649e415e81a7179906a62638d831af217f46c3852922ea50aa046c4e501c602341fd80ec8333131c272808316420ac4009828d1be5041e05f80e280cf0834033408d8102038c046810702971cec209869b0c2e0f9c8eb4107811a038c0418055020e35c46b981a30ae2052c1788d5e829713941ec410780aa020c046841b0076052c0838199035237c41d98c932a2d06a6083803b09d506666dd8dbd034615c4167414b89ca015404180e3011a071404b841b1b7636f40d18324811b0204071808d028f1824af9408d89ba0204071808300aa1b1c0a3845f10f22f2400d802500de02346b88b7f1b920a1ca6c944708150236272845f268250ac3268879009600942a284dd0296111c9128165011a0bec26380af04fa1452046c3a3264a02343c78d79109258520a5c4e50296359417d96131ac5052e20d803b02461e340a582a70689052eabe8ece828f366409bc4471ac20cf46c54107899213146c3408181060bdc36380e30102051c0a580bf097e055c2c5827f2492007400d801f026e47b4a13850917720664aeb8331020e11f422d8655210215a20a5c4e500aa020c071814b2a56034a0a5cd651b662f4c5bf827908be36bc9c082430f2a2284179414780aa020c0718081028e016c0a581a91b29052e05f819302963b3c6d68d7702f217f430b869b1629052e6c5841b0136052c6cd41a9810214240a3c4e5028e034a0a5c57d0bfa583a0a3c0e3010601540a580ab0836139417d952b012e36cc7678dbd098e15f48f881468297038c93183a68103020c6cc8083072e1b1c02a808301c6052c0d48d8b010236420f5d00d244a0f3c43c40818102) (ReplayFast.packedGroup 6 0x2a404d8125032e06640a3841b099202640d484ef2c1e2124852881f012a18e494394dd0d0216747e440959f66352c04a41a989ca17fc0d441478136051c09241978992000c7d38d3d1f7a3e0413581471fb6079ca1d4147852e0002092c0190152026c78981250332051c26484e5032e4fcca1d81a9886e356c1108fb2828f0064054809b024a3c4c0a38199099213bc0cbc84f0fce212485282e506f63e5a0a3c09b097e006405481250002051c01f81a90bee12fc000803f0b1652b40ab945d0a3217041328725032e3e5c68991d2835317dc000819909020194043841b1e26132404c80b5035218e40d282e5251a22742b7882101224a1c28c80690ac6040c2a0912a83533e5c79c826f07fe0a6c1b341999ee633c41108f68828f006404d80a9024a016c7d68d5104423f0a092cf13099202ac0018d431a7a3ef47c081db01c60ffc02d8fdb1faa0a6c19d946d0c5a1134059d5c328a902a600080c9013713940928a930002139409284530032381c0a38199000202a404d8bf902aa0be204dc0a90002010402d809b1bfd02a60d4828700b605d404c85fd000202a420d93f32c1e0384b0c88470afa012c80680b3052212540db808702a906de19a93671c4506a60009619009600ac7f241998002139409284531be604940a380990836038470a80190296049470381470bfa4fcc42490a51c120b9470641558082093c15882df0386536491d82a3090d051e00c8e16824b000c707409b8056093a04ad1051e71024e0018208807b4ffc42887c3109e1f9c2fe800108fe019400183ff27da087404a810d036e05d473b40198002139400c81250136106c0099271007a024c0a3815501da016c0718eb90a0a441474440e38bfe038a0aac00124e203b402d84c91a9632cc938815524e23c320a3c00124e2144a049c0930001037e31c846a81370004001927101da037c0a3805b1cb602f404d4155a20a3b6204dc05b00063aec04d839c828f000493880030a6d049600080c90079037e00181c08137000c26184c91d7500f602d800124e2384200cc019013600f406f84e50026041e00080fda8be00fc141945d0941037e000927100b600f4a2f8001000603b407e8fb701be02f475d40df8006016c6948001020e0cec326862d058900f6000803f28c2000427280df002649c402d8001007e1614076800b0c1205f473c803d0536016c26384bf1f3634041ff8aa928da1a140b487251e66042e0ab85c081bf000493880de820f131c14d8589115a22ac3f487a3109e0af455e927881bf016c26384bf000200fc00180ed00163f2c7db8d2907fe02f475d829b155251b434281690e4a3d240ab913a813700640009271013503661378e0c8137000c272805b1526396a030c6810f1210e200cc14701060004064801900b6000461980b50c121254120941d04f6070c01586450c7e07c48d781f3202d006600080c90032018406c82752ade5542048c52d2b29018600185a080570904020941d04f608fa00cce3d0032395a001c001212e000a005c3011f2209bc7cd400380b6002c78f805b0016000c01584c70002030c07694d104e205f2015c00b0006557400040038016144c001800b01d9000e02d80030bfe002c01580611d5e12f402d80012a26446c2b38ea480c317fc9f98849214a43f41cf84c711aa12f402d80012a26446c316948504ca17cc0308155034a3e6a030c26704d63cca015c3730007002c015806100b617fc9f988470006129c790400380b63b1c0018dfe805700ac030c0c9000100ae005802a80ab36748e1909c8057131c2ff84ef10921e3c02d9193005637fc97a8ea48057464c02d8ef71a96131c2ff84ef108e403442490a5005600e4275402b80b602d400080431866388c1e48e5700560a4415182a526d24dfc0b2804b021500ae02d836504fa30cc05a80010086024412f400b8056020c272800b0136035a005c001019200ac05a847500ca1394005921901be09ec02a400b80c2002c000847500ca093486a80df0c5a488477d40618016000406480830056019423a8e6b1c6e38040f68e4502ea4ffcb0c88470022403441193691c4e0a44030824d21a9018673593ff10a21f0c000810d01be06cc316813f290a099413a8c451cb1002e00080c90056020c05a806508ea1394005921901be041c8648061075a0a1c02a40618002037c05a8060820f0004041847500ca00ac06484e50016486406f80b52b660186083826500ab090423a8065010e010c0e1910923be2cd409284990c91002e041800b00aa000423a8065049a435406f862d190a0184a4240558006015413b8efc8017020c01581990015049623a8065010e06a2005c00100ca11d412680c921aa38e4ad98df51c56037c2b894010c5a211ca42900d0016099409283a526fd06a68fe825d054a48ec16390d4833317fc000806508ea093486a80df0c5a5214132869b000211d4032824d21aa02d404380430122161c08c865702920a941f082dc820f00040328475290a18b48cd93fd01be127c28c90d508ae0b4416c8b5481bf019423a91b080ab51a43c788490bfe13bc24b80548057000427280c3010600aa04dc009000211d49e28ffb00ca095c32d90d50aa65722015c009000211d45c2802b00ca198c32d94e6810749c400040558002010ca34814f268d000600080550106))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e0b29444855304d461342a78c32569a149c60b207d0a366da8b571ec1077e5ab8f62800300040ef42878002549a142c00111c10a06000901484cf000466742638002333212dc0011e1d095e0008c6a849f00046b7424d800238d2125c0011c490906000846c847f00042344233800211ba117c0011f7108a60008fc484430004733420d80023f8a105c0011cd108260008f8a83eb00046f741f3800237820f7c0011fa107b60008fd883cf00047be41db80023af20e6c0011e2d07060008cae836f000479241a980023c8a0d2c0011b2d06660008e12832f0004658417f80023baa0bec0011955052e0008f04828f000476d413380023cd2097c0011eb104960008f56823300046d4410b80023d42083c0011e39040e0008de681fb00047d440fb80023efa076c0011bd903ae0008fa281c700047d840e180023e4a06fc0011b8d02d60008f648167000477c40a98002390a04dc0011cb9024e0008e4e810f000473d408380023a6202dc0011d9500fe0008ea680330004764400b8002319a001c1930ede05648a3400189ca002c04e800300020ac454940018016000c00084e508a6006404e803f0266018c06b403f8016000c00c803f16fe02ca01fc00b00060064000807316fe103a001c0190016000c0008083007e0494043809324e23c6c2fe805a810f04940008003012649c4043878f10924ffc78d40878016020c001843080b7000c02d825b016a4fcc424878f05024cec00180011e16109c76b40838032000c000803f01863c0201fc0031ced006600580190156027415883728033002c055809d09ca035c000803f0032018e0328481010e0104127824104f65074884815523bd00fe005806316fe00fc7784063800200fc00c800b00063dac7c792f50f1e21249ff8232807f002c01f8b7f0136000400c800b007e01945e9845f010e0b7c041806327021e5445082fd0001018e5e9845f04f20004126803b099202ac27580a9274a17f4a8b855b1de6018c76840a9899213ac789814b1f65026e005803f16fe3b82031c7db09e64374151837d17722b8201fc0010032002c01f80630902026c06f80a90001037e0018fa70bfa150a04dc09b00021204054c24d2bd2488204dc0031ec1025641c831480c7002c00182771de900fe0009271003305f400c800b01262f4c22f8001007b0904020827b283a4424322863f04821a6ca8395e51fea018c07d81ee8033002c02d800300323e445bf8fb68033002c0758001049a016c0018fa1212a29d4910400b8002026c05a800b007e006400084e50126114c09940198016006404d803d012a000405a80a90b6e037c01fc03f049e120403280870492230c86690f70ba2477c0819207151a48f425583612281037e02d8fe101c612ba054c4c90002092401f80ed0902093c777817f09de17dc08c88c30ba2296a046c4bf021500f600580190152026c01e808d0836025426484e5000210dc2778847049200fc06f84a7032e556c12785d11e81037e000805b049200fc7e48fc31a96093c2e88f42812b026c054800b0156041a046c0a9028d00f604c80ab0016006405480010136000c7b98f6b0836038407e8f708017006404d800b007a02540978199011a4ffc4248847214a000427284530836000ca6e955b1d52082c0718376811b006404d84e50002002c01e8095025e0664229808d0006037c1df4199825e06a40cc84c5000202f40018ebf078a441422690bd1d0d04be00080bd1cdd025601e800b003202a42728001013610dc0598095028e106c22986391d661414a428e83220a069204ac001017a3a4201ec019013602a40058095025e12fc2728001007e000c01e841b036e4ffc4248847214a556ca6e820b0b16055ca2e826507aa1a120dbc00109ca006404d80a900160254097803d08a639fa01ec001033202f402d8001007e000c75d9461007a3ada0d4c003000202f475141998006000405e8ec0825f006404d80a9001602540598001013600fc054830109ca0064001812f028e18e4aa7414780063c02059c003000213941e084531d3d0256000803f000602f47488e951d1e3a7420d830111a218e4a6e85191132556c7678b532959002e054809b012a002c05981470b6e051c9ff88472c320044253955b220a3d020a3c099028e1324001817f0b864fcc0cc8f7e828f000c7b585931ee102ce0058001052e026a005c0950152026c0a3800b016613242fe84ef1092429442385b7094e3bfc1728f948167132404c80b302fe170c9f9819983523d9a059c41b1eba3dc431c81a50ae24a32005c0a90992066404a85fd09de211c42490a50002002c2408065010e026c0a3841b007e16dcaad8eff05ca3cbca2e8265290a18b40594199813602a404a8147099206640db8f5d02fe4fca0dbc63907d1066604d80a9012a051c26481991dc206a604c83630b9a4a420ccc0a91dc5002e0548095099203b42fe84ef0016065e42380ed00b613240bf84a71f81002e00080a901da025426485fd09de016c04d8147007e002c076805b0bfa13240bf94850c723e420a3c4c90006076c0a381970bfa13bc42384c9000605fc2538fba832f000c7b58ce11efe0b0c7ba41478126132409285fd2c3213bc00880030002211c2fe848100ca021c264817f290a556c31680b31e7504960018ee68217162c08540958032) (q (ReplayFast.packedGroup 6 0x244894411b806200ec08f8615096e046c16f8c911dc63c0c90880591da6061c13b81c91de213cca62832527b5061e2c58c91096e4e048fb87951e12228411e84d9071214b41ab411f8062044c08dc03b078e046a089c03b083602647838ee31e0613540a79211264a3b4c3c6900d0ff2404414893fb1dfe367477890910c7209dc2ce92b08063044c0c38031212e0fc425a811f05be3c247718f07192213649388f03022e581c769411f8062047c0c340319e0200c47734187839a044c0db909724e2052c142810711ba1e6c3c793388227044c0bf818702260734b1990970f3606a43c7827128d1061e0a581138b8e035408981870062047c06a41879dce047e102930282273b8c78083f1212e14646ae8f06820309ec0e195b506d6147206ac1d3023e0ce417084d501aa3b4c7848ee3022605d48e08f07027e053430a84b70b16170439d8efe81ab035408f833905c213540c381011da23b3c0bc811323823b74b0b8ed7151e4cacace4101830e0b8406a8339009a135408090ed119a1e343c78291201a485463e8c811dc20b5c13d904108be12ac252861b275104060c382e101aa074c19c803309aa02ac132827905ca1e6c3c7809f027e1b1c17d82a507c23b8477293db06ca04021f0c33901aa099413c82e1006613540c382e50f361e3c04f81d30d8e0bec152813f0156044c1f0836506563bec9ed8101896204e4080813a87c304fc7798c992a86185425b858b2c2e16f4785852d0a4a2a3c89496291e190bee09f8c451de63b9464c95430386410430a82fb0cf642040f242e5809a419c849921505220594172418785c2035408f84d501563b7c7778efd030e09e47898d9d06560a4479395b720cd061e17080d51dfa09ec19c84d5119a0a4482084ab094a220a06ac11f06720b8426a81cb07c2061c76f8cbd19762c8c13b88cd0f2a1e3414888a1201a123c34e909302ca0e9416e861b002e1c94343862d0c72167c06a8f1a830f0b8419c83e10396074c02684d5164609dc46687950f1a0a44450900d2126061c90a81650d8e320c1d282dd091e1a7430d80170e4a1a1c31686390b3e3b9c06ac2d101aa402ca1391d687c30b840e9804d1e122c8c3c6900d242a3b8a16bc033009a1e143cd8ff0842b475c16b95e4805f00bc10a82ae83a70b840268033177d047e170811f0f1a40349ca854b1ddd047e19c811f05c2074c77793950afa1e8c5918ee12c2e3b9c20d84fa83a7074c170438f97a60d9e22f94a8823f0b840198c05023e0ce41b38f1929662c8c77d4339871e02cc0db82e106724e543cd878f16450ce619c8146871f06dc19c82e107c200cc0a3838f03510f86af581b706720b840a381cd272a15f420d855486730ce40db43df8c720efa19cc33905c200cc26a80ab02fe05d417891c106560a0219cc33903510d8601982f086730b84089817e85c306941b0803b06722f045e28d9b1b2a0b8423b84d71b1e362c1ec94a91b310d8619c8d9b1b2636546c5848306c23634024961722b257f46cc4361978a2f0401c82e107b2363c9958d9886730ce46cd8d931b16016404c92150f361e3c80c92f50ae23634b0b8d988673016426a80ab00760f7c6cd83611b1605d419c920f1b320cac3d543df807601645df8d8e87b34b44253878c87ab15cc2ba883c879f067c06843ad82ca40341d69066879312dc2dd43c784e208c21e2c69d28e10f0625a848315a90efe13c901c877b12d424196108347182c26c858521ca120c0d1423d8a4a5782097c8910d320344337823d0116023c32c93cd279d046608c9271025d00ae0159218876710648494103a0ce02c4808810303e90eb614882dc874f149caf043a58d5e1af41b5853885f71abc17d439f89aa2b348e041a3a9ae2ad425b84d903450e7608693ce872f118c8cc4389896e42e49204315966a0c521c2cffd00922cd432091d122b10e062418ffc86ff3f1c86183bc848b43c43238244816f3f1c39683ff06f6227c10e880b016e43da1bdcfc707fe4d5a1b6c4d302ea0db4a634103878e040a0a2c145028d0dde04c84d32c6a0dca04ac095047d0c260a7830886b7118c2678037212642649c4879d0c5a0874416835b0ce50dce20d91a686db17ec2f043679e4e3bb49d28edc86c3366c6c593a51b1106160c2949e86bf043456e435b8c9a11e21a6c21d22e50d261dd8e10868b3c2493d8ee2854f12dc1534343820e48440a3433d9da64e94784433b829e382a0b9c29b09aa0ffc137838d228a51b43f187e102ea05cc852900d10861a14341901f0d26234c3178057290243ec32942238ae213b2018cc9b193e2d8411182e104e240ac31680312b76028c10e814d219e3c2a077c84301dd092e0a2814f04950cd6148816505b900b60ac84f30656039c016432b86da1f6a192c0e725110c563248ffc860f1364197416b84221e6c96040ef89aa05aa011c47d004502b607780ac830f134c0c3430184ea0d3217ec38915110be697282f88123185c04842fb8d82141a0e3c1c723f9022608f808883e332b40f842f9897e144217bc1c921d90bce5a281fa85e3052c0be81c105c10b9677282ddabda12c41f642d58836135404c82d485b345f465442d5893a4a1a167c80706bd0b1e6e78be917ca0b82161d3d50f2a1e34455900d09aa234c0b592790e820b0c6cd42c5897e0c1c37286eb2a6d) (ReplayFast.packedGroup 6 0x1364806909302ca420c0bb949f0e963f9c62186772bca188c18d811d03e105ae0108d6082371d04209811a80db0c74194806d07ed01be037865705dd040605580d0806303740558031020205560108e06822f12d430d8c890d3e0f3a080c1010ae2037425a802101323584a63879b20325124708402f86d209640174105819e0372080c0211c2d037606e806481cf18440aa40dd81ba05fc00a814681bb04140b7910504b605fc0f481b702fe0134882825b01ce041413f84d5032e073408b803708fa041c0bd80450386090c0fd81f70c5a199c322906d02260374aac40e7a20a096c0bf81e9036e04140bf82b10d8e12240738100802b05ac00884d5002a05ae2bb84d502d613ec00687b722dd0416082825b02960d740bf413b809a069208fc3a9042504160828119a20a051a082c14b053613540bf81038206004400ac0150f6902c6850854501620644082900e822f039c09d825b06ba1b1c032810104fe135408381cd24e221e40d2802500da509c08c80b3046a43343168116823349c40d284d50c72045e08f879b076504060cb8119020d039e032827f0276096c1ae86c70e5a135402c819701ce12f47fd93c5074e18b42979129020202cc13a8687231222641b581168203190408040e7838205f420e813b09aa01942e38099030e073406481a5006e090c866862d0226047c40e80e70ae61fe20c3c25b02f701942e3872d02fa07040e680b30602035428d90a501ce05be06481a482ab1a6c115413ba20a019208fc81f006e05ec089851908ca041a08cc4bd008e115208bd00d236e097a089c4630869042e08c810a820705a4108845881cf118c01b804d09aa1e143cd882b00f6508480893f52666044414e921c81bb308440e40d584ea555a058c4dd17925682056c56f2b721a5a032c021033100f6026829b25e5008e23b942a8043019401e802101aa02c40a581a50c1200cc06e81cd08362f4c547845f020e137405680230f1a0a0404f40dd8042069401980d50c122a940cb858509aa171c25d852b2202490409f809f0f1a403408182910a3d02c601e802101aa136403281a301620374780839725d23c0a06ec0330042035401e81a30b0a182c26c90e5096e135406e8c9d060e44b4188908103ca04fc8e0809f02ca1e3445d8f1506ce4b2a06ec4d9071d02c601080d5007a068c26c80651b1e0e3c6c94065807a135401080d5053609c446681a5034601941614063814640249a2403d807a00840318d8f00c602c401d803d004203541388bbf0462012c93082c680c702c401d803d009a2efc78380b109aa334401d804d177e00f41788ed301ba018c0a78ee281bb00f4058803b009a2efc08940b18042035405891170042364c01e804d00662efc78040b1816200840d240b1807a0d8202bc23b038e0b4cacd403d8042035401e805701620ef430784d90156366478c841b17a62a3c22f8f1f0d3a51c42a28879015a128c25285ed0bd601b43c683f316464c940c88efb27b6550a058c03d1dd9015e0d4803d804200f402b81a4815b1354010821b01a9015e02b80211b1255e46c540638042035430784d508ee21e4b10804b27c1015e01080d509aa123c34e83c107460194031809f00ae07ac3c640658076364a031c0590042135404f920f0f1a059480680b105224fec16e8d9080af00846ca403d8042035402b860f09b200cc158803d06de09f40318591030a0d9487280650d8e02b43cd878f013e2c8c09f82fb1dc204ec15282a327b6039c19981f9225102b626a9067066a424a032c4d5029e4b4c8e083ad0f19018e01080d50c1e1364019804d09aa048c3c680632af20ef476b841b151e4d0c2a28ed880c700cc091879511561e3c3c683090042035430784d501323b3c63e8c810aee0b5c810845f073e3ba201ec05700660274794809f0f1a4034031803d0a964fec772403d89aa00cc04f878d201a419c14f829d05221e443c38795101a470401080d509b2013463b8ecf18f63b540b7802b0e5a09e4316803d091e220c2cf8359094a0b4412f406389aa00cc04e8f292382059401080d500ae183cb10869f07824fec7858a8f1e19015e01984d502fe0a14969957923821e340a38165201a419c14882dd27f6096a02ac5a30d0d00f61cc839b07fa02b43fb80790f9e075c5b74031a94a0f02010c021007a047c018809d013206a400080b3050a05fc1ec809f036e1e543c6879124e22284406900d020e0d0c9429011083a01640b2829105ba096c0b18cf704e643bc1ac80dd0eea1cb41df81d10735008601e811f0352047c010817e805709e464a83be8043053c018941d0c5a00ac08f8197028e0084533825a8043070c13d94270082008415882df00a900ae01e811f0352047c0cb8031013a02ac0bf8117020e019423f8155005500f608f803d24e206dc2229097039a00ec26a8031056201cc0558bd3048205fc41d93a502ea1f640a3832b00c60a0412d80b3264a483c13c86390f2a003c02b87cb200e2d2c0f1403d823e425c0e68031007a2dfc059403d892a00f208fc0cf0061046e30d876c806300c401d82f10236506c32694570a6a49c426b8491023e061c1a28f06830f13540c3411f89aa00c401d82f10236506c326927128ae150424884d71792047c0c3c29b18d24cd4349411f80760bc41dd8ab5096e3b8c19e858b2c52))) (q (ReplayFast.packedGroup 6 0x6640828e0f083605ac70481bf1c1607a406c80ee82d7008401680151c2a06640828e0f0226055431c8e0b02ea426434e8348820b1854b0b852b09064e442b6834f20a100b62e38015004202ac082816b1c2a06645fe81eb1c1607e46b0804d02aa05d401681931c0a253c94f41f982d600840f5817782ee382a0f5c02102d6066400a8e15020a044c70496171c1e381c27681df8afa077a0f4c0210332005470a804d253e077e1538e0482d704140b581df28be078c0f281131b1a505477a8081810216a2089c26b0226062a0f2c0b316ae06920f1ca65019605fc132811283bf00540d4810903af032c6cc4109802a0a6c5ab91ab1df61e843f38109057d05ae00a816b0352074e0668f0682d704140b5814b282a3c0420d80cb1b1e013494f91051da505ae0ad828b0e760f2a082c021020a096c706816b019a3bfa0b5c0211c1a096c00a8f11097202ac15880ef04ca09ac77990ff038643dc0228157042e0372082c02102d6041470481bf1c1609bc077cd1f01de1f820dfc0210332005470a96171c1e04ae0aa8175019e3584247869d06b60d22082c1050256040c0bf412b82d604140e3812b02f20334778417985060334a0a8f0108360114065945d1b1e1884769412b82ea04140e384bf0b8e02ac0a580b3051203245fa804528ba069409f81bf0326051c10c8b050f360de4095410589a609bc082819102fd041613781c703a6015e14d84d3020a4d440bc80571dd1074e137811283a343fc0dfc157032606fa0e3c4d3002a06a40668f0704de3bb40c8c175020905ae0b58185830a05fc0c5cb571b16032c0aa4185830a3b8a0c3c63908c645e20c2c155019a05fa0b5c275002a00840ba811302d6382c70a8199096e18540c28d61298e1e7c3e0848f0d3a13fc1a484a9005e383c2959101027e0e740d84185804205de067819882d709d4089816b02df00547838015019a06a20b5c275022604c40a59247039a106c06481a5009a531c94f879b04fe051c852815701aa1c9417e413184ea044ca0a813102c30334780413184ea044c0ba841b0c7203340658d8f023f013484c929f1e06015c769411382ea134c082c29b28d903d600a80211c29039e00a81a881bb123c30a81c32412091c25591530cd207fc1798b330b75016635e867b238d015e17c84d708ee2f22017c79d105a01642678463089e4ccc3268535006e1e6c3ce881f0f0e482c03e810d005d00c634c8615091e0104124826d00ae579407a832d064e0df452d91d7054e441a017c565043a14641018672802b037401880cd005e044c00a80e7020a3b7a08dc6990ced041608d802f06ba044c07381051e25046e0738f09022700bc089811b03d23bfa08dc0dd0226186c01880cb005e05d42fd85710b8e02ac882819312b213ec00a87a3298e3682089c0dd0c3600bc0ba92790f460a6c2fd8571022626c427d411381ba186c2b8802f0bf605d493c87a30b8e02ac089895909f5044e1f7927f055d0416882803081cf037426c9637006100be089802f01ba00c425c80e725e23da2073c10502260374073803109722d5c9788dbc8227046c01780dd091e039c0188571022618b47fd811f1eba18e47b5411f89aa026414692910b5236ba089c571005e039c06e80310972186c34c8c8902260acc0ef8db68227037401884b90d32186c6448571023600bc07380990d8e336c6d88f5d1eda4d6c01a841d2042406494f881d0f363b3c0899011250a3dac1488165008e0e948dd411b81ba0334018410581ba00c4081c0cd1dc500be0188283038600bc082825c805f040c0e180dd006212e487f8283008a0334055810504c204c4017410581ba00c425c8b428207037401884b921fe0334055859702c204065a181c30506047c89f401795aa005a073c03101960372018c0dd0062033c0108e0b01ba1a64073861b02060402073c0dd0062039c981862d0156045c06780212966445c7238e53070e3992073c0dd0c3600c4067810101ce00840558c271856392c26a869905360d7472a81031cc249c4290937d218e457480f80570f4219348ce41038ae217ec0ba8a2b0aad040607380211c62008406e80310156033c88b81171c5a38e41a38e3281cf0374018802101ce04046068c111c72136430792711c6601640678e2d05361a6444184a311ba4bcc3cd8741214a17ac3b38fc729ba14fc7178e2b04da434a080c0e70042385c018927101ba183c26c84d5020200846008e0b1c222ff414d805911ba0acc08192f30f361e842b78e050e82429445581850be25374349818b1c12193411b80568203041401840e78062037406780e70042088c70540e78ae2134c20d80dd0062008404c87fd114e033c716829b25224914715864d0492015e34c95068063008470380570042385c08080dd0d3a05ac01880210ae20ddc0f4836d0236395202bc16b004200c408082b1055203742cb84d500ae00940b7889880af040406e869d091e183c56a90e7004200c415882a901ce1364251817b1fce19dc6218623094a02ac0c8908302ee17b4af2874b0a7e1b24322805682f7151c4d6949e804b039c307869d091e2b5487384a309b206147f38c430c5a05ec08e835306361dbc3b695e50e4a562c370874b10f21a1c39f801b004a0994a23417b8c1e459c9e7853f237d05be073869d0c1e123c56a90e70946) (q (ReplayFast.packedGroup 6 0x4f4c026c04d097e00bc00f84d500e2505430a80911e26056ca2f80cb1b9637941358068812301c4a0a804d003e02440658de4812301c4026801f0102032c6de408182e600ba038c02f009a007c0fa8209212e07b403881731e2501c600f804d052e07d2026c02f003e0134789829b23561e843f39145041200bc00f804d1e2609bca20821d1a0e1934030c48f02350136a2f815b097e00bc00f91ab1a0e2d5c3cd864d1a2e345407190a5103e505430a8fa70e7a00dc08a8060805f007c0178f09009a0334017801f036d00be04c814b009a03240d2804d005e491c2c2819d04b602b406a81e700e2020405a40718d3600bc2c2804d033a12fc04880ad088a1824055804505122fd4121945d21ee2d3c181876f063a0c6c850931300e202bc85a40d5809a00bc9238585033a12fc04880ad01aa0114144945d039a051c0b490990c5a13f206ac04d005e491c2c2819d04b602b40e680b3010309d404040ad809a02b406a80cd020d03560178509009902b6017804d0132142407d409389b2024a04cc4d9005e0134049c4bf11050136010804d005e024c00f93d31ca50136032804d005a00ba026c02f096e0f12017c015004213540b78e5101aa00bc73180150042007c735822108ee21e400d85451ae2013430784d9187230dc055869d27820f042518e5f231a17ac20d83f3268602c444c8024805f0054010802f1c8a03546b88221003e39ac30784d9091e1a749e083c10946397c23181fc805f005401080d51ae2088400f8e6b0c1e136426a809904f6123c34e94b32782397c252841b20820a44833879b0f4200bc3fe88ab1cc6008c2a2864d0159035600a8021019e0882040c035030d01a631c841b01324b8c28c868320624a1a01ed24703cd00b634f83bb019e185425b848f110600b435693cf0ad614949df402d86520cb410a401f807a008400f8e0f01020664095802c803f02040168021007a066425b8615003e0fd42e3852b090610f400e8069295212a48c585bb0e76015c0ae889525ce04f2040c021007a06640168e0b0102383cb0b90971c122d5c6b04081804200f47058e07004200f40cc802d003e0ffc27681df1c1900f6016803d010205e4040803d005a035477894151e02106c31c810481ab0334040c03d005a052c04080b3248e03540e64081807a052c01680d9032100f6016801f07ea03bc039808103ca46ac01e945f0f361d0412d90a504de185c85c876a810303bc026802d003e0fd414d92f30e820202077c02d003e03bc0d29097039a05fc27683ff0ade067412d40ef81de032c6c540ef803e00b4b1987a11156234c3a083f50103185402bc6990ed900b600a80211c2a06a40eb80151dda00540168f0716ae3bec0108e15035212e465a8cb9003e0ffc7888c791dba15f42768f1909060e12016c015035200840668e14803f0054010801f1c2a06a40e98015003e06a40108e15005a075c00a80211c2a06a425c810923562d5c3d08efb0fce347c87f826f076a3c4200fc02d0042015c00f8e0f08360204705816b1c0d0206010801f1c1e066404080ef019e3582077c15502ea00840df90990c72382200fc021033212dc30a9617212e14ac2418e091ac210f45ab801f1c161a7427f82d3059640d2040c02103320b6c1a4405780ae064402b808101b202cc06ac0c902fe106c25f81a5009a531c94f879b028e429440f81570b164414943825b0a3253b406a40d98836032409d81768103015c0bf8175029613b41b180ef0afa02cc1328147008a517202bc057019a517cb0b8081030a3c02040c0cd0102040c0ba848f0d32032c1dd8d8f06b63c0a040c08100af505402b80d9019a3bc40658d8d0b5215f40778ed104de0e4a06cc0cd00ae18e420d80d9020b032c7718d8f02ea047a06cc26b01dd015e2698119019a3c04135829b045a062a016c02d01b2015c08281310396064c089941502c1064e0e68047212e10a40ea81e5029504c606c810500ae04c40c8d247039904c6082805701b20464066945f0262585c0c2c4d31e163b9c13781908233505477a410580ae036401682e9002a06a465c8f1909064f142938105038e0c547884105805a00540d480d900ae3c64a5d947509064f142e380ab20a24dd45dc8eed02ea2bdc5298b0900ee075a02bc0d900ae033402b8105083603640d2804d02ee02cc31c8185253e04620c2c0b3002a06a406c802d0b8e02ac16291f305fe06140cd8175161505de00a81a9097e2fd40ab929f028d015e08280d9002a015c0a581a903ca0206022945f032603ba02bc10501b200b425c8177010204c40898057058a3634768857d0b51015e06c84b902ee0204098804500ae064e132826f28ba3b9476a857d09d9015e06c84b90b8e02ac02b817503a104c606c8eff026205e4778413181b204c40c2408181b212e40bb841b005a0ba426980990156517c0ad808119223bc430a873d0d620c141a781930ff20b5440e851922ca408a0c9c15b0972171c2b7857d0b823b4c1d58bb92a05020606c945f020a044c0408d8c82ef041406c80151e0e36645ab85a9038e3bec2be8f1118f23b72082c0d9019603640648015029606a40f1817f02e6096a06cc02d002a008470a8199020a383c20d80d91ac2381c0bb816b82ea00840cc80151c2a155c077857d04de38141538e0c81b3008401680151c2a) (ReplayFast.packedGroup 6 0x19634f80b480bf09bc1bd404380a60172020c6c327a1000e34c8002803b053c0824005896a0362000c1a5007a02f40d2807104b60014000803d09c216440c490e900be0b345688365055a0aacaaf813d003a0522000c199034a047400f80410086146400092d10f264094a9a81b6800b0694002811d003d00160cc824b00820694021851900ca0a1c00280690b55001643588730f5e1e5c00240698bf606da032c065039a01a40d24065834a171c03280970496165c020842b0916057c000809f0f2a1e34450810704c6042c133813304d2408434193450ae615d42cd86310c6e1e04418861104662b02083c1a524e2025c2bb9021020d019603281a482d334fca9a4041834a010c01e8453039a010402f8fe50492191c1c8407180e2069208ec169007901c601e811d016601c41a5803c823b069401e811d02d3425c038411d8352069401e80c3017a066495a879511423f1c0a540f9838603e4540811d06aa44220b0c72500c5005600a8c5c82bb00546f94159802a31ba0aac01518e1051600a8c72827700546294137802a095a098c015030104ae00a82a082470054759411f802a316a08cc01503b5045600a8c58822700546204109802a39fa082c0151cdd040e00a8e7481fb005474440fb802a3a0207ac0151cf103c600a8ec481df005463140ed802a3a7a075c0151d4503a600a8c4e81cf005475040e3802a39c2070c01518a1037e00a8e9481b3005473b4083802a020a06ac0151d59032600a8ec6816b005475a40af802a3a7202dc01500b502b600a8ec08157005475d40a9802a35d201fc015007d029600a8e8e81470054752409b802a3aa204cc0151d55006600a8018812700546244091802a2eda047c01518e9021e00a8c56801700540054081802a3132038c453039901a6229803c80cb00f4061814a808700f422981cd2bb646d4032803d0086030c24684410c5a01a405a80e10152053c138958c80d30664316803d018600e40348ee325a209dca844069a40a09a43ca88a1296d019684b8073003d013631880e8800b048c0028039026648ac071403d802a021a018c1450351000e06780310b2e00f430c800280630054a6b8e7e800712dc27f84a9019611eca6b804d00ca0f2428c80690062005425b84ff09520f24a6b80cb0982013409f847b012e09c405187950f1a228445586832a1e18b436a88cb00e200a42bc857d0af6000c5ad8081174e175434a8baf0d1e0a6444a861d08922e2462f82ce810314342a7831d06521dbc1dc8416800717240014029802a40843fc841b1d75000e25b80cb08f6535c2e685cb00062c0c5898b17005222541dc8ddc80e328145cb87f90b9a17245879377172901a625b84ff0952535c065804d00ca0f2428c813f08f600c4031c27100c500c600a80a511a200c46fb4065896e11eca6b85b907e200c49e7808f2b15013625b85c10b7a1cc439d8725096e11ec026806500d201c40d081ab0102451c9738b9314ae173c2a98b8e81032c3452a87570aa62c5c2e78b1280e32e443ab914707064abc2994069802a0ffc8358dfa80cb00546fa827100ca5904747404d8e7612dc23d8ad7009a2afc00a80691bea0ffc6fd406984e22a54018828e80cb005459595ad1d2901363ab914704aa2bb201ec0c5005f0054739401f803e00bc01e80151d660314114403d802a00bc06180cf003100be00a80ed003e374c0638d84803f366400f81a9018a0054017801901963804249824929663afc0269380805f06a401780c5007901363ca88a1286a1a0a01ec01500323aa470092050f2a228434194dd0c5a4c0c75f402f819606a2011c0151cf9008625c963a803f005400f80210032032c1388e008043031413880bd0441007e00a80ed1b0a09c40608d70802b005400f8021007a013403284b900464bc46f84023805e019401e84b90042007c00a8b57004601a47d98fa51a1a34440238307237501a60118065007a12e4010801f002a52cc9788fda804700bc683864d00ca008400f801500d2008c793406980d2019401e84b90042007c00a92f11fc101a6017803723561e7441687870f36207c00f8015276e4ccc23180f1086610d431a9228809b0134032c02101cd0136065803d81ea008601e806527a6007c010803d00d2013401780711c720204789820b096e185461e8c3b0122506c326865524a61cf40ac8e288123007c010803d00d2013401782b100e2082c73288dd0f364294a6e80311c8d01c600f8021007a082c30a802f00d201346b980372356123c3cd879d103e1e1c41680711cca118c9db933322ee10ca038c01f004200f4976820a80d300f4017801f0042425c034820b1ae6585c5ab8e4680d3425c01e802f0042068c1278b572bd602a2026c021007a007c73093d3013500f6034803d00e201342c28609005e096c0ad945f220203ac5ab829703e500f6048803d00e20134923802f03e6079c938838d03dd024601e8071009a00bca0a80cb1b6a14241c68dde807b013425f92f1005e0a6c8d587a10fce451401e8071809a024c026802f00e20244040825b28be08e428c88d10a1203f2048c04d0a1212ca038c02f00e200dc8d584630f361e7440f8787105a10cc9db95ff266501c6038825b010205fa038c02f009a182425f815b28be08e481f851911ba1c94468879b01be429409b8a6480d3)))) (q (q (ReplayFast.packedGroup 6 0x11430d80df0d32030c06884131e25003600f804502ba0074002808300664b443c88787016209dc3ca88a101021e4c81287970f1a053c04b830d0222089c03c807f001e012c006801100a608fc8038831106620dc3168631208e0f54073853d0ff2142c45a851916d2035408a80ad002a006c0554007812e00cc13b814f25a21e343ca88a10f961e443c387930f8202a404090250f5e001c006804f276a1e943d387eb100a1eec02a81b10262473c2bb963d05ea01340734055801e01d417a81dc800f025c0198277029e4b443c6879511421f2c3c887870f261f040548081204a1e5c0039131036201e403d805500ee126c2ba859b0d0e18c40e788690eea03cc3d240778102408411f883110661fdc079839501cd015620f8573204208fc41887f701e603dc3b8850b039e0152003c097006609dc0a792d10f1a1e5445087cb0f221e1c3c987c101520204812810f0f4a20043d387ed11ca225c41d88650fbe0bd4003807701c60394026865301ce1a943a492d10f2a22ac095869081cf215c29188690e4e16ba072c8010aee15d42b982e7072a1aaa071c82920420dd49d94007800e01f4318823f204215d407240a981020c2c189821f037601440ee807d05ea1fac3f887b9106e08fc0549021036a15dc098403b82ba09dc019808325a21e5445080810f9600ec187830b043e06ec201905b03b900ee1fa815d010600ec1e680b100ba037e30d86990186475a058c48f09120462040c72b0c6e1a1a01fc48f018500ee01992d10f261f043c887870f2a1f2c450878d029e09dc04b803f010201e403d8227080620544088813106a1e9c05481b301e600ec3938575239500ee04b92d10f1a20d40a7803b04ee025c24d85730ee206f40e788690e563152054c23f204215d42b9859b0d0e18dc5424083815e020c88b80de8103003c0408227066e0772040c129080500fe1a0810f207100ee810823e805304dc0a29117023d009601f8099222e03aa010c10f2895007602282b101a10016022815d003e00cc04b857109a20014842827121961e543c687970e561c9c45088ab204248e41b986832a1e1084008841f0c5a0074afa800b010e0e04040401da10a1e543e58271217600848f14005803e01140ae800525a60412002c15d003a00bc002803c80431e04010400582ba00943c684d10ae2025c014861b0d3e0014644402582ba025c2b8878d2042045c07a4021906208fa00ec4d1012e0dcc3cb801d2649007e054802101da038c00f80e71b26106c01d8097016200946c78d9b04e248e48ec40ed81c622da073c1a5096a136c44181a481c74e4c0d2402180423582058c0211ac200940c180b0819b0634a4f40b19b1600042478d8b0002136401280210c261a6488b912709fe364c01d80d10946439c9c0801f0f2a1e343c888ab105220840718c8f24c603746e7817b099a33446c4818919824adc06687410a6a193405840e39b16000488b8d9327021e5445086831b16000430984d90d3213fc251817b0042009406880dd24c60214893801f029e18b453180d702c21dba06ec4d9031e1d3ca8d40d786360d44af240d3894a10342088333229a438c1d091e0819b19bc08d862d00ce10e41aa8adc81631334228931b0d2d009606680a880371364b0584a30c261a74a6b822b10f2420c012801b016103366c580c7000100860d28021006a0692061c0052781006601a8018807700ec0198d9280cf019c199405d81ae0174069408b896a58ea042cab5018651c455a80c30782033424784a5010a0c8c18b82ed05d6022c9aa811a819b0ac4066408b8186123c25c86c506464d3432c40858186183c55a84d9064649c424884ff2bca022c04290c08187030c2428c8f019b04d406381148187186c19086c10ea22ad408984db0182123c64584ff096a2ad417480c3181a30ec61b8c2709a215c42fd837f14522e0c94888891759030e55a80c31a6e338c0a7874500c5030e1388ab500761d1486540b7812e053c992879706e5027e02093ce811b191c024812680d3138426c803c80bb030c01e404388c6010a02bc61b00ad01662bb843500ba04b440e4045807a00d600b8105008a0164135848f013e00d4112837b011a1a0c0388899113a227c45188430f0e1f2481287e92176001c0f082c1001e06ec20083f900f206bc087835f00d1023631686391ff60362038c225006a09ac950868280d316c42d5948b092e1faca8787f6808b011402cc0cd005d011608280170972016402280e704de43149788098808b040c0828045002d016607184b928720ac4080404584de054405b40178046005c03880cd00d2123c0ad81570c2a12e40718113008a0a0c0e180f900b1005e038808d002e099453b804501c50236a0a8071222203aa00bc071019a12e400b90ff01d9005e25c801721fe01c405240178c2a505403884b9222203a4070808d01ba039c39e86bd091e185434c873b002d0376247861507fe0b0410e869915aa0eec0ec408d883612e43f187e1214a1a143928293011a026441180fa80b3085c02c80dd219a07dc322830303e20c6c18c82af202d03e6022828301f101c60388023282a0362038c0cd00e21854b1b84d909ae027c017841b11a23864a6e851908c62264a5680c9104603f204fc069015101c606684b9003e048c70c8463289203c2034c0cb0079) (q (ReplayFast.packedGroup 6 0x14602980511a5a025204fc0750036022401c8167021a06bc9e782c91e31026e00d80391c1d018e001809700c6001c81084cd0e561c9c2b986930c3a57d204cc0750e7e40ec14a409180ea06a2047c0b90a82186c042869900b25812045c3f301590226041808902fd020625e80470101022630d83f501121a6401c8e0704e243b43ca88a12b324d12044c01f02fd021e03a8f7f1ece18e40034081809246ea03ac0d9009e01d40e6924700a901ee03e80531e2901d606c801280b3195405e404f803e0116000817e803b013caf2401986620c7c53d8cac801713d427c8019003a020c005804509ee12dc2518039172e2e345948b0f067e0ae45a68059173601d44eb88151182523c5cc407584a63cb202ccb4d161e01d41298ac3027204845c3401d803213dc27a84f9172e2e340d381af035a2c3c52c8ac3008a002c5b583d117321dbc36b9301170e4b5c5c04019803600e400f84f909ea01ec25284b709ee0114148821d172e2e3458783d3034e020c10380811736021c1c58271003200747178e3727b619fc89f85a71d9e0d6402c4087840e020c15d87e30f1e207c8768e31101238da040c20701060a4410e8081169a0aec12990d70fc61f945c38b810f1e1e1c1718371066e43b403e8405181e04a2040c08304ca09c400e826f038638bc13093db07623b3c0448ac280f713dc27a84b709f21294251801f0072006c5cb8b8d16d61dbc03d82b50d8e020c00281af017a02b452c8bb30ed901ee5a6807b03962d3486b8b812d2a2e6203dc065075e0f0c8f380c7158501d61e1816280172dac0058b8c80e7004c0e6406d8002093202ac0730155013e0398054803f013c00f403b8076007a034c06902f5008ea178022806b00d4221405d806a01b202dd64700050126034832e807b15b433c83550cde158c07f8ffe803b00f41358e2a801f001403f80270a8204fc01c80b50d8e030c0078143029a12dc30a92652c5201d2007c01d0186054c0a6808e800b00fc002807f007201cc001805d0106024423180d129d21464024800f01010126969878d012e52c201fc07f007200fa002c0d900fd000e001801b00fd000e001808701b20292001c0a50072028c027801f012e036c414859701321b1c002805b2042014c26694b10ade15dc045860f00f6030429a84510c9a012430780c9005e0334247869901aa1d2c08d866f00060d5404f81f0800b029401c80a30136013c00f92d30f2640943e080dd01161a6400240dd817e0292002c14f2a6a20fc28c861b0009036e052878d013600e402780a325a6007a06cc4b700cf00bc441400380ce000a066c0cd0005034e069800281ab0374001401180220bda068c011067500260088008819f108c00140cb80220722013c027000503266608002818f0edc00140c5a96a000a061c0111dfd030695b8002817f55fc00140bd970a000a05dcbef000502e69d18002816f450c00140138006004400940b59a3a000a058c3d7000502be9318002815b400400140ab8022036a054c0bb0005029e0088fc8814b004411740a38022392a04dc0111ed502660088d1881270044728409180223c1a047c0111ee1022e0088fbc810f00447dd408380223b8a040c0111e1101fe008814a80f7004479d407780223d0203ac0111c3901ae008841680cb0044147405d80223c0a02dc0111f6d01560088250809f0314001404d80223e5a025c0111f2901260c48002808b02e4001403f8022382a01ec0111c5900ee05e800280730304001403589be000a017c4db000500b6035800280531e54a5c8790804b4534001402380224dca00ec0111ca23bfc0a88e2c8037022c001401980223dac1388e30802b0a1c106857d0249004600a801102fd00560018011002a02740e2400d8282003200ac011002a066200bc03302d1005605f80028023031c001400f8006123c307957f09c24f3c4418699094605ec356400784e24aca002c39d0371000e0018023000a001c0ae8011001e0362003c03d0196001a008c03d000a123c0828003013a053c008802f264a09c43ca88a1269a52dc0974011807a00140678006801f001488b803c800b000c0118109000a00f406c84d1006a041405b815c800b0424001800f000a00f40788019022d0016007803d000a067c07a400f8022003c01e85192966041400180230006107400a803902d1005604b809b014a48e40534011807a12d400183f1000a120c21d93c522b218b40ae80492442026a007c04502b9000e007803d0b2e123c00b8003005a0342001c0030079003e9e9803c801b15fc8e4400b856e2ca2003c03d09b20014003869d1916008a003c03501a1001600f804502ba00cc002801d000e1bbc04881370276051404992d10f2a22840149117151e2f4c00780ee800f001c082804501a2011402e801f008a0574019801d000a002c96887951142003407080e9004a445c5478bd30146003e22f801a801b1a6400686990c2600fa006c01f008a057401992d10f2a228400e8135151e2f4c22f8243192e52cc00d80f48017023c02d8155013202d403294b3048602b454780af0c36032444884d700de18b4036802b206e3c4c20395cc800f01140038b7f02b9001e002801f008a0574019800b27f6001a005c00b02b2445c0434007803e01140ae8005003a020c01d80b1001a001c1e6805d000a) (ReplayFast.packedGroup 5 0x8741488079015a436400c83eb06d6065200ec01f00d6000a005c063003a118c2228005003e002c03482710eee0184558401d810e132c019800988c6014c018801d08f21934004866f043a18b40214087888a001400f806b80d602168428271000f1e543f38007008a0186316821d00f1005600a808680330064aa3405d80320172004c0610011015e02b800881030064067407580ea058a013c027001101fe03a8a7080fb005403a817080b7005402d407ba79e002203cc891001101de03a80b680e70064100402580320092033c0670011000600081b480df01d4053406d80ea024a035c075002a397a034c0751cd5018e00a80751e31015600a8e0e80a301d403b404b80323ffa024c0751cb1011e00082bc808b0004160404180ea398a01ec0751f0900ee03a8e44807301d47d5403580ea012a019c699001100c62478008805f11dc004401b8c360022005c46300120064307848f00ce006c25190e7001601a406940138002004c08681b102ca02a48ea8406802f002400080170bf614641ce91308043002400c806f08ee023c20684110069007e01c8008803b002401b882b105e207c3c58435069a01f200dc009017e1a64033848f0946002c06b80d500d500660428008802b006c0044013805e0026009800903322a940cb808100e5004e022809d00a9002600a8009007601b2004c01500120004009807f03320734122848901663fec13582250c5a0b04a968682802b000403f80450066024404b801302fa06dc0e0908504e215c426880070f2a1e343fc90cb0daa1f9c210841f0e4e5134afa400180ea007c0d48075003e022400080550032002403f83ff04b6441400a8073008e00c40db81470bf605b412284890166134413582d88033007c044800100aa01cc25e8049008e0314308808d091200648dd831706462ad400e401f87ea007c01c86990042186c033805700161dbc389803d00824b9c20380ac808301d400f803900420fd402b80670016186c34c876f007a123c042801b00a201041ee850d0ad6475c194831914f5014600f803900420fd402b80670016186c34c876f007a1c4c2478099094a006c9e78563277203fc36193c32b1601847fb9404807b019c251848f0c361a6405f874f00d200f431680510a324f3c9e185f514f501460028463006e10e44138797210a384201ec075091e021400d803d0082083a010c69907ea008430d8057015e475c203808a804301d4001809b04e2022400f803301421e443c38793204a025400d803902ce10041fc8c9b00420adc112879511561e3478c8c9f00c63c52010c02100f6014403c40958d320fd404f861b2b31))) (q (ReplayFast.packedGroup 4 0xd44012400d8002020c0038017001700fc000c001003e02147034001803e003400087bf0f1e4214005400180020036058864d015e09bc05a80070066008400d8067003e016c78984a5083615c42fd84d1004628a4148929a8003000400f800b816a001c01980210036002c2fd8a2b14522d6c032801924721f82005c0b5004202bc0038f131f8e017c45182250fd200647234001815e02d40039085029e1e5445087e7008a011c10e8291015a059400085fb004201e41ed8f12800f007c0058077000e020c01e8e07210a09c400a87950fce0062003c007005200d4002802f017a195c02c802d003e01b4019801d006e002c03b8021003602bc02e800f0022032c0378793001a1f04028801300f61464534862d00f2091c039808107c6101a014c007000a00bc02c802d003e01b4019801d001601dc84892f50a321e4c3e08021003602bc007801300f5001e0188029003e01fc019800b00ee00840328007007601f403880751529001e018801f00fe001c8424029803e01fc00e8037001600e4020909125ea089431c80290a32043403d4031803e002c0188085008100c600f800b00ee008401880cb04de0122018c02f0172152400d80bd00321f8c85286830d0a18b439280790176091c025401980ce129401780b90a8215240578045008e) (q (ReplayFast.packedGroup 1 0x12000c0010106000c003800b266e1e5445080b5004e02bc2a4801b001a00cc01080c300560f7c316804d00f2003c03980ad07e60f9402b400f880e) (ReplayFast.packedGroup 0 0x13c0018001003e0152000c001003e000c7088033099a0022001c001010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39866 : (runProg 6 (evenMask 217) (s39866,get4 s39866 0) p39866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h55 h56 h72 h74 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,Z4568,Z935,Z935⟩,⟨Z1623,(R (R Z6036 u10 10) u74 74),Z1623,Z1623⟩,⟨(R (R Z2456 u44 44) u64 64),Z6895,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z167 u8 8),Z3763,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1126 85),(R Z5084 u56 56),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1854 116),(R (R (R Z6175 u10 10) u74 74) u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),Z7054,(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4056,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨(R u57 Z2067 57),Z6365,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7228 u10 10) u74 74),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z750,(R Z4304 u124 124),Z750,Z750⟩,⟨Z1510,(R Z5613 u56 56),Z1510,Z1510⟩,⟨(R u37 Z2296 37),Z6738,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3341,(R Z7448 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,(R Z4640 u124 124),Z995,Z995⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6058,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2511 u53 53),Z6922,(R Z2511 u53 53),(R Z2511 u53 53)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3816,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1169 u21 21),Z5107,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1890 101),(R (R Z6196 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2915 57),Z7084,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z621,Z4120,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5352,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6496,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z3150 121),(R (R Z7260 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z781,(R Z4360 u124 124),Z781,Z781⟩,⟨Z1528,(R Z5804 u124 124),Z1528,Z1528⟩,⟨Z2339,Z6767,Z2339,Z2339⟩,⟨Z3388,Z7522,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R Z4696 u56 56),Z1027,Z1027⟩,⟨Z1762,(R (R Z6102 u10 10) u74 74),Z1762,Z1762⟩,⟨Z2577,Z6950,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z383 72),Z3860,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5150,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1958,Z6238,Z1958,Z1958⟩,⟨(R u121 Z2941 121),Z7132,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z673,Z4184,Z673,Z673⟩,⟨(R u27 Z1400 27),Z5448,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2198 108),Z6551,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3211,Z7337,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1545,(R (R Z5961 u10 10) u74 74),Z1545,Z1545⟩,⟨Z2379,Z6795,Z2379,Z2379⟩,⟨Z3472,Z7654,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5062,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1819,Z6134,Z1819,Z1819⟩,⟨(R u116 Z2679 116),Z6996,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3883,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5179 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1999 101),(R Z6309 u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z7188 u10 10) u74 74) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4239 u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u85 Z1475 85),Z5497,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2267 108),(R (R Z6714 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u128 Z3305 128),(R Z7401 u80 80),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z906,(R Z4504 u124 124),Z906,Z906⟩,⟨(R u91 Z1580 91),Z5990,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,Z6840,Z2406,Z2406⟩,⟨Z3545,Z7782,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),(R Z4580 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1631 u64 64),Z6040,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u108 Z2462 108),(R (R Z6903 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3780,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1133,Z5089,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6179 u10 10) u74 74),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R u54 (R Z2779 u38 38) 54) u56 56),Z7059,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4072,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),Z5258,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u57 Z2083 57),Z6372,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z3111 57),(R (R Z7233 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,Z4320,Z765,Z765⟩,⟨Z1514,(R Z5689 u56 56),Z1514,Z1514⟩,⟨(R u101 Z2310 101),(R (R Z6748 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3355,(R Z7462 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,(R Z4657 u56 56),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6063,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2529 121),Z6927,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z5113,Z1182,Z1182⟩,⟨(R u101 Z1895 101),(R (R Z6200 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2926 57),Z7089,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z640,Z4136,Z640,Z640⟩,⟨(R u91 Z1388 91),(R Z5378 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2148,Z6533,Z2148,Z2148⟩,⟨(R u54 Z3167 54),(R Z7297 u80 80),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z789,Z4376,Z789,Z789⟩,⟨Z1532,(R Z5839 u56 56),Z1532,Z1532⟩,⟨Z2348,Z6771,Z2348,Z2348⟩,⟨Z3432,Z7531,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1031 116),(R (R Z4712 u56 56) u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1773,(R Z6111 u80 80),Z1773,Z1773⟩,⟨Z2587,Z6971,Z2587,Z2587⟩⟩,⟨⟨(R u72 Z391 72),Z3864,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1234,(R Z5162 u124 124),Z1234,Z1234⟩,⟨(R u37 Z1962 37),Z6258,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2945 121),Z7146,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z4200,Z680,Z680⟩,⟨(R u27 Z1404 27),Z5465,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2205 108),Z6577,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3234 u64 64),Z7353,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4448,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1549,Z5966,Z1549,Z1549⟩,⟨Z2383,Z6800,Z2383,Z2383⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z5066,Z1107,Z1107⟩,⟨(R (R Z1839 u44 44) u52 52),Z6138,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2686 116),Z7011,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3914,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5187 u56 56) u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6313 u80 80),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R (R (R Z7193 u10 10) u74 74) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z726,Z4252,Z726,Z726⟩,⟨(R u85 Z1487 85),Z5526,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6720,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R Z7406 u80 80),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨Z918,Z4520,Z918,Z918⟩,⟨(R u91 Z1590 91),Z5995,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,Z6850,Z2427,Z2427⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),Z4600,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1645 128),(R Z6044 u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z6908 u10 10) u74 74),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R u72 Z185 72),Z3786,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1148,Z5095,Z1148,Z1148⟩,⟨(R u108 Z1862 108),(R (R Z6188 u10 10) u74 74),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u55 (R Z2828 u53 53) 55) u56 56),(R Z7070 u80 80),(R (R u55 (R Z2828 u53 53) 55) u56 56),(R (R u55 (R Z2828 u53 53) 55) u56 56)⟩⟩,⟨⟨Z582,Z4088,Z582,Z582⟩,⟨(R u27 Z1372 27),Z5285,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2100 121),Z6380,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3129 u53 53),(R (R Z7242 u10 10) u74 74),(R Z3129 u53 53),(R Z3129 u53 53)⟩⟩,⟨⟨(R Z771 u80 80),Z4336,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1518,(R Z5734 u56 56),Z1518,Z1518⟩,⟨(R u101 Z2317 101),(R (R Z6753 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3375,Z7503,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨(R Z1014 u52 52),(R Z4664 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1733 u38 38),Z6067,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u54 Z2548 54),(R Z6936 u80 80),(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R Z323 u8 8),Z3833,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1201,Z5131,Z1201,Z1201⟩,⟨(R u101 Z1901 101),(R (R Z6204 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7110,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z650,Z4152,Z650,Z650⟩,⟨(R u91 Z1392 91),Z5406,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2160,Z6538,Z2160,Z2160⟩,⟨(R u128 Z3187 128),Z7310,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z798 u8 8),Z4395,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1536,(R Z5850 u124 124),Z1536,Z1536⟩,⟨(R Z2355 u38 38),(R Z6781 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3443,Z7541,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1036,(R Z4728 u124 124),Z1036,Z1036⟩,⟨Z1791,Z6116,Z1791,Z1791⟩,⟨(R u55 Z2613 55),Z6976,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3873,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1239 72),Z5171,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6270,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u57 Z2949 57),(R (R Z7174 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z687,Z4212,Z687,Z687⟩,⟨(R u91 Z1425 91),Z5474,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2250 108),Z6581,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3263 u119 119),Z7362,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z892,Z4468,Z892,Z892⟩,⟨(R u27 Z1558 27),(R Z5972 u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2389,Z6821,Z2389,Z2389⟩,⟨Z3509,Z7733,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z139,Z3747,Z139,Z139⟩,⟨(R u54 Z1111 54),Z5071,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u108 Z1846 108),Z6150,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7039 u10 10) u74 74),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u27 Z522 27),Z3934,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R Z5191 u124 124),Z1307,Z1307⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6329 u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7203 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z731,Z4272,Z731,Z731⟩,⟨Z1501,Z5570,Z1501,Z1501⟩,⟨(R u37 Z2278 37),Z6725,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3317,(R Z7428 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z926,Z4536,Z926,Z926⟩,⟨(R u91 Z1597 91),Z6006,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2432,Z6869,Z2432,Z2432⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),Z4616,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1659,Z6053,Z1659,Z1659⟩,⟨(R u128 Z2475 128),(R Z6917 u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3810,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u55 Z1157 55),Z5100,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u37 Z1881 37),(R (R Z6192 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R Z7074 u80 80),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u108 Z600 108),Z4104,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),Z5316,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2117,Z6456,Z2117,Z2117⟩,⟨(R u121 Z3138 121),(R (R Z7251 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4352,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1524,(R (R Z5783 u56 56) u124 124),Z1524,Z1524⟩,⟨Z2330,(R (R Z6758 u10 10) u74 74),Z2330,Z2330⟩,⟨Z3382,Z7512,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1019 116),(R Z4680 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1737 u38 38),Z6080,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u54 Z2560 54),(R Z6941 u80 80),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u72 Z334 72),Z3841,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1212,Z5136,Z1212,Z1212⟩,⟨(R u101 Z1935 101),(R (R Z6212 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2936 121),Z7119,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),Z5436,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2188,Z6547,Z2188,Z2188⟩,⟨(R u128 Z3197 128),Z7315,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4408 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,Z5923,Z1540,Z1540⟩,⟨Z2374,(R Z6785 u80 80),Z2374,Z2374⟩,⟨Z3460,Z7644,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1079 85),(R Z5017 u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1814,Z6130,Z1814,Z1814⟩,⟨(R Z2646 u119 119),Z6986,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3879,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u72 Z1246 72),(R Z5175 u124 124),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u101 Z1986 101),(R Z6302 u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2953 57),(R (R Z7179 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4227,Z707,Z707⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨(R u108 Z2258 108),Z6608,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u128 Z3298 128),Z7372,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z899,Z4488,Z899,Z899⟩,⟨(R u27 Z1566 27),Z5982,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2398,Z6830,Z2398,Z2398⟩,⟨Z3515,Z7743,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u54 Z1115 54),Z5077,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u116 Z1850 116),(R (R Z6170 u10 10) u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7044 u10 10) u74 74),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3962 u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1344,(R Z5204 u56 56),Z1344,Z1344⟩,⟨(R u72 Z2053 72),Z6360,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7207 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4288,Z739,Z739⟩,⟨Z1505,Z5596,Z1505,Z1505⟩,⟨(R u37 Z2287 37),(R Z6733 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3327,(R Z7438 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z931,Z4552,Z931,Z931⟩,⟨Z1614,Z6032,Z1614,Z1614⟩,⟨Z2437,Z6889,Z2437,Z2437⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,Z4572,Z936,Z936⟩,⟨(R Z1628 u64 64),Z6037,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6896,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z172 72),Z3774,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u85 Z1127 85),Z5086,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z1855 108),(R (R (R Z6176 u10 10) u74 74) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),Z7056,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),(R Z5218 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u57 Z2070 57),Z6366,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7229 u10 10) u74 74),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z761,Z4308,Z761,Z761⟩,⟨Z1511,(R Z5634 u56 56),Z1511,Z1511⟩,⟨Z2299,Z6739,Z2299,Z2299⟩,⟨Z3351,(R Z7453 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z4644,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6060,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2516 121),Z6923,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3817,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z5108,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),(R (R Z6197 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2923 57),Z7085,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,⟨(R u91 Z1384 91),Z5357,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6498,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z3155,(R (R Z7266 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z783,Z4364,Z783,Z783⟩,⟨Z1529,Z5805,Z1529,Z1529⟩,⟨Z2341,Z6768,Z2341,Z2341⟩,⟨Z3390,Z7523,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1028 116),(R Z4700 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,(R (R Z6103 u10 10) u74 74),Z1763,Z1763⟩,⟨(R u116 Z2581 116),Z6951,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u72 Z385 72),Z3861,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1230 72),(R Z5153 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z1959 37),Z6240,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2942 121),Z7137,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z674,Z4188,Z674,Z674⟩,⟨(R u27 Z1401 27),(R Z5451 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2200 108),Z6552,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u55 Z3225 55),Z7338,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4432,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1546,(R (R Z5962 u10 10) u74 74),Z1546,Z1546⟩,⟨Z2380,Z6796,Z2380,Z2380⟩,⟨Z3475,Z7655,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5063,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1822,Z6135,Z1822,Z1822⟩,⟨(R u116 Z2680 116),Z7003,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5180 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2009 u119 119),(R Z6310 u80 80),(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u121 Z2978 121),(R (R (R Z7190 u10 10) u74 74) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4240 u56 56),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1476,(R (R Z5503 u56 56) u124 124),Z1476,Z1476⟩,⟨(R (R u108 Z2270 108) u124 124),Z6715,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R u128 Z3306 128),(R Z7402 u80 80),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z908,Z4508,Z908,Z908⟩,⟨(R u91 Z1584 91),Z5992,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2407,Z6842,Z2407,Z2407⟩,⟨Z3546,Z7803,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z954 27),Z4584,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1632 u64 64),(R Z6041 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2463,(R (R Z6905 u10 10) u74 74),Z2463,Z2463⟩⟩,⟨⟨(R u72 Z179 72),Z3782,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1135,Z5090,Z1135,Z1135⟩,⟨(R u108 Z1859 108),(R (R Z6180 u10 10) u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u55 Z2824 55),Z7060,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,⟨(R u27 Z1364 27),Z5262,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2086,Z6377,Z2086,Z2086⟩,⟨(R u57 Z3112 57),(R (R Z7238 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z766,Z4324,Z766,Z766⟩,⟨Z1515,(R Z5695 u124 124),Z1515,Z1515⟩,⟨(R u101 Z2311 101),(R (R (R Z6749 u10 10) u74 74) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3359,(R Z7463 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u52 52),(R Z4659 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨Z2537,(R Z6932 u80 80),Z2537,Z2537⟩⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,⟨(R u85 Z1186 85),Z5114,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1896 101),(R (R Z6201 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),Z7090,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z642,Z4140,Z642,Z642⟩,⟨(R u91 Z1389 91),Z5383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2154 108),Z6534,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u54 Z3175 54),(R Z7299 u80 80),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z790,Z4380,Z790,Z790⟩,⟨Z1533,Z5841,Z1533,Z1533⟩,⟨(R Z2351 u38 38),Z6773,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3433,Z7533,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨(R u116 Z1033 116),(R Z4716 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1786,(R Z6112 u80 80),Z1786,Z1786⟩,⟨(R Z2592 u118 118),Z6972,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u72 Z392 72),Z3866,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u72 Z1235 72),Z5163,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z1969 37),Z6260,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2946,Z7147,Z2946,Z2946⟩⟩,⟨⟨Z681,Z4204,Z681,Z681⟩,⟨(R u91 Z1421 91),Z5466,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2207,Z6578,Z2207,Z2207⟩,⟨(R u128 Z3240 128),Z7354,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z883,(R Z4456 u56 56),Z883,Z883⟩,⟨Z1552,Z5968,Z1552,Z1552⟩,⟨Z2385,Z6801,Z2385,Z2385⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u54 Z1108 54),Z5067,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6139,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2689 116),Z7022,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z512,Z3922,Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5188 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6314 u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2982 121),(R (R (R Z7194 u10 10) u74 74) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z727,Z4256,Z727,Z727⟩,⟨(R u85 Z1493 85),(R Z5547 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6721,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z7424 u80 80),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨Z920,Z4524,Z920,Z920⟩,⟨(R u91 Z1591 91),Z5996,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2429,Z6851,Z2429,Z2429⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z977 91),Z4604,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1647 128),Z6045,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u128 Z2469 128),(R (R Z6909 u10 10) u74 74),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u72 Z186 72),Z3787,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1154,Z5096,Z1154,Z1154⟩,⟨(R u116 Z1863 116),(R (R Z6189 u10 10) u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u55 (R Z2829 u53 53) 55) u56 56),(R Z7071 u80 80),(R (R u55 (R Z2829 u53 53) 55) u56 56),(R (R u55 (R Z2829 u53 53) 55) u56 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4092,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1374 27),(R Z5288 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2102 121),Z6381,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3132 121),(R (R Z7243 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4340,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1519,(R Z5749 u56 56),Z1519,Z1519⟩,⟨(R u101 Z2320 101),(R (R Z6754 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3376,Z7504,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1015 u52 52),Z4668,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1734 u38 38),Z6068,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2551,(R Z6937 u80 80),Z2551,Z2551⟩⟩,⟨⟨(R Z324 u8 8),Z3835,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1202,Z5132,Z1202,Z1202⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6209 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2933 121),Z7112,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,⟨(R u91 Z1393 91),(R Z5415 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2168 u74 74),Z6540,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u128 Z3188 128),Z7311,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4396,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,(R Z5860 u124 124),Z1537,Z1537⟩,⟨Z2367,(R Z6782 u80 80),Z2367,Z2367⟩,⟨Z3445,Z7552,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1070 85),Z4926,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1799,Z6123,Z1799,Z1799⟩,⟨(R Z2618 u52 52),Z6977,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3874,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u72 Z1241 72),Z5172,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z1973 37),Z6274,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2950 57),(R (R Z7176 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z691,Z4216,Z691,Z691⟩,⟨(R u91 Z1426 91),Z5475,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2253 108),Z6582,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u128 Z3292 128),Z7364,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨(R u27 Z1559 27),Z5973,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,Z6823,Z2392,Z2392⟩,⟨Z3510,Z7735,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨Z1112,Z5072,Z1112,Z1112⟩,⟨(R u116 Z1847 116),Z6151,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2696 116),(R (R Z7041 u10 10) u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3946,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1329,Z5192,Z1329,Z1329⟩,⟨(R u72 Z2044 72),(R Z6332 u80 80),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7204 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z732,Z4276,Z732,Z732⟩,⟨Z1502,Z5575,Z1502,Z1502⟩,⟨(R u37 Z2281 37),Z6726,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3319,(R Z7429 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z927,(R Z4540 u56 56),Z927,Z927⟩,⟨(R u91 Z1598 91),Z6008,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2433,(R (R Z6884 u10 10) u74 74),Z2433,Z2433⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4620,Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6054,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6918,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3811,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u55 Z1158 55),Z5101,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u37 Z1882 37),(R (R Z6193 u10 10) u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R Z7076 u80 80),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4108 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1380 91),Z5320,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2122,Z6460,Z2122,Z2122⟩,⟨(R u121 Z3142 121),(R (R Z7252 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z776,(R Z4353 u56 56),Z776,Z776⟩,⟨Z1525,(R Z5784 u56 56),Z1525,Z1525⟩,⟨Z2332,(R (R Z6759 u10 10) u74 74),Z2332,Z2332⟩,⟨Z3384,Z7513,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1022 116),(R Z4684 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1759,Z6082,Z1759,Z1759⟩,⟨(R Z2565 u52 52),Z6947,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5137,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1936 101),(R (R Z6214 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2938 121),Z7128,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5439 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2193 u44 44),Z6548,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u128 Z3200 128),Z7333,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4412 u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1542,Z5954,Z1542,Z1542⟩,⟨Z2376,(R Z6787 u80 80),Z2376,Z2376⟩,⟨Z3463,Z7646,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5057,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1815,Z6131,Z1815,Z1815⟩,⟨(R u116 Z2674 116),Z6992,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3880,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u72 Z1247 72),Z5176,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z1988 101),(R Z6304 u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2954 57),(R (R Z7180 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z717,Z4228,Z717,Z717⟩,⟨(R Z1469 u21 21),(R Z5490 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2260 108),Z6653,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u128 Z3299 128),Z7383,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z901,Z4492,Z901,Z901⟩,⟨(R u27 Z1570 27),Z5986,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,Z6833,Z2401,Z2401⟩,⟨Z3536,Z7754,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3757,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1122 85),Z5079,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1851,(R (R Z6171 u10 10) u74 74),Z1851,Z1851⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7045 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3966,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1348,Z5209,Z1348,Z1348⟩,⟨(R u72 Z2055 72),Z6361,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7209 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z745,Z4292,Z745,Z745⟩,⟨Z1506,Z5601,Z1506,Z1506⟩,⟨(R u37 Z2290 37),Z6734,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3331,(R Z7444 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z932,Z4556,Z932,Z932⟩,⟨Z1617,(R (R Z6033 u10 10) u74 74),Z1617,Z1617⟩,⟨Z2439,Z6890,Z2439,Z2439⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z938 27),(R Z4575 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1629 u64 64),Z6038,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6901 u10 10) u74 74),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z173 72),Z3775,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u85 Z1129 85),Z5087,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u116 Z1856 116),(R (R Z6177 u10 10) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),Z7057,(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4064,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1357 u74 74),Z5236,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u57 Z2074 57),Z6368,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3105,(R (R Z7230 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z763,Z4312,Z763,Z763⟩,⟨Z1512,Z5657,Z1512,Z1512⟩,⟨(R u101 Z2304 101),Z6742,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3352,(R Z7455 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z4652,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6061,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2523 121),Z6924,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3818,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1176 85),Z5109,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2924 57),Z7086,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,⟨(R u91 Z1385 91),Z5361,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2144 108),Z6500,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3158,(R (R Z7267 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z784,Z4368,Z784,Z784⟩,⟨Z1530,(R Z5814 u124 124),Z1530,Z1530⟩,⟨Z2342,Z6769,Z2342,Z2342⟩,⟨Z3401,Z7525,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z4704,Z1029,Z1029⟩,⟨Z1765,(R (R Z6104 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u116 Z2582 116),Z6953,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z386 72),Z3862,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1232,Z5158,Z1232,Z1232⟩,⟨(R u37 Z1960 37),Z6250,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2943 121),Z7139,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z675,Z4192,Z675,Z675⟩,⟨(R u27 Z1402 27),Z5453,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2201 108),Z6570,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u55 Z3226 55),Z7343,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u65 Z866 65),Z4436,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1547,(R (R Z5963 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2381,Z6797,Z2381,Z2381⟩,⟨Z3479,Z7661,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨Z1825,Z6136,Z1825,Z1825⟩,⟨(R u116 Z2683 116),Z7004,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5181,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2011,(R Z6311 u80 80),Z2011,Z2011⟩,⟨(R u121 Z2979 121),(R (R (R Z7191 u10 10) u74 74) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,(R Z4244 u124 124),Z724,Z724⟩,⟨(R u85 Z1481 85),(R Z5506 u124 124),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2271 108),(R Z6716 u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u128 Z3310 128),(R Z7403 u80 80),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z909,Z4512,Z909,Z909⟩,⟨(R u91 Z1585 91),Z5993,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2415,Z6843,Z2415,Z2415⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4588,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1636 128),(R Z6042 u80 80),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u128 Z2464 128),(R (R Z6906 u10 10) u74 74),(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨Z181,Z3783,Z181,Z181⟩,⟨Z1138,Z5091,Z1138,Z1138⟩,⟨(R u116 Z1860 116),(R (R Z6185 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u55 Z2826 55),Z7062,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨(R u27 Z1365 27),(R Z5264 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2093 121),Z6378,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3117 57),(R (R Z7239 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z768,Z4328,Z768,Z768⟩,⟨Z1516,(R Z5713 u56 56),Z1516,Z1516⟩,⟨(R u101 Z2313 101),(R (R Z6750 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3372,Z7501,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1012 u52 52),(R Z4660 u56 56),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1726,Z6065,Z1726,Z1726⟩,⟨Z2541,(R Z6934 u80 80),Z2541,Z2541⟩⟩,⟨⟨Z317,Z3825,Z317,Z317⟩,⟨(R u85 Z1188 85),Z5127,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1898 101),(R (R Z6202 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z7108,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨(R u91 Z1390 91),Z5388,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2155 108),Z6535,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u54 Z3178 54),(R Z7301 u80 80),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z793,Z4384,Z793,Z793⟩,⟨Z1534,(R (R Z5847 u56 56) u124 124),Z1534,Z1534⟩,⟨(R Z2353 u38 38),Z6774,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3437,Z7534,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1034 116),(R Z4720 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1787,Z6113,Z1787,Z1787⟩,⟨Z2594,Z6973,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z395 72),Z3868,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1237 72),Z5164,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6261,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,Z4208,Z685,Z685⟩,⟨(R u91 Z1422 91),(R Z5469 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2214,Z6579,Z2214,Z2214⟩,⟨(R u128 Z3241 128),Z7356,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z884,(R Z4460 u124 124),Z884,Z884⟩,⟨Z1553,(R Z5969 u80 80),Z1553,Z1553⟩,⟨Z2386,Z6819,Z2386,Z2386⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,(R Z5069 u56 56),Z1109,Z1109⟩,⟨(R (R Z1843 u44 44) u52 52),Z6146,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2692 116),(R (R Z7037 u10 10) u74 74),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3926,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5189 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6316 u80 80),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R Z2998 u124 124),(R (R (R Z7196 u10 10) u74 74) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z728,Z4264,Z728,Z728⟩,⟨Z1496,Z5549,Z1496,Z1496⟩,⟨(R (R u108 Z2275 108) u124 124),Z6722,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z7425 u80 80),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨Z922,Z4528,Z922,Z922⟩,⟨(R u91 Z1592 91),Z5998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,Z6857,Z2430,Z2430⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R Z4608 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1650 128),Z6046,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u108 Z2472 108),(R (R Z6911 u10 10) u74 74),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,⟨(R u55 Z1155 55),(R Z5098 u56 56),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6190 u10 10) u74 74),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R u55 (R Z2830 u53 53) 55) u56 56),(R Z7072 u80 80),(R (R u55 (R Z2830 u53 53) 55) u56 56),(R (R u55 (R Z2830 u53 53) 55) u56 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4096,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),(R Z5294 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2106 121),Z6382,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3136 121),(R (R Z7248 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4344,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1520,(R Z5764 u56 56),Z1520,Z1520⟩,⟨(R u101 Z2322 101),(R (R Z6755 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3378,Z7506,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,Z4672,Z1016,Z1016⟩,⟨(R Z1735 u38 38),Z6070,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u54 Z2558 54),(R Z6938 u80 80),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u72 Z331 72),Z3839,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1203,(R Z5134 u56 56),Z1203,Z1203⟩,⟨(R u101 Z1932 101),(R (R Z6210 u10 10) u74 74),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2934 121),Z7113,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z5417,Z1394,Z1394⟩,⟨Z2170,Z6545,Z2170,Z2170⟩,⟨Z3194,Z7312,Z3194,Z3194⟩⟩,⟨⟨(R Z801 u8 8),Z4400,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,(R Z5861 u124 124),Z1538,Z1538⟩,⟨Z2368,(R Z6783 u80 80),Z2368,Z2368⟩,⟨Z3446,Z7633,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1073 85),(R Z4933 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1812,Z6126,Z1812,Z1812⟩,⟨(R u116 Z2623 116),Z6982,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u72 Z402 72),Z3875,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1243 72),Z5173,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6276,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u57 Z2951 57),(R (R Z7177 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4220,Z705,Z705⟩,⟨(R u91 Z1428 91),(R Z5477 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2254 108),Z6605,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u128 Z3293 128),Z7365,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z896,Z4476,Z896,Z896⟩,⟨(R u27 Z1560 27),Z5974,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2394,Z6824,Z2394,Z2394⟩,⟨Z3512,Z7736,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z149,Z3750,Z149,Z149⟩,⟨(R u54 Z1113 54),Z5073,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1848,Z6152,Z1848,Z1848⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7042 u10 10) u74 74),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u27 Z529 27),Z3950,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1330 u10 10),Z5193,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u72 Z2050 72),Z6354,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7205 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,Z4280,Z733,Z733⟩,⟨Z1503,(R Z5584 u124 124),Z1503,Z1503⟩,⟨(R u37 Z2284 37),(R (R Z6731 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3321,(R Z7434 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z929,(R Z4544 u124 124),Z929,Z929⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨Z2434,(R Z6886 u80 80),Z2434,Z2434⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z4624,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6056,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2490 57),Z6920,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R u55 Z1167 55),Z5103,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R Z6194 u10 10) u74 74),(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,⟨(R u116 Z2904 116),(R Z7077 u80 80),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4112 u124 124),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1381 91),Z5321,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2134,Z6462,Z2134,Z2134⟩,⟨(R u121 Z3143 121),(R (R Z7257 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z778,(R Z4355 u56 56),Z778,Z778⟩,⟨Z1526,(R Z5786 u124 124),Z1526,Z1526⟩,⟨Z2335,(R Z6764 u80 80),Z2335,Z2335⟩,⟨Z3385,Z7516,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1025 116),Z4688,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1760,Z6084,Z1760,Z1760⟩,⟨(R u116 Z2570 116),Z6948,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3858,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5142,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1938 101),(R (R Z6216 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2939 121),Z7129,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4176 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),Z5441,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2195 u44 44),Z6549,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3203,Z7334,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z840 1),Z4416,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1543,Z5956,Z1543,Z1543⟩,⟨Z2377,(R Z6788 u80 80),Z2377,Z2377⟩,⟨Z3469,Z7647,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5058,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1817,Z6132,Z1817,Z1817⟩,⟨(R u116 Z2676 116),Z6993,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1249,Z5177,Z1249,Z1249⟩,⟨(R u101 Z1995 101),(R Z6305 u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2955 57),(R (R Z7182 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4232,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1470,Z5492,Z1470,Z1470⟩,⟨(R u108 Z2262 108),Z6654,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u128 Z3300 128),(R Z7399 u80 80),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z904,Z4496,Z904,Z904⟩,⟨(R u27 Z1571 27),Z5988,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,Z6834,Z2403,Z2403⟩,⟨Z3538,Z7770,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3760,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1123 85),Z5081,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7047 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3970,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1351,Z5211,Z1351,Z1351⟩,⟨(R u72 Z2056 72),Z6362,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7210 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4296,Z747,Z747⟩,⟨Z1507,Z5602,Z1507,Z1507⟩,⟨(R u37 Z2291 37),Z6736,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3337,(R Z7445 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z933,Z4560,Z933,Z933⟩,⟨Z1618,(R (R Z6034 u10 10) u74 74),Z1618,Z1618⟩,⟨Z2444,Z6891,Z2444,Z2444⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R Z4576 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1630 u64 64),Z6039,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R Z6902 u10 10) u74 74) u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z175,Z3776,Z175,Z175⟩,⟨Z1132,Z5088,Z1132,Z1132⟩,⟨Z1857,(R (R Z6178 u10 10) u74 74),Z1857,Z1857⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7058,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u91 Z557 91),Z4068,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1358 u74 74),(R Z5243 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u57 Z2076 57),Z6370,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z3106 57),(R (R Z7232 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4316,Z764,Z764⟩,⟨Z1513,(R Z5668 u56 56),Z1513,Z1513⟩,⟨(R u101 Z2307 101),Z6743,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3353,(R Z7456 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z4656,Z1003,Z1003⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6062,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2525 121),Z6926,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 Z287 72),Z3820,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1177 85),(R Z5112 u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),(R (R Z6199 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2925 57),Z7087,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z634,Z4132,Z634,Z634⟩,⟨(R u91 Z1387 91),Z5366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2145 108),Z6510,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u54 Z3166 54),(R (R Z7278 u10 10) u74 74),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z787,Z4372,Z787,Z787⟩,⟨Z1531,(R Z5819 u56 56),Z1531,Z1531⟩,⟨Z2345,Z6770,Z2345,Z2345⟩,⟨Z3403,Z7526,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1030 116),Z4708,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1771,(R Z6110 u80 80),Z1771,Z1771⟩,⟨(R u116 Z2583 116),Z6954,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u72 Z389 72),Z3863,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1233 72),Z5159,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6254,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u121 Z2944 121),Z7140,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,Z4196,Z679,Z679⟩,⟨(R u27 Z1403 27),Z5462,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2203 108),Z6572,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u55 Z3231 55),Z7344,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4444,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1548,(R (R Z5964 u10 10) u74 74),Z1548,Z1548⟩,⟨Z2382,Z6798,Z2382,Z2382⟩,⟨Z3489,Z7662,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1106,Z5065,Z1106,Z1106⟩,⟨Z1831,Z6137,Z1831,Z1831⟩,⟨(R u116 Z2685 116),Z7010,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3902,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5182,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2016,(R Z6312 u80 80),Z2016,Z2016⟩,⟨(R u121 Z2980 121),(R (R (R Z7192 u10 10) u74 74) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z725,Z4248,Z725,Z725⟩,⟨(R u85 Z1482 85),(R Z5507 u124 124),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6719,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7405 u80 80),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z914,Z4516,Z914,Z914⟩,⟨(R u91 Z1586 91),Z5994,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,Z6848,Z2418,Z2418⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z4596,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1641 128),(R Z6043 u80 80),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u108 Z2466 108),(R (R Z6907 u10 10) u74 74),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u72 Z184 72),Z3784,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1147 u118 118),Z5093,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6186 u10 10) u74 74),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R u55 (R Z2827 u53 53) 55) u56 56),(R Z7068 u80 80),(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R u55 (R Z2827 u53 53) 55) u56 56)⟩⟩,⟨⟨Z570,Z4084,Z570,Z570⟩,⟨(R u27 Z1371 27),(R Z5273 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2096 121),Z6379,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3118 57),(R (R Z7240 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4332,Z770,Z770⟩,⟨Z1517,(R Z5728 u56 56),Z1517,Z1517⟩,⟨(R u101 Z2316 101),(R (R Z6752 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3373,Z7502,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1013 u52 52),(R Z4661 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1732,Z6066,Z1732,Z1732⟩,⟨(R u54 Z2547 54),(R Z6935 u80 80),(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R Z322 u8 8),Z3830,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1199 u119 119),Z5129,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1899 101),(R (R Z6203 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7109,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2157 108),Z6536,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3181 u64 64),Z7308,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z796,Z4388,Z796,Z796⟩,⟨Z1535,(R Z5849 u56 56),Z1535,Z1535⟩,⟨(R Z2354 u38 38),(R Z6779 u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3441,Z7540,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1035 116),(R Z4724 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1788,Z6114,Z1788,Z1788⟩,⟨(R u55 Z2606 55),Z6974,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R u72 Z398 72),Z3871,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1238,Z5165,Z1238,Z1238⟩,⟨(R u37 Z1971 37),Z6263,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z7173 u10 10) u74 74) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z686,Z4211,Z686,Z686⟩,⟨(R u91 Z1423 91),Z5471,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u128 Z3247 128),Z7357,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z887,Z4464,Z887,Z887⟩,⟨(R u27 Z1554 27),(R Z5970 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2388,Z6820,Z2388,Z2388⟩,⟨Z3508,Z7699,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u54 Z1110 54),(R Z5070 u124 124),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6149,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R (R Z7038 u10 10) u74 74) u80 80),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u27 Z518 27),Z3930,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5190 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6325 u80 80),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2999,(R (R (R Z7197 u10 10) u74 74) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z729,Z4268,Z729,Z729⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨Z2276,Z6723,Z2276,Z2276⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z7426 u80 80),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨Z924,Z4532,Z924,Z924⟩,⟨(R u91 Z1596 91),Z6000,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2431,Z6858,Z2431,Z2431⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R Z4612 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1653 u80 80),Z6047,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z6912 u10 10) u74 74),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3792,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1156,(R Z5099 u124 124),Z1156,Z1156⟩,⟨(R u37 Z1879 37),(R (R Z6191 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 (R Z2832 u53 53) 55),(R Z7073 u80 80),(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨(R Z590 u44 44),Z4100,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1378 91),(R Z5309 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2112,Z6384,Z2112,Z2112⟩,⟨(R u121 Z3137 121),(R (R Z7249 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4348,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1521,(R Z5770 u56 56),Z1521,Z1521⟩,⟨Z2329,(R (R Z6756 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3380,Z7507,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z4676,Z1018,Z1018⟩,⟨Z1736,Z6078,Z1736,Z1736⟩,⟨(R u54 Z2559 54),(R Z6940 u80 80),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u72 Z332 72),Z3840,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1206,(R Z5135 u124 124),Z1206,Z1206⟩,⟨(R u101 Z1933 101),(R (R Z6211 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2935 121),Z7118,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4164,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),Z5432,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2181,Z6546,Z2181,Z2181⟩,⟨(R u128 Z3196 128),Z7314,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z802 u8 8),Z4404,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1539,Z5883,Z1539,Z1539⟩,⟨Z2371,(R Z6784 u80 80),Z2371,Z2371⟩,⟨Z3449,Z7643,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1077 85),(R Z5008 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1813,Z6129,Z1813,Z1813⟩,⟨(R u116 Z2630 116),Z6983,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3876,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1244 72),(R Z5174 u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z1985 101),(R Z6294 u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2952 57),(R (R Z7178 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,Z4224,Z706,Z706⟩,⟨(R Z1446 u124 124),Z5479,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2256 108),Z6607,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u128 Z3294 128),Z7371,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z898,Z4480,Z898,Z898⟩,⟨(R u27 Z1565 27),Z5975,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2395,Z6829,Z2395,Z2395⟩,⟨Z3514,Z7742,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,⟨(R u54 Z1114 54),Z5074,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u108 Z1849 108),(R (R Z6169 u10 10) u74 74),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7043 u10 10) u74 74),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u27 Z531 27),Z3954,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1331 u10 10),Z5197,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u72 Z2052 72),Z6358,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7206 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z737,Z4284,Z737,Z737⟩,⟨Z1504,(R Z5594 u56 56),Z1504,Z1504⟩,⟨(R u37 Z2285 37),Z6732,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3322,(R Z7435 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z930,Z4548,Z930,Z930⟩,⟨Z1608,Z6030,Z1608,Z1608⟩,⟨Z2435,Z6887,Z2435,Z2435⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4628,Z992,Z992⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6057,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2503 57),Z6921,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3814,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u55 Z1168 55),Z5106,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1889 101),(R (R Z6195 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u128 Z2905 128),Z7083,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5341,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2138 u44 44),Z6494,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3144 121),(R (R Z7259 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z780,(R Z4356 u56 56),Z780,Z780⟩,⟨Z1527,Z5796,Z1527,Z1527⟩,⟨Z2336,Z6765,Z2336,Z2336⟩,⟨Z3386,Z7517,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,Z4692,Z1026,Z1026⟩,⟨Z1761,(R (R Z6101 u10 10) u74 74),Z1761,Z1761⟩,⟨(R u116 Z2571 116),Z6949,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u72 Z382 72),Z3859,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5144 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),Z6237,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2940 121),Z7131,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,(R Z4180 u124 124),Z671,Z671⟩,⟨(R u27 Z1399 27),Z5445,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2197 108),Z6550,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3209 u118 118),Z7335,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z852 u21 21),Z4424,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1544,Z5958,Z1544,Z1544⟩,⟨Z2378,Z6794,Z2378,Z2378⟩,⟨Z3470,Z7652,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5059,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1818,Z6133,Z1818,Z1818⟩,⟨(R u116 Z2677 116),Z6995,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1254,Z5178,Z1254,Z1254⟩,⟨(R u101 Z1997 101),(R Z6307 u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2956 57),(R (R Z7183 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4236,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1473 u21 21),(R Z5496 u124 124),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2264 108),Z6713,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u128 Z3304 128),(R Z7400 u80 80),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z905,(R Z4500 u56 56),Z905,Z905⟩,⟨(R u27 Z1572 27),Z5989,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,Z6839,Z2404,Z2404⟩,⟨Z3539,Z7771,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3762,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1124 85),Z5082,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 Z1853 108),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u54 Z2771 54),(R (R Z7048 u10 10) u74 74),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u91 Z548 91),Z4052,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1354 u74 74),Z5212,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2058,Z6364,Z2058,Z2058⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7227 u10 10) u74 74),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z748,(R Z4300 u56 56),Z748,Z748⟩,⟨Z1509,Z5606,Z1509,Z1509⟩,⟨(R u37 Z2294 37),Z6737,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3339,(R Z7447 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z934,Z4564,Z934,Z934⟩,⟨Z1620,(R (R Z6035 u10 10) u74 74),Z1620,Z1620⟩,⟨Z2450,Z6892,Z2450,Z2450⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39866 ok39866)
