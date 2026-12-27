import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877533244899358) (lf 57349) (lf 57349)) (node (lf 12953460911) (lf 8264898035527627112476) (lf 12953460911) (lf 12953460911)) (node (lf 14430150809) (lf 8781532965983954173972) (lf 14430150809) (lf 14430150809)) (lf 2089087)) (node (node (lf 7379382255801213173892) (lf 1035926879670681652) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953526441) (lf 9371981942711529554020) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 14898937936) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211535)) (node (node (lf 14429642899) (lf 1035944475614822484) (lf 14429642899) (lf 14429642899)) (node (lf 106115557171377) (lf 2023660) (lf 106115557171377) (lf 106115557171377)) (lf 16040960235) (lf 3408215)) (node (node (lf 1017911383462019235) (lf 1008893187614048286) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15906480325) (lf 891809492369981448) (lf 15906480325) (lf 15906480325)) (lf 16712114357) (lf 136349106659448))) (node (node (node (lf 1335435) (lf 837761898996252712) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 9150611967044938924060) (lf 1482805) (lf 1482805)) (node (lf 16711753881) (lf 122056126218266) (lf 16711753881) (lf 16711753881)) (lf 70927023841401)) (node (node (lf 7600770206283894702214) (lf 1008913531397734458) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1126004372998078618) (lf 693635709898276884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 120958091559004) (lf 70925010329693) (lf 70925010329693)) (lf 3440927)) (node (node (lf 12416393353) (lf 1135024766928781398) (lf 12416393353) (lf 12416393353)) (node (lf 1859779) (lf 107764757454916) (lf 1859779) (lf 1859779)) (lf 13503516619794991923246) (lf 3359091)) (node (node (lf 11342766243) (lf 1008901983707070510) (lf 11342766243) (lf 11342766243)) (node (lf 13893165199) (lf 108861181181966) (lf 13893165199) (lf 13893165199)) (lf 2039929) (lf 954870333587488792))) (node (node (node (lf 13221666949) (lf 1116999921246863400) (lf 13221666949) (lf 13221666949)) (node (lf 417815) (lf 1144024268192858158) (lf 417815) (lf 417815)) (node (lf 14832853147) (lf 17181212800) (lf 14832853147) (lf 14832853147)) (lf 17249067201)) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898681500) (lf 16577151002) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6778806341) (lf 129755661074502) (lf 6778806341) (lf 6778806341)) (lf 3522871)) (node (node (lf 1946378261) (lf 1117018061242564708) (lf 1946378261) (lf 1946378261)) (node (lf 12027736546106338197510) (lf 135805658841168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17181819056) (lf 3416479)) (node (node (lf 101716705222821) (lf 116561655496788) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 1062970467868704782) (lf 1744981) (lf 1744981)) (lf 17114816699) (lf 756690508633669660))) (node (node (node (lf 1122313) (lf 1135002772938129454) (lf 1122313) (lf 1122313)) (node (lf 9076653869361316282518) (lf 1035953272043389028) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 15973449838) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3416479)) (node (node (lf 117110136316053) (lf 126457260105830) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325103) (lf 2023612) (lf 12819325103) (lf 12819325103)) (node (lf 6913024039) (lf 1071965570347958342) (lf 6913024039) (lf 6913024039)) (lf 3211591)) (node (node (lf 10551960982613777399830) (lf 1144052853146370172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1695949) (lf 11006967816) (lf 1695949) (lf 1695949)) (lf 2056371) (lf 107213659177000)) (node (node (lf 7449468943) (lf 1117015862554853472) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 122055723565076) (lf 134704470204565) (lf 134704470204565)) (lf 139105067049149) (lf 1035913685531148316)))) (node (node (node (node (lf 548871) (lf 1035914785042776094) (lf 548871) (lf 548871)) (node (lf 11879653521) (lf 1008916278163537948) (lf 11879653521) (lf 11879653521)) (node (lf 16711868617) (lf 1153002877057892372) (lf 16711868617) (lf 16711868617)) (lf 115457138711704186634616894)) (node (node (lf 7379454317793767399556) (lf 1135006071473012788) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16711622825) (lf 9127223304) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 122060555403356) (lf 140202833862871) (lf 140202833862871)) (lf 3227925)) (node (node (lf 1253401) (lf 1135023667417153620) (lf 1253401) (lf 1253401)) (node (lf 869299194305118384) (lf 17181892736) (lf 869299194305118384) (lf 869299194305118384)) (lf 16846282987) (lf 3195229)) (node (node (lf 125906229469349) (lf 783718703803252776) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465223) (lf 1153024867827712008) (lf 5436465223) (lf 5436465223)) (lf 16443547861) (lf 139647641542782))) (node (node (node (lf 1597603) (lf 109962438205480) (lf 1597603) (lf 1597603)) (node (lf 103916265447589) (lf 1144024267119116318) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117010369560772760) (lf 990882088310505498) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023808577)) (node (node (lf 97316511015049) (lf 1135009370007896122) (lf 97316511015049) (lf 97316511015049)) (node (lf 103916399665309) (lf 16577101844) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321437) (lf 120958896865372) (lf 15101321437) (lf 15101321437)) (lf 3195179)) (node (node (lf 50029859676187) (lf 1026943873429831776) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459221259480481796) (lf 135804585738334) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17114718439) (lf 3252619)) (node (node (lf 11745419427) (lf 1035926880006225972) (lf 11745419427) (lf 11745419427)) (node (lf 184724396580942) (lf 15838855182) (lf 184724396580942) (lf 184724396580942)) (lf 1153058410315284664) (lf 1008913529116033048))) (node (node (node (lf 4764803079) (lf 1144021519011135528) (lf 4764803079) (lf 4764803079)) (node (lf 1564857) (lf 1035937878343729216) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 1441872) (lf 14698569883) (lf 14698569883)) (lf 17249050849)) (node (node (lf 29139004497941) (lf 1135012668542779456) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592287) (lf 84667764465690) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 129757137469532) (lf 134706081079493) (lf 134706081079493)) (lf 3375425)) (node (node (lf 1279072873654468628) (lf 1144039659006836836) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 7896134315035445444742) (lf 1153057309192093790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 111830139851395718072385586) (lf 3383707)) (node (node (lf 6789194545579406164104) (lf 126457260146790) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14295916741) (lf 846761402273316884) (lf 14295916741) (lf 14295916741)) (lf 2072701) (lf 878300893853155356))) (node (node (node (lf 1188972293469052932) (lf 864790093830291508) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3825639449) (lf 1135033563357347942) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 120959433146436) (lf 139103053717661) (lf 139103053717661)) (lf 3383707)) (node (node (lf 7822230220957885309074) (lf 138551888011388) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 17114325167) (lf 13289021510) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846534) (lf 8781650087062056714310) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260747)) (node (node (lf 122606218076303) (lf 783712106733486108) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679499) (lf 108860778528776) (lf 1679499) (lf 1679499)) (lf 2007157) (lf 107214464483380)) (node (node (lf 131403384938639) (lf 1144039659342381156) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 96768030310420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224653533) (lf 1134992877333479452)))) (node (node (node (node (lf 1204357) (lf 1134993976845107230) (lf 1204357) (lf 1204357)) (node (lf 434227) (lf 1135017067730141212) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 1062971567783002132) (lf 16711950549) (lf 16711950549)) (lf 140204578824415)) (node (node (lf 1171471) (lf 864793392365174842) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909018) (lf 135802303610888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 15839510622) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424537)) (node (node (lf 10330428896601853558792) (lf 1008923977362178134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119024) (lf 16577232976) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16980484325) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 963862688898400296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6375989319) (lf 9445804897225986129928) (lf 6375989319) (lf 6375989319)) (lf 991351) (lf 756688309610414104))) (node (node (node (lf 4630585349) (lf 963862688562855976) (lf 4630585349) (lf 4630585349)) (node (lf 134702859460773) (lf 1026930677478359080) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 1540260) (lf 6376104027) (lf 6376104027)) (lf 70926889394241)) (node (node (lf 11812348046) (lf 954868683447631936) (lf 11812348046) (lf 11812348046)) (node (lf 139101174472885) (lf 990873288056397844) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 107763146031172) (lf 1859683) (lf 1859683)) (lf 3391797)) (node (node (lf 102815008776339) (lf 1117015865977405536) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377247941) (lf 1112511166905303108) (lf 125908377247941) (lf 125908377247941)) (lf 17114718383) (lf 3449251)) (node (node (lf 15503515783) (lf 1026922979286351930) (lf 15503515783) (lf 15503515783)) (node (lf 22549364817) (lf 882795696448110606) (lf 22549364817) (lf 22549364817)) (lf 8389615675) (lf 1035935126880305176))) (node (node (node (lf 11208302727) (lf 109962840858670) (lf 11208302727) (lf 11208302727)) (node (lf 1564851) (lf 9371954901322555981888) (lf 1564851) (lf 1564851)) (node (lf 53332555816989) (lf 15973351534) (lf 53332555816989) (lf 53332555816989)) (lf 17249018049)) (node (node (lf 83418980840616371454885892) (lf 116561655455828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8523341883) (lf 1343539) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 1071964476071067716) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567)) (node (node (lf 121508719730837) (lf 1135033559263707238) (lf 121508719730837) (lf 121508719730837)) (node (lf 13490512069) (lf 5682263782215928414216) (lf 13490512069) (lf 13490512069)) (lf 2007251) (lf 3539327)) (node (node (lf 828759099802157192) (lf 1008922874427998292) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832804037) (lf 9445426601454356086804) (lf 14832804037) (lf 14832804037)) (lf 1711438235534573660) (lf 878307490923020316))) (node (node (node (lf 84122371432581) (lf 954862086377865268) (lf 84122371432581) (lf 84122371432581)) (node (lf 8120705081) (lf 1144052857240010876) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811278492) (lf 140750642741316) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3326217)) (node (node (lf 1237015) (lf 139651400097918) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 1466448) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076870067985174806694) (lf 140753327095888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601)) (node (node (lf 855771350710796430) (lf 954848892573876252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1695883) (lf 15838806024) (lf 1695883) (lf 1695883)) (lf 8121131061) (lf 13422952587)) (node (node (lf 1071953480082833550) (lf 1144050654458658936) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967038151) (lf 999889287162609684) (lf 14967038151) (lf 14967038151)) (lf 139104664527037) (lf 756691608145297438)))) (node (node (node (node (lf 1204359) (lf 783718703467708456) (lf 1204359) (lf 1204359)) (node (lf 1482931) (lf 8412724189696705167388) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 107762474844186) (lf 16711852185) (lf 16711852185)) (lf 9445881521099734106302)) (node (node (lf 96217938927759) (lf 954865384912748602) (lf 96217938927759) (lf 96217938927759)) (node (lf 855787295844221082) (lf 16577052686) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 17181802624) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195163)) (node (node (lf 10268893321) (lf 1035945575126450262) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 11811815475) (lf 581699) (lf 581699)) (lf 1135037413930598604) (lf 3309929)) (node (node (lf 1368103) (lf 1134999474738790440) (lf 1368103) (lf 1368103)) (node (lf 6375989263) (lf 11007016974) (lf 6375989263) (lf 6375989263)) (lf 2040055) (lf 864774700667502616))) (node (node (node (lf 10000343173) (lf 1026913083346157608) (lf 10000343173) (lf 10000343173)) (node (lf 9002839869819446395028) (lf 1144024267790204968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8255135771) (lf 14765293660) (lf 8255135771) (lf 8255135771)) (lf 141304359002305)) (node (node (lf 10403094675) (lf 1008911878976176192) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671898730676) (lf 1071938082557026324) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772475619) (lf 108864269058118) (lf 15772475619) (lf 15772475619)) (lf 3359031)) (node (node (lf 8043618172539944263818) (lf 1144037459110920259) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412670170696942895236) (lf 120958292295760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17248936113) (lf 3187075)) (node (node (lf 1333096278779019272) (lf 1008911879311720512) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14698602707) (lf 990888684574965774) (lf 14698602707) (lf 14698602707)) (lf 16980599003) (lf 1135014318682636312))) (node (node (node (lf 13355835527) (lf 1008913530592428078) (lf 13355835527) (lf 13355835527)) (node (lf 2023615) (lf 1026943873765376096) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 1540176) (lf 68725987057693) (lf 68725987057693)) (lf 3195139)) (node (node (lf 117108525670547) (lf 123158725222496) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575611) (lf 1466544) (lf 12953575611) (lf 12953575611)) (node (lf 9003074083391570215076) (lf 8117459212916736180292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260741)) (node (node (lf 990895282651873428) (lf 1135043454868357240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 110514207752328) (lf 8191020976244990836744) (lf 110514207752328) (lf 110514207752328)) (lf 2023635) (lf 107212853870620)) (node (node (lf 876603) (lf 1008923973939626070) (lf 876603) (lf 876603)) (node (lf 14295802005) (lf 107762072190996) (lf 14295802005) (lf 14295802005)) (lf 141304224768221) (lf 963877533110681628))) (node (node (node (lf 110511187435657) (lf 1008905281906409524) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953526453) (lf 9372063005305799114848) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 15839313990) (lf 69825498701911) (lf 69825498701911)) (lf 3260685)) (node (node (lf 10268893331) (lf 1008922877850550356) (lf 10268893331) (lf 10268893331)) (node (lf 175930450911288) (lf 16577691740) (lf 175930450911288) (lf 175930450911288)) (lf 8120999977) (lf 3342673)) (node (node (lf 999903581552427150) (lf 1116978479159509020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1794187) (lf 103365099978760) (lf 1794187) (lf 1794187)) (lf 7852433461) (lf 123154967126112)) (node (node (lf 106114751783081) (lf 7895918118056491204636) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 891816090245054484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131196) (lf 878307491057238046))))) (node (node (node (node (node (lf 155653) (lf 1008893187278503966) (lf 155653) (lf 155653)) (node (lf 11879702673) (lf 8412471988117571960860) (lf 11879702673) (lf 11879702673)) (node (lf 15101255881) (lf 8117459186528457113620) (lf 15101255881) (lf 15101255881)) (lf 70927023726687)) (node (node (lf 7379454313395251101828) (lf 1035935128759353396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953526425) (lf 16576544819) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 1933392) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244303)) (node (node (lf 14429708439) (lf 1117009265149542484) (lf 14429708439) (lf 14429708439)) (node (lf 141300197728441) (lf 15972810803) (lf 141300197728441) (lf 141300197728441)) (lf 15906726115) (lf 3424599)) (node (node (lf 99517145063587) (lf 1116979578671136798) (lf 99517145063587) (lf 99517145063587)) (node (lf 15906611405) (lf 990888684172312584) (lf 15906611405) (lf 15906611405)) (lf 16980549861) (lf 136352529252472))) (node (node (node (lf 1597579) (lf 878304193193394216) (lf 1597579) (lf 1597579)) (node (lf 1387172460663054386) (lf 9150620974244193681436) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1117015867253227720) (lf 15838953498) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023841377)) (node (node (lf 7600842263877932630150) (lf 1035930178205564986) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115557187765) (lf 9932529684) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 15839133860) (lf 70925010329681) (lf 70925010329681)) (lf 3490079)) (node (node (lf 828746454143238280) (lf 1144031962425442390) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 135802840907844) (lf 1613893) (lf 1613893)) (lf 13503584176538449985582) (lf 3391859)) (node (node (lf 11745435815) (lf 1116988374764159022) (lf 11745435815) (lf 11745435815)) (node (lf 16040845519) (lf 9530114062) (lf 16040845519) (lf 16040845519)) (lf 13872528070710259515448) (lf 963853892469833752))) (node (node (node (lf 13221798021) (lf 1134999474403246120) (lf 13221798021) (lf 13221798021)) (node (lf 516119) (lf 1144024268595511348) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 1540272) (lf 14967070931) (lf 14967070931)) (lf 141304358772929)) (node (node (lf 1220629) (lf 1035935129564659776) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 90170288660506) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 120958090969168) (lf 130307497681093) (lf 130307497681093)) (lf 3359035)) (node (node (lf 51129237069845) (lf 1117018065000661092) (lf 51129237069845) (lf 51129237069845)) (node (lf 127008023060679) (lf 140746078945331) (lf 127008023060679) (lf 127008023060679)) (lf 17181802672) (lf 3441021)) (node (node (lf 97318121808009) (lf 117661167124566) (lf 97318121808009) (lf 97318121808009)) (node (lf 51132995510293) (lf 8781650056275731136526) (lf 51132995510293) (lf 51132995510293)) (lf 16846250171) (lf 878294296783290396))) (node (node (node (lf 1188963496369373188) (lf 1135014320159031342) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515577) (lf 1117018065336205412) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 17181409408) (lf 139103322218709) (lf 139103322218709)) (lf 3449251)) (node (node (lf 117110136348821) (lf 126457260564582) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325087) (lf 13154803780) (lf 12819325087) (lf 12819325087)) (node (lf 7449927751) (lf 1153030364848586822) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 10551960982613777367054) (lf 1144052856904466556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1679555) (lf 11812274184) (lf 1679555) (lf 1679555)) (lf 1859795) (lf 95667176431662)) (node (node (lf 97318524477583) (lf 1135030261064368224) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002017000365523092) (lf 15838904340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224719085) (lf 1035935127148740636)))) (node (node (node (node (lf 9518817198302440767492) (lf 1035935127282958366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12953460881) (lf 1026930676673052700) (lf 12953460881) (lf 12953460881)) (node (lf 14430052505) (lf 8191345242015231868948) (lf 14430052505) (lf 14430052505)) (lf 115457101795695841518534718)) (node (node (lf 1171595) (lf 1135014320561684532) (lf 1171595) (lf 1171595)) (node (lf 16711622809) (lf 12013600776) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 15839494236) (lf 140202833862863) (lf 140202833862863)) (lf 3277077)) (node (node (lf 10330428896601853558792) (lf 1144030862913814612) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9445602264933595545776) (lf 16577429668) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906726117) (lf 3277149)) (node (node (lf 125906229436549) (lf 837761899331797032) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 1062971566977695752) (lf 6376005711) (lf 6376005711)) (lf 16443547829) (lf 139651064135806))) (node (node (node (lf 7158066364012550996100) (lf 109964250382376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447573) (lf 900815594260381736) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867253129368) (lf 990895282450038810) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023611969)) (node (node (lf 96766755192968) (lf 1144021520219095098) (lf 96766755192968) (lf 96766755192968)) (node (lf 139100906021045) (lf 891794094777851924) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 15839232164) (lf 17248821471) (lf 17248821471)) (lf 3244331)) (node (node (lf 10404368998033204142098) (lf 1035951068926492768) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11953940565910645915652) (lf 130854501072947) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040911055) (lf 3375481)) (node (node (lf 15503515811) (lf 1144013271063314484) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 130851414065166) (lf 184724396580942) (lf 184724396580942)) (lf 2056315) (lf 1026904287253135384))) (node (node (node (lf 4764852231) (lf 810743599766863918) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 1144024269400817728) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 14765391964) (lf 16846119067) (lf 16846119067)) (lf 17249050817)) (node (node (lf 46731190542357) (lf 1135014321366990912) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523358271) (lf 999883785980239898) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 1071977669405294684) (lf 134706081079461) (lf 134706081079461)) (lf 3408193)) (node (node (lf 103914386186389) (lf 1144039662764933220) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 5460875831733246869512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023669) (lf 3408255)) (node (node (lf 828759099802173604) (lf 136352864796792) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14295916693) (lf 7231817312605183361044) (lf 14295916693) (lf 14295916693)) (lf 70926889607261) (lf 837755301926486044))) (node (node (node (lf 84122371432583) (lf 878307492533633076) (lf 84122371432583) (lf 84122371432583)) (node (lf 8120639541) (lf 1144040762612105318) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 122058944790596) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 138551888470140) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325151) (lf 13288529990) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720846502) (lf 129757136781392) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293515)) (node (node (lf 122608365592731) (lf 837755302262030364) (lf 122608365592731) (lf 122608365592731)) (node (lf 1695939) (lf 9127460872) (lf 1695939) (lf 1695939)) (lf 8389599349) (lf 102264246198330)) (node (node (lf 131404458745999) (lf 1117019161089736806) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419007622332438) (lf 103365100077076) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224653501) (lf 1135014318951071772)))) (node (node (node (node (lf 1335429) (lf 1135014319085289502) (lf 1335429) (lf 1335429)) (node (lf 483379) (lf 1144024266984898588) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 11007115290) (lf 15101239449) (lf 15101239449)) (lf 140204578824383)) (node (node (lf 1216014782356905990) (lf 878307492936286266) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105016045559963) (lf 74772159815688) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 130856782774366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490073)) (node (node (lf 1261038683667218440) (lf 1026938372113596502) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1153027620096901296) (lf 135804451323996) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906676941) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 1026913083681701928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731143) (lf 81373390077966) (lf 7449731143) (lf 7449731143)) (lf 1040503) (lf 878294296514854936))) (node (node (node (lf 172037) (lf 963877533915988008) (lf 172037) (lf 172037)) (node (lf 134702859460757) (lf 1035937876733116456) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 13154680900) (lf 6241869851) (lf 6241869851)) (lf 70926620958785)) (node (node (lf 96766755192968) (lf 954870336271843392) (lf 96766755192968) (lf 96766755192968)) (node (lf 139101174472861) (lf 990873289868673044) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 1071964474460454980) (lf 6913040483) (lf 6913040483)) (lf 3424565)) (node (node (lf 120407194820755) (lf 1135030260728823904) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670172896167502018) (lf 1112519962998456388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9372022478413690945710) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 1116994971833925690) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 891802895702867982) (lf 5839167571) (lf 5839167571)) (lf 8523833403) (lf 1116976279800709144))) (node (node (node (lf 13355786375) (lf 109964250431534) (lf 13355786375) (lf 13355786375)) (node (lf 1466535) (lf 1117009269243183188) (lf 1466535) (lf 1466535)) (node (lf 51133398294557) (lf 17181311104) (lf 51133398294557) (lf 51133398294557)) (lf 17248821441)) (node (node (lf 83418980840616371656237060) (lf 116561655914580) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228243487) (lf 1466532) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260004) (lf 990900782289879110) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178821)) (node (node (lf 103364630364308) (lf 1135033563021803622) (lf 103364630364308) (lf 103364630364308)) (node (lf 110514274869385) (lf 81372987424776) (lf 110514274869385) (lf 110514274869385)) (lf 2007219) (lf 83572548526104)) (node (node (lf 385059) (lf 1117009265485086804) (lf 385059) (lf 385059)) (node (lf 16443482325) (lf 11007066132) (lf 16443482325) (lf 16443482325)) (lf 1711436586065756252) (lf 109961632899100))) (node (node (node (lf 92919001325701) (lf 954870335466537012) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825541145) (lf 9150621006130030886998) (lf 3825541145) (lf 3825541145)) (node (lf 9298154428528259072156) (lf 13288210502) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178765)) (node (node (lf 2080579607) (lf 963886877818667092) (lf 2080579607) (lf 2080579607)) (node (lf 1441222253865320504) (lf 2023504) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8121016421) (lf 1153052355081388112) (lf 8121016421) (lf 8121016421)) (lf 3244369)) (node (node (lf 999886538786652302) (lf 1008892088102420508) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1794243) (lf 130851011411976) (lf 1794243) (lf 1794243)) (lf 8389566565) (lf 13423370384)) (node (node (lf 1071961176731410574) (lf 1144052853481914492) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038103) (lf 129753379143700) (lf 14967038103) (lf 14967038103)) (lf 139104664395965) (lf 878294296917508126)))) (node (node (node (node (lf 1335431) (lf 878297596123529256) (lf 1335431) (lf 1335431)) (node (lf 1532083) (lf 9150593952646429409308) (lf 1532083) (lf 1532083)) (node (lf 16711950537) (lf 108861986488346) (lf 16711950537) (lf 16711950537)) (lf 9445881521099733975230)) (node (node (lf 113810124972175) (lf 963872584167505978) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261234) (lf 135800693047310) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 140753461313646) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277083)) (node (node (lf 101715094446217) (lf 1117010364661170262) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 120958090969139) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 3285391)) (node (node (lf 3154452519) (lf 1144006673993547816) (lf 3154452519) (lf 3154452519)) (node (lf 7449731087) (lf 11812323342) (lf 7449731087) (lf 7449731087)) (lf 2089207) (lf 878307490654584856))) (node (node (node (lf 11074084997) (lf 1026927928699289640) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 9298194933431208296488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967087323) (lf 14899511390) (lf 14967087323) (lf 14967087323)) (lf 17249067257)) (node (node (lf 14161191059) (lf 1008913531800387648) (lf 14161191059) (lf 14161191059)) (node (lf 9298023808194401697948) (lf 1071938083161489428) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 891820490170613828) (lf 15504007331) (lf 15504007331)) (lf 3408183)) (node (node (lf 8043618171440365453450) (lf 1144037463741677664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412670172895966150788) (lf 135804450734160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17248919729) (lf 3219847)) (node (node (lf 97318121824421) (lf 1116998270368809024) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430134419) (lf 1071953477867782158) (lf 14430134419) (lf 14430134419)) (lf 16980598971) (lf 1143997877564981272))) (node (node (node (lf 13355901063) (lf 1035923581135798318) (lf 13355901063) (lf 13355901063)) (node (lf 1368215) (lf 1035951073020133472) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 14765490268) (lf 68725718556701) (lf 68725718556701)) (lf 3227907)) (node (node (lf 99516339658901) (lf 123158725681248) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953575599) (lf 1441911) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820014244) (lf 8781541999571487998020) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293509)) (node (node (lf 120958896808084) (lf 1135043458626453624) (lf 120958896808084) (lf 120958896808084)) (node (lf 745551) (lf 1062930885046861832) (lf 745551) (lf 745551)) (lf 2023603) (lf 86871083409438)) (node (node (lf 1342130966965370914) (lf 1117010364996714582) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16443416725) (lf 108861583835156) (lf 16443416725) (lf 16443416725)) (lf 141304224768189) (lf 1008892087766876188))) (node (node (node (lf 110512261177481) (lf 1008913530995081268) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622761) (lf 9372081019704308629600) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 130855172161606) (lf 53332690001951) (lf 53332690001951)) (lf 3293453)) (node (node (lf 10671562903) (lf 1026937272601968724) (lf 10671562903) (lf 10671562903)) (node (lf 106115691421873) (lf 14898937907) (lf 106115691421873) (lf 106115691421873)) (lf 197918938923048) (lf 3391829)) (node (node (lf 8191210140077751713934) (lf 1134992877669023772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925259) (lf 129753379045384) (lf 1925259) (lf 1925259)) (lf 16980582645) (lf 123158389719136)) (node (node (lf 97318524493969) (lf 8264852999531353325596) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255893) (lf 990895282047385620) (lf 15101255893) (lf 15101255893)) (lf 9445872513900345000124) (lf 109961767116830))))) (node (node (node (node (node (lf 548869) (lf 1008913529518686238) (lf 548869) (lf 548869)) (node (lf 106114751733905) (lf 8486258964412544385052) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950551) (lf 990873288056635412) (lf 16711950551) (lf 16711950551)) (lf 115457138711704186634747998)) (node (node (lf 7379454317793297612932) (lf 1116991672963498036) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711688377) (lf 135805658841139) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 15972810832) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293455)) (node (node (lf 14429642887) (lf 1117009268907638868) (lf 14429642887) (lf 14429642887)) (node (lf 141300197728433) (lf 15973376110) (lf 141300197728433) (lf 141300197728433)) (lf 16846266603) (lf 3490135)) (node (node (lf 125905424130211) (lf 1134993977180651550) (lf 125905424130211) (lf 125905424130211)) (node (lf 129757137707204) (lf 990895281242079240) (lf 129757137707204) (lf 129757137707204)) (lf 16980549845) (lf 138548129915004))) (node (node (node (lf 1335443) (lf 864783496760524840) (lf 1335443) (lf 1335443)) (node (lf 11363716797751741530132) (lf 9298275991627431346204) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008923978503880856) (lf 130852219371546) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841345)) (node (node (lf 7600842271574581174410) (lf 1116994971498381370) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 106115557187741) (lf 12013699092) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313297) (lf 107764757332036) (lf 70925010313297) (lf 70925010313297)) (lf 3457321)) (node (node (lf 1269787) (lf 1144031966183538774) (lf 1269787) (lf 1269787)) (node (lf 1459221260487139394) (lf 108864268189747) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13503584176538181550126) (lf 3506547)) (node (node (lf 11342766215) (lf 837768496401563700) (lf 11342766215) (lf 11342766215)) (node (lf 14966972559) (lf 120955809267726) (lf 14966972559) (lf 14966972559)) (lf 17249018101) (lf 963877532842246168))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123072213014) (lf 1008916280176803898) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 13154779204) (lf 16846151899) (lf 16846151899)) (lf 17249050873)) (node (node (lf 15944596496403) (lf 1116998270033264704) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362592315) (lf 103364428193818) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 122057602613328) (lf 130307497681061) (lf 130307497681061)) (lf 3506491)) (node (node (lf 6241361947) (lf 1135032459752079460) (lf 6241361947) (lf 6241361947)) (node (lf 127008023044231) (lf 135805525524572) (lf 127008023044231) (lf 127008023044231)) (lf 1007733) (lf 3539325)) (node (node (lf 101716168319113) (lf 123158725263456) (lf 101716168319113) (lf 101716168319113)) (node (lf 12544308438262509879316) (lf 84672327663636) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16846119099) (lf 783712106397941788))) (node (node (node (lf 1188972292462395396) (lf 1144021519413788718) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543157) (lf 1144039663100477540) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928797) (lf 108864805060676) (lf 123709890928797) (lf 123709890928797)) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 136352864755832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114325179) (lf 16577495108) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 1062970471626801222) (lf 131407143526599) (lf 131407143526599)) (lf 3162443)) (node (node (lf 87421577519247) (lf 711654512695427100) (lf 87421577519247) (lf 87421577519247)) (node (lf 1794253) (lf 12617580552) (lf 1794253) (lf 1794253)) (lf 1859763) (lf 107214061830190)) (node (node (lf 105015240155279) (lf 1144037460319125600) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 130851816718356) (lf 1761367) (lf 1761367)) (lf 141304224719069) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 1116979578335592478) (lf 1106053) (lf 1106053)) (node (lf 864788446912512144) (lf 1035937875927810076) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16711868569) (lf 1062970468271357972) (lf 16711868569) (lf 16711868569)) (lf 141304358985951)) (node (node (lf 1269899) (lf 1144013270727770164) (lf 1269899) (lf 1269899)) (node (lf 9150449853405299277976) (lf 16577003528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 130856648556636) (lf 140202833862815) (lf 140202833862815)) (lf 3375385)) (node (node (lf 1261021641035644936) (lf 1144030866671910996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1153027620231151800) (lf 135802974928966) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16980484331) (lf 3162463)) (node (node (lf 810740302977712260) (lf 109962438246440) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449747535) (lf 8781650052977196253192) (lf 7449747535) (lf 7449747535)) (lf 16443416757) (lf 878287699444989976))) (node (node (node (lf 1089541) (lf 954855489308098600) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 954873083440300072) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 990876586591518746) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889590881)) (node (node (lf 9731948680) (lf 109964048818240) (lf 9731948680) (lf 9731948680)) (node (lf 139100906021021) (lf 81369229582356) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 130854501515374) (lf 17248821469) (lf 17248821469)) (lf 3309867)) (node (node (lf 10404369013426366930962) (lf 1035951072684589152) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 125907840344261) (lf 1112497972765573188) (lf 125907840344261) (lf 125907840344261)) (lf 16040911023) (lf 3408249)) (node (node (lf 11745419399) (lf 954865385248292922) (lf 11745419399) (lf 11745419399)) (node (lf 22549241934) (lf 140747018862606) (lf 22549241934) (lf 22549241934)) (lf 8523849851) (lf 1026927927625547800))) (node (node (node (lf 9597689991) (lf 864786795295408174) (lf 9597689991) (lf 9597689991)) (node (lf 1515671) (lf 9150593972437638709312) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 14899609694) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224555201)) (node (node (lf 46732801155093) (lf 1144019867797536832) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 1112511164086730778) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 1071978768916922462) (lf 130307497435301) (lf 130307497435301)) (lf 3440961)) (node (node (lf 121506572230805) (lf 1117019160754192486) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 78074452492296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056437) (lf 3441023)) (node (node (lf 792726454291169416) (lf 138551888052348) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121510330785989) (lf 8117261028144852451348) (lf 121510330785989) (lf 121510330785989)) (lf 1711438235534573684) (lf 878304192388087836))) (node (node (node (lf 92919001325703) (lf 109963243511860) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362543145) (lf 1135043458961997944) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 15839297604) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 139651399639166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9371810785588751483038) (lf 16577511494) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108012517094375590) (lf 1071978764487606352) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342667)) (node (node (lf 122606218043535) (lf 864776900026302492) (lf 122606218043535) (lf 122606218043535)) (node (lf 1794255) (lf 120955406614536) (lf 1794255) (lf 1794255)) (lf 8121131109) (lf 105562781081664)) (node (node (lf 855780697969049742) (lf 1135033559599251558) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 882795696850763796) (lf 14967038163) (lf 14967038163)) (lf 141304224522429) (lf 1144000076588236828)))) (node (node (node (node (lf 1597573) (lf 1144001176099864606) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 16711852233) (lf 11812421658) (lf 16711852233) (lf 16711852233)) (lf 140203773386943)) (node (node (lf 1216014783430647814) (lf 109963646165050) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 138001528627387) (lf 9529876494) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194654) (lf 140752387571806) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522841)) (node (node (lf 1261038683667202056) (lf 1026938375871692886) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1597507) (lf 135804585541726) (lf 1597507) (lf 1597507)) (lf 16980484301) (lf 3490145)) (node (node (lf 1026919682161262724) (lf 1035920282936459304) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302181903) (lf 1062930885449515022) (lf 5302181903) (lf 5302181903)) (lf 974951) (lf 878300893584719896))) (node (node (node (lf 565253) (lf 1008898684836642856) (lf 565253) (lf 565253)) (node (lf 9002857885867424759972) (lf 1117002670025932840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 13288898630) (lf 6376087579) (lf 6376087579)) (lf 141304359002361)) (node (node (lf 11812348040) (lf 963875882702389312) (lf 11812348040) (lf 11812348040)) (node (lf 139100905971869) (lf 999880487445356564) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 129755660976198) (lf 7181475939) (lf 7181475939)) (lf 3506485)) (node (node (lf 6862900449933387776138) (lf 1135030264486920288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7822338331541218279556) (lf 108857020432435) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17248936173) (lf 3506553)) (node (node (lf 1384489) (lf 1135009370343440442) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 990882087505199118) (lf 14698586323) (lf 14698586323)) (lf 17114833147) (lf 1116999920173121560))) (node (node (node (lf 10134610055) (lf 954858787842981934) (lf 10134610055) (lf 10134610055)) (node (lf 1564839) (lf 1144030867007455316) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 13154877508) (lf 68725987057749) (lf 68725987057749)) (lf 9482770506747171569856)) (node (node (lf 86321931657363) (lf 117661167083606) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341871) (lf 2023588) (lf 8523341871) (lf 8523341871)) (node (lf 1062975421309026468) (lf 129755661172806) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195205)) (node (node (lf 120956816408724) (lf 1144040758518464614) (lf 120956816408724) (lf 120956816408724)) (node (lf 13490512009) (lf 738671711876186120) (lf 13490512009) (lf 13490512009)) (lf 2056439) (lf 107212585435160)) (node (node (lf 483375) (lf 1135023663994601556) (lf 483375) (lf 483375)) (node (lf 14832803989) (lf 11812372500) (lf 14832803989) (lf 14832803989)) (lf 1711438235534524508) (lf 954848892238331932))) (node (node (node (lf 110511187370117) (lf 963869285632622644) (lf 110511187370117) (lf 110511187370117)) (node (lf 8120639529) (lf 9150612004428334268512) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976408625308) (lf 120959567364166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195149)) (node (node (lf 5838675991) (lf 963886881576763476) (lf 5838675991) (lf 5838675991)) (node (lf 175930450911294) (lf 14764703795) (lf 175930450911294) (lf 175930450911294)) (node (lf 6913040425) (lf 1071986468451106908) (lf 6913040425) (lf 6913040425)) (lf 3260753)) (node (node (lf 999903581552459926) (lf 1026906486611935260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1925315) (lf 140746616209416) (lf 1925315) (lf 1925315)) (lf 8389566549) (lf 116561319952468)) (node (node (lf 8781505959783715618958) (lf 9150395792063801491480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 891809493175287828) (lf 14430036119) (lf 14430036119)) (lf 139104127525053) (lf 810734803673841694)))) (node (node (node (node (lf 1597575) (lf 810740301231980584) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 9371954881531346681884) (lf 1466531) (lf 1466531)) (node (lf 15101141145) (lf 10335420442) (lf 15101141145) (lf 15101141145)) (lf 9445881518900173848766)) (node (node (lf 113811198828687) (lf 963877535123947578) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224227824150620029082) (lf 78070694699022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 108863463653446) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 10268876937) (lf 1117010368419266646) (lf 10268876937) (lf 10268876937)) (node (lf 1630403) (lf 135804451422300) (lf 1630403) (lf 1630403)) (lf 69826438291503) (lf 3309935)) (node (node (lf 6912548903) (lf 810743600102408238) (lf 6912548903) (lf 6912548903)) (node (lf 14966972615) (lf 12617629710) (lf 14966972615) (lf 14966972615)) (lf 2023655) (lf 109961364463640))) (node (node (node (lf 13221568645) (lf 1035920282600914984) (lf 13221568645) (lf 13221568645)) (node (lf 516153) (lf 9371981909726180720680) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 1933476) (lf 14832853203) (lf 14832853203)) (lf 141304358969537)) (node (node (lf 10403111059) (lf 1026926277485690944) (lf 10403111059) (lf 10403111059)) (node (lf 1135012671898730652) (lf 10335182874) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8634112179769926238370) (lf 1071964475265761348) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424567)) (node (node (lf 8043618172539877081226) (lf 1035953267949748324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 122052099571763) (lf 1630279) (lf 1630279)) (lf 17181819116) (lf 3375485)) (node (node (lf 92919941079177) (lf 1135012668878323776) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 8117459183229922230286) (lf 14698569875) (lf 14698569875)) (lf 17114816747) (lf 1144021517937393688))) (node (node (node (lf 13356032135) (lf 1116988374428614702) (lf 13356032135) (lf 13356032135)) (node (lf 2023591) (lf 1117015866312949856) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861204) (lf 14899707998) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260675)) (node (node (lf 117108525703317) (lf 125357748478052) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953575583) (lf 2023600) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 1071964470836330564) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 1302559) (lf 1144050654123114616) (lf 1302559) (lf 1302559)) (node (lf 876635) (lf 84671522357256) (lf 876635) (lf 876635)) (lf 2056419) (lf 107212988088350)) (node (node (lf 1433647) (lf 1144031962760986710) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 9932767252) (lf 134705007206597) (lf 134705007206597)) (lf 139105067180253) (lf 1008913529384468508))) (node (node (node (lf 110512261243017) (lf 1026919680415924276) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622745) (lf 9150621013826612281444) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 140750776959046) (lf 69825498701855) (lf 69825498701855)) (lf 3326221)) (node (node (lf 14429659287) (lf 1026937276360065108) (lf 14429659287) (lf 14429659287)) (node (lf 141300197744829) (lf 16577708126) (lf 141300197744829) (lf 141300197744829)) (lf 1925227) (lf 3490133)) (node (node (lf 11208532131) (lf 1144000076923781148) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478226382986) (lf 103365905285128) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16712114405) (lf 125357412974692)) (node (node (lf 11879702697) (lf 9371657643955939688476) (lf 11879702697) (lf 11879702697)) (node (lf 14430150857) (lf 129754989756436) (lf 14430150857) (lf 14430150857)) (lf 9445872513899808129212) (lf 109964250300446))))) (node (node (node (node (node (lf 155655) (lf 1026927928028200990) (lf 155655) (lf 155655)) (node (lf 12953460905) (lf 9150341751067296202780) (lf 12953460905) (lf 12953460905)) (node (lf 15101255833) (lf 999880487445594132) (lf 15101255833) (lf 15101255833)) (lf 115457138711704186634747966)) (node (node (lf 7379454317793767399558) (lf 1116999922052169780) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524441) (lf 1112470480947937288) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 17180917840) (lf 140202833862875) (lf 140202833862875)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 1135023663659057236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 141300197695665) (lf 16577839214) (lf 141300197695665) (lf 141300197695665)) (lf 16040943843) (lf 3539287)) (node (node (lf 125906229436579) (lf 1144001176435408926) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 129754989658120) (lf 1695823) (lf 1695823)) (lf 16980549813) (lf 138551552508028))) (node (node (node (lf 1597587) (lf 878307491728326696) (lf 1597587) (lf 1597587)) (node (lf 11363716797751741530132) (lf 9372062967922403770396) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117015867253227672) (lf 103365100126234) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023808609)) (node (node (lf 7600842271574514024582) (lf 1116999922454822970) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 139101174472891) (lf 9933086740) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337444088922204) (lf 108864268959814) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3506473)) (node (node (lf 32437673631771) (lf 1026943869671735392) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459212463387459588) (lf 122058407919667) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 17114718443) (lf 3539315)) (node (node (lf 15503532199) (lf 1008905282241953844) (lf 15503532199) (lf 15503532199)) (node (lf 16040714383) (lf 122055320911886) (lf 16040714383) (lf 16040714383)) (lf 16712114361) (lf 1008889888743620632))) (node (node (node (lf 1006706695) (lf 1144006673658003496) (lf 1006706695) (lf 1006706695)) (node (lf 1515699) (lf 1144024268998164538) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 13288996934) (lf 14967070875) (lf 14967070875)) (lf 141304224751809)) (node (node (lf 46731190509587) (lf 1116999922857476160) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362592303) (lf 891797393312735258) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 999920075367235676) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)) (node (node (lf 6241361941) (lf 1135032463510175844) (lf 6241361941) (lf 6241361941)) (node (lf 8486466157489772093634) (lf 1071977664975962163) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1007699) (lf 3359103)) (node (node (lf 101716705222793) (lf 125357748519012) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832804051) (lf 738675011216424980) (lf 14832804051) (lf 14832804051)) (lf 9372081034554964132026) (lf 810733704162213916))) (node (node (node (lf 1188972293469052934) (lf 837768496066019380) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3825639465) (lf 1117019164847833190) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 13153992772) (lf 139103322218653) (lf 139103322218653)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 136352865214584) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226783) (lf 13288128563) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 8781641079862801956934) (lf 131407143297191) (lf 131407143297191)) (lf 3195211)) (node (node (lf 105014032031887) (lf 756690508969213980) (lf 105014032031887) (lf 105014032031887)) (node (lf 1925325) (lf 107761266884616) (lf 1925325) (lf 1925325)) (lf 9224480056518695862450) (lf 98965711314996)) (node (node (lf 131403519221903) (lf 1117018061578109028) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672326) (lf 140747421515796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141304224719037) (lf 1116999920441557020)))) (node (node (node (node (lf 1138821) (lf 1116999920575774750) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1117002669220626460) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 9445723839029763080212) (lf 15101239497) (lf 15101239497)) (lf 141304358887647)) (node (node (lf 17985404932) (lf 1144021519816441908) (lf 17985404932) (lf 17985404932)) (node (lf 4228341787) (lf 103366106611720) (lf 4228341787) (lf 4228341787)) (node (lf 140202699579551) (lf 140752253354076) (lf 140202699579551) (lf 140202699579551)) (lf 3408153)) (node (node (lf 1261038683667218452) (lf 1008923973604081750) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1153027620231151792) (lf 11006509107) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 139104127639781) (lf 3211615)) (node (node (lf 1026919682362613922) (lf 954855489643642920) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5436465167) (lf 1153051256106778632) (lf 5436465167) (lf 5436465167)) (lf 9298276040562678857908) (lf 878288798956634136))) (node (node (node (lf 73733) (lf 954870334661230632) (lf 73733) (lf 73733)) (node (lf 103915996881045) (lf 1008916278968844328) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 1441956) (lf 1794139) (lf 1794139)) (lf 70926889590849)) (node (node (lf 96766755192968) (lf 109964250579008) (lf 96766755192968) (lf 96766755192968)) (node (lf 106115557138589) (lf 98416223453204) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668572) (lf 891820489365307460) (lf 140752589668572) (lf 140752589668572)) (lf 3375413)) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377215173) (lf 107764152664132) (lf 125908377215173) (lf 125908377215173)) (lf 17114718415) (lf 3424633)) (node (node (lf 15503581351) (lf 1008908580776837178) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 103365100027918) (lf 184724396580942) (lf 184724396580942)) (lf 8389615723) (lf 1035911486507892760))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 2023609) (lf 9298167925027583557696) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 1933488) (lf 1810525) (lf 1810525)) (lf 17249018081)) (node (node (lf 46732801187861) (lf 1144021520621748288) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1071941381091909658) (lf 4228341791) (lf 4228341791)) (node (lf 134705543946405) (lf 891820490975920196) (lf 134705543946405) (lf 134705543946405)) (lf 3522881)) (node (node (lf 121508719730843) (lf 1117019164512288870) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489704943750) (lf 1062927586511929352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007267) (lf 3506559)) (node (node (lf 828759099802173576) (lf 139651399680126) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 117112149942421) (lf 1062934184387100692) (lf 117112149942421) (lf 117112149942421)) (lf 14020102025499227619420) (lf 864776899690758172))) (node (node (node (lf 110511187370119) (lf 109964250480692) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543129) (lf 1144050658216755320) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344028) (lf 130855037943876) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3227913)) (node (node (lf 7822230220957885309060) (lf 139651399532611) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581121) (lf 655411) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 1153043558988234832) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178833)) (node (node (lf 122608365592719) (lf 109961632940060) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925327) (lf 122054918258696) (lf 1925327) (lf 1925327)) (lf 8121131093) (lf 107215269789760)) (node (node (lf 1071961176731410598) (lf 1135043455203901560) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134471) (lf 990882087907852308) (lf 14430134471) (lf 14430134471)) (lf 139104664527069) (lf 1144021518205829148)))) (node (node (node (node (lf 1138823) (lf 1144021518340046878) (lf 1138823) (lf 1138823)) (node (lf 417811) (lf 9371909845535072895004) (lf 417811) (lf 417811)) (node (lf 14295834777) (lf 12617728026) (lf 14295834777) (lf 14295834777)) (lf 9445881521099734106334)) (node (node (lf 1216014783430770703) (lf 109964250529850) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001394393243) (lf 12013649934) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 15973843054) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162395)) (node (node (lf 10268893333) (lf 1035945571368353878) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 135805659283566) (lf 565315) (lf 565315)) (lf 139104127590605) (lf 3514795)) (node (node (lf 1026919682362613892) (lf 1116985076229275688) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7449862223) (lf 84671925010446) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 878304192119652376))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 1135017068535447592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586587) (lf 1343568) (lf 6107586587) (lf 6107586587)) (lf 17249067261)) (node (node (lf 1812111379) (lf 963877535526600768) (lf 1812111379) (lf 1812111379)) (node (lf 864795044787683484) (lf 135805524934676) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15504023779) (lf 130857722740846) (lf 15504023779) (lf 15504023779)) (lf 3522869)) (node (node (lf 8043492070650799079562) (lf 1144037459983581280) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412634141899923931268) (lf 120952453726259) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960177) (lf 3539321)) (node (node (lf 2751782921) (lf 109964048859200) (lf 2751782921) (lf 2751782921)) (node (lf 14295916691) (lf 129753379094542) (lf 14295916691) (lf 14295916691)) (lf 16980599019) (lf 1134990678310223896))) (node (node (node (lf 11208351879) (lf 954870335063883822) (lf 11208351879) (lf 11208351879)) (node (lf 1564823) (lf 1144031966519083094) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 13289095238) (lf 53332555767837) (lf 53332555767837)) (lf 3162371)) (node (node (lf 99516071190675) (lf 117661167542358) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341855) (lf 1441843) (lf 8523341855) (lf 8523341855)) (node (lf 1099004218327990436) (lf 1071965575582695494) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227973)) (node (node (lf 120958896808090) (lf 1144040762276560998) (lf 120958896808090) (lf 120958896808090)) (node (lf 13490495625) (lf 846758102933078024) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 85771571781660)) (node (node (lf 876579) (lf 1144030863249358932) (lf 876579) (lf 876579)) (node (lf 16443416773) (lf 12617678868) (lf 16443416773) (lf 16443416773)) (lf 141304224768237) (lf 954870333855924252))) (node (node (node (lf 92919001391241) (lf 963877534721294388) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639513) (lf 9298276029010826690656) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 122059079008326) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 5838725143) (lf 1008922874092453972) (lf 5838725143) (lf 5838725143)) (node (lf 1441222253865320504) (lf 14765416540) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 8121016361) (lf 3293521)) (node (node (lf 999903581552459918) (lf 1035913685866692636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1925339) (lf 96768030212104) (lf 1925339) (lf 1925339)) (lf 8389566517) (lf 117660831580246)) (node (node (lf 1071961176664227982) (lf 1144024266716463128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 1071953478270435348) (lf 122609976631495) (lf 122609976631495)) (lf 9445872513900345131228) (lf 864777999202385950)))) (node (node (node (node (lf 1204363) (lf 878300894658461736) (lf 1204363) (lf 1204363)) (node (lf 1466515) (lf 8486529180390187106332) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 120956614574106) (lf 16711950489) (lf 16711950489)) (lf 2105473)) (node (node (lf 6420178585566483398790) (lf 1008908580441292858) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1126003273486450842) (lf 990869989521514510) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 11812503632) (lf 53332690051153) (lf 53332690051153)) (lf 3359007)) (node (node (lf 12416393365) (lf 1135024763170685014) (lf 12416393365) (lf 12416393365)) (node (lf 1728707) (lf 122057602613299) (lf 1728707) (lf 1728707)) (lf 13503584176538450182222) (lf 3482023)) (node (node (lf 6912598055) (lf 109962840899630) (lf 6912598055) (lf 6912598055)) (node (lf 16040714439) (lf 107761669537806) (lf 16040714439) (lf 16040714439)) (lf 2023639) (lf 109964250251288))) (node (node (node (lf 11074183301) (lf 1116985075893731368) (lf 11074183301) (lf 11074183301)) (node (lf 466967) (lf 1117002670428586030) (lf 466967) (lf 466967)) (node (lf 16846135515) (lf 15973253230) (lf 16846135515) (lf 16846135515)) (lf 17249067233)) (node (node (lf 14161240211) (lf 1026927930309902400) (lf 14161240211) (lf 14161240211)) (node (lf 1135011022429913244) (lf 12013748250) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 990900781484572742) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 1286173) (lf 1035953271707844708) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 130849266335795) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15973843120) (lf 3391869)) (node (node (lf 97318121824393) (lf 1144019868133081152) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 1062958373240619022) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816731) (lf 711654512359882780))) (node (node (node (lf 7305658333200028598407) (lf 1116999921649516590) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2023575) (lf 1144037464077221984) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669852) (lf 1933500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3318163)) (node (node (lf 99516071190661) (lf 125357748936804) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114341567) (lf 1540147) (lf 17114341567) (lf 17114341567)) (node (lf 6913024071) (lf 999907975236288582) (lf 6913024071) (lf 6913024071)) (lf 3162439)) (node (node (lf 52228882915343) (lf 1144050657881211000) (lf 52228882915343) (lf 52228882915343)) (node (lf 1486246157188972610) (lf 1062934183581794312) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056403) (lf 92368641548328)) (node (node (lf 3154436111) (lf 1026943870007279712) (lf 3154436111) (lf 3154436111)) (node (lf 121510330671253) (lf 120956211920916) (lf 121510330671253) (lf 121510330671253)) (lf 139105067180221) (lf 1026906486276390940))) (node (node (node (lf 6198790635083801870468) (lf 1026927929504596020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16711622837) (lf 9298194966416557129828) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 14764703824) (lf 69825364418591) (lf 69825364418591)) (lf 3162383)) (node (node (lf 10671546515) (lf 1035944471856726100) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744817) (lf 1933491) (lf 141300197744817) (lf 141300197744817)) (lf 909419) (lf 3359063)) (node (node (lf 15235063971) (lf 963857191340261406) (lf 15235063971) (lf 15235063971)) (node (lf 14832738501) (lf 882802293115224072) (lf 14832738501) (lf 14832738501)) (lf 16712114389) (lf 126456924602470)) (node (node (lf 106114751783057) (lf 900812294920142876) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868629) (lf 8117450179329202356244) (lf 16711868629) (lf 16711868629)) (lf 9445872510601273245884) (lf 963857191004717086))))))
set_option maxRecDepth 524288 in
private def p24028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f34147883097e3165c1688830916b023415085bb0b82232431188cc8d270f94011801f06f20efc1268249048e165c34980f5116a23dc2bc80cd1aa615745f8889f0b76351c4998625126d2fc62bc859717e1354e04682a1113e2fc616288308e4319a43908548916b03d4126824907ca22d25a5c6ff1a0122d631588b5169635442da890a9697099c6b448b586e218ac1bc8267116a124c30d8d6a8d270de41b8808d01162fc20bdc24107ca008c1bc8d17082a106c1458285049a09243af82670b320dc4046808b002e05ec1a78b4b0d262fc669f87a70c561eec41fc5b51aa6186a349c249048e099c1088597011a03d434988f7107e3544315811312161a342da866905421ae444c82c504891a4e07a82110af203343494b4b8b2e22c445c8799076615e406680f502221a3434786690cc21bfc37d8d0109420f120bdcd17082a106c14585a7050a093412582490ebe099c110821104821664010800f1ace064c5a5835502f622c43cc8579019a03d4349c693022120e6479868e82f7007c007822101d6099c1f2837906e20234045883901ea13bc248817b17e218ac6b5c90b1ad315e4066889a97e30de41f28371092223dc49b8803019a11fc5f84d678042003c6b184b706a235025a5c3e5003e003c11080eb049a092401081931ace20e45a585290496092430c855d09d52d2e1bc8371011a022c248817b1ad218ac47b8b4b100535a64858815169703345a54d67803e003c11080eb11621e640668b549ac712dc27644ef8a5213ba68bc017001e0a2c042877091e71d0435848b5811a022c0b848758b82186a41fc19d033623fc6af88548ee335543b8483184ce08440db8d13044d1e8e33486b90489090612084051ac509062cc883f0b5220c4121824104fe0a2c14282631a2e105420488f310ea22d43d18579019a08946b2c6b10cc21b2c1784d178b3220fc2d488311a2e23642cc85a905161094142824d049235942cc85a9050a22b42cc85a9049218ac6b3828b0f39359e07988ed0b6a186c24787fa9acb02340458d3f01e6359446488110c5605ec24789609acb18c44564d51920e18c4458490f911218c4434483f8b0220fc0108581001e15f40c9857f0af60de41b4801f121e1024202840d08d603ac46c88d10f3a03345f7845511d1248e3dd86230f6d244e01080170c32186c298852907e63542487c57d0af615342cc875f1226247c6b1890f0c62188c45a892305be13d430c8529122d358e20d88d4906320c420a8d1787fe2352418cd17106223cc20488d09a2f09fc41fc875081221b2418c5791062165441f80cd1a2d35060c684d690631d7c418883f019a15e468bc2631137084444ac10f0d271a4c11286650d6920fe1458285049216643cc87af0f46101441cc7a71a7e18ac3dd85b50a521862418c19d107220c441f8249048e023444d82a10b8216ec4918625123d20fe1248247011a102420288d9112a18ac15085c111d920e614288b5081222b2418c5790422098c16282450d7219a435782228ebf023441f85990ebe20d441c88251a8218ac2bd88470b5216d4123824904c60a2c13f861b0c320a843c8881d08ee14c429488210422206441e82c50b2a067c68b883107fe123c41687f1019a03cc6b0c10f1a230914688868c9a2f165407a82450d7e19943828d01105a105441448398ebe20d42cc808d0042005c14285a90a9a154c2b4857d0af615fc2c08839108620b440e86230422211c16f861b0c320a8423b85310a52208441e81b30b621654259826101e20fcc41883b31a2e34023afc017001e1d7a6afc1af0a5a13ba3afc41f08361d7c0428d549abb15ec2d44d5b85be16d46acc0f90c35355e15981568ac315841304d55811602b207cc37906e2023404580230042005c007849301f205c25acc0ad0f012d462c58238969702340458b4b16b2057c5a84d5382e2124a083c10704c135460d982609a9f05145ef4d4d8cca1a4a6a5c48f02f53526497837906e2231469586310b3625642da86170c320bac2494d478436166c2e085669a8b086411a4239843208e26a1c021001e06426a0c843104a18c441a4d3f8f4e1edc31887989a7b04740424d3b8c62256269cc08b016134de3a486fe83e716d430c41f183e209540f94d3582fa06ca345c71b0d1534ce22081368bff086c14d855504c117f62ff854d0bf934c610d85bb053d136e10d829885ef0b1c17b82451a221b2226ac59d035612ec275431389aa153c26d430f862609241874d2f8b121342321c64305be186a38cc287039d0c1e18382ff04c1197e1f8834889f71b6c27d865f0e311b5e39486d69a5b0a040e7825506150d2e18e834a9a572574497862b118907460d384ee839b073412581d081f303ec07c849306f200aa694c08b0145349e0d784b709d5349641484f711c1348e04580a10146020c040810305ce0a1c67f4d218cf21c2e38d870a8d5b197c3564d1f8a020df2354c73b0d513476223837c9a3701240324d1985060c4268bc5490e0234563a087228dbf1ce436f4d13848a1abc688c7490d71343e0e180829a1b012c04a4d0b8ce6342639c867e9a0f1ce434b4d05847e090c1794d0388aa15d42e747158e2e1c52680c3b307d133fe2ce81a704c133f617282a099f70e9c0534cf9835e13c267bc1a709d529ce2ca859714e527d6132826f13e9) (q (ReplayFast.packedGroup 6 0x25344a8417b811a1d7c0bd81b7110a0844133885d089e1e742e587e5125e1ecc1ea846902a625642bb8631118a0a9445285b104461acc33187430ba51ece3d988850042007c007890301d603340c68bd28fcb1ecc4428211011a022c254846708ca05cc4ac8903101a15dc06680f3044a2d6435845cb90ba1f940bd837906d223942e5846a91cb107447247e58ebe05ec0db888510ba1e74133821108d2240c2bc87e505660ab446288a5058a359411147e582f602343ce875f036e221442e8153018611a44818579089e099c10882250d6a199437e83c50766246c20588e48f3b21740db879d003e003c1ea80ec82ef0b740b8417382e6095c0bb479d82f61f9442e81b7110a0de41b4879d17ae2fc469f847297e322143f2879d17ae0de41b488e5081e34fc238494d896e25323cec0cf01921e74481485d82f6023442e81550fca2f26470895d828e2fb2470c08d17e521760bd885d11c922562cd8d5a90bb030c42e875f02f606dc44282670422023400f800f082e0ff43d980e51236055c07a88e1056625642bb889491c3103c1fe88e090bb1d7c0bd81b717922214133890317e2023400f800f01da055c4ae895905660ab445280eb081610746a48d2b0a6221725f8c08d02aa1f940678cfd17e1257644289030af20844046801f001e25740aa80c301d610742058225125e246c35a84550766199437e83c4979305ec472495d9206221400f800f0fca03b4067845b17e12536010800f1a8125062c1851109a215742fb48e1925e23146958d490c6214a44ac894d0b6a16142fb851109ea2502364c2eb11c109065e4814517f506de4ae817b1a2e1f9447282410ebe02340a98b2905520abc20e8403114a23143d9891b042609b4162859701ea0bc436486cd0cd2198c35c8691048a06dc089495d82f6345c3f288e50482240c3af808b0186036c3d982731ab2113c0a8895d0806119c48d8959076603d42ba83c50df62d66330868f022201845ac495d86f20da4010800f08d6161c4ae8d2b1ad316d42fc8511032230c24aec92f06f20dc413c830d05be0b744ae8497101a11f462e4d598ebe05ec68b87e501b61ecc47282411ab2240a6b3c5870bf53566139808d02ae0ad415482af12b2229446282c50c6224bc20184af123611dc2cb80f51a021c1c1788d538cce1b3a68bc17b11ca0904481837906d2007c007813f1a2e039c20e892f08da115c62d8d4b845e30e268bc13f02f62394120890306f20da468b846d08e610743d980cb1a95354610580b09a972f5c69fc5f517c5345e0bd88e50482240c67e8bec97e302345f84cfd811a115c497841d0f66032c5f9cd4f17892fc66a78bcc97db02345ef8141183d2ca61bc8369011a05540a982b508d5248e25b84d0921f1cc4348424182f6090420788e491f70b6414c424182f6090448d83fd11c921760ea885c91c3023404581031a9521f613c858d0432008400788e0848305ec497837906e20f94120859b09222574695862308f225641588b28848305ec497858d04321d7c010800f048209e443e895d0c462564470c2b1046a08dc1ea88b58bfa14440c8487d87ca022c16f85cb10fa18642e088a503aa217410081f090fb10ac16f83710046005c2948531069e217443e82a303aa229243ec2790b1a086400b800f061608dc10583d9107f01fc1ac424187ca24bc2c68219118a34ac6a4863112b209043cec7b30b97105c47242418a6221741638529129a06742da83e506e2008c00b834f04da165c046810901ea10ac12081130d1a19a435c8cfd048a084c4524241811601843c080af06b214dc1e885f682f705ec1478241082a21b2120c28f02f609041f285990ebe0de41b8808d0116172c43c879d0afa16a4124824d050a21a4487862b107e22323cec28f10f20f94011801f06f20efc2cc837b004221f43ce85a9048e09241428869121e18ac44685b50ace186429484bc8f3b16642a6857b121e2224311888d05be186429484f51101172e147841b10d90a3e2cc858104fe16a20bdc24107ca16643af83710046008400f8017001e08840bd85a90a9e15f42bf8193051e107c20d80eb0692234446e879d019a13d44708bf317d214dc274428f80420884007859902f616a42be81930afe15ec2b4854d0ebe090414785cb116a241c47d862312160b7c30c852909ea23fa45ac75f048216640bd85a90ad215f42bd857f0042088400781930b960a3c1b4837908d6153413383e5003e248c4a2862312920b7c30d80f901d622d43d5492386d20de423583e50b32248c21088e90c4623b416f8d589247099c110801f001e03ac45a892305be186427a8b4b8a521eba45ac2110b2e03d4066822717de1abc25086691695172e1b4837908d6008c007833b04ce08841088597003e23dc49389330766236421080eb0f4e03341138bef17da1abc2e584c10e410a3e1338211051e23dc11186b10cc21a3c46c84211a7e03d4349c0cd021d0a3e14782670c6235443498d3f084223a2349c21101ea033444a428f86d20de4235800f0442007c45888b911921154456842101d634fc0668bee82f71d7c11082410b2e0f942cc837906e20234045801f001e091c124824d050a169c1458d1708361054075817b0d2622c445c87990af2033407a88b511222fc4466883f116215e445c837906d2023423588c908aa) (ReplayFast.packedGroup 6 0x11a62ce8d62859b103c47642ad820e05640bd82ad059a13bc20784690c5223b2277c08d003e003c07380eb056a055a234c40f11590b3615682cd011a05543148bc90fd90ab6046808b003e003c254846708c605cc07382ad0c521eec3f6890b05e22052156c01f001e039c046808b02e61f3c458879905e21fda083c15902f6041c15642f18196077a166c08d02aa2f243e7416390e222943e3410790f216d42cd801f001e041c254846708c6186c30b80e705ca0ba4294816308d20bc40ef82cd0f96032c44c42cd859a032c0ea8854859b13dc3f041df811a022c5c98be102be2f120b1c01f001e039c046879110421fc43e0882d024e032c5e24107820e21e42da859b0b22022c16682c305ca0ba4321861708ee12242778791104220643f882770ffe084c0b186690d1a044c03080ad041a15020b1c69f0d72058c0ef824489df0b34321810709dd190e30a84ae89df0ba412a859b011613dc27c85410a7a144410688dd127a02b41aa84ee859b041c43c85b50b36164443486190c3614a4298847709121a4413b87ff0c860b3410888030b0e17dc29b8ad68c8702340458825104220643f8883d04260b140cf82450d721af433486630d1a1a84089810f02c201840618127015a05543ab410790f216d416f87a710d2041c4258820820f166c32184890f4e0b7c43484770c3214a434887ff04ee0b341078211020e09e440142cd8b2213dc42d88a3122e066c16682450d7e19943828d0111fe103c69247af8e921caa156c89f05591a463c8846989ee1eba178c4f710110ab60bd808b08d2210c3db88c9055a01840568784855b09d4156859b02261a4427b84f90cc625444a286cd0a520bc4693886088d305ec31788250b3611a427b84f90aba22b446088bd0a52349c2a084e9041a0d546aa48a98f0a18bc3b642f1858e0bc244fc89f11521e9c3b148d98622092c0f6489f913e22a60458d50914b032c470489f85be21a4440c1d50ed521e6046808b091a05ca083c59b003e005c30c861b12261d7c246810690d3023410d85c10541213606488e08fff03d407987fe855b03d4079891f0d9220420acc17b02b2219c1568343919a18cc49b42ad82f605642e582ad0b42213441a84f9068623644938427065e250242ec6cd0e5f1cc4397484d82f6172c2da86330bf72094234c59b09ee13e446088bd061714a425b84eb04aa18620acc2ad02f605641858831109a18b42fd88310f4e21840ac84690fd20a940ea88a8909b05ec18588310f3a0ab40ac85a1109a13e41a188d9124e109c2c4832f036d213641885fb854609e42fd43438b3613dc27c88d91256249c29484b7068613a2418c831126e188449948318c5a189c4b045fb8bf618b445487a703aa21823d3c08b040221722fdc2df0bf51d7e01080170a5214c40d945fb90d20c42234c13f0f3a0564010801f001e0634072875f057e11a42fd82d90b36170430c430b82f60ab40ac8021001e0acc158818d061620c4234c00f003e039442688810c4e1e9c234887891031eec4468469819211a2426c7db0c4e1fb2418c00f003e03942cd82df0b6a186441885fb09ee14a43f048318a52200e27b88808bf713dc23480c9169511a60468bef028a2f1a185c17b055a056415388350c4e211c16f85b5109905660468021001e11a431686270616210c42385fd0bf614440ac819110621f02185c4690c5a189c010800f1006227c16f88a50fd222e41858279031a20c245cc20b0f0920c60468830914b166c2fe85b50a22186429484f709f224f244fc08d0042003c3f689610bfa14440c88831995205146134803811a055a2fdc01f001e16d42fd85850b0e03aa234c869061d0ab60bd837906d2007c007846908da11ac156815101d6161c401830f04f20c3416f883110d3082c3bc48318c4e20361058788900700840078867100618cc6b488cc9007219c010800f1ad224da156c17b08d20da41bc846b08da0234010800f02a62ca415982ad0bea063443388030c6621a44588799019a2f4a401c021001e06342d08427085a164441a88f70f4e24dc44f8879117220342b786c9019a0b141ab880316f603cc4184891822622166a687348477086411d446982f60f1c1ea83d107a611a2433c6270c5222e242ec53103e1213641088470b361864298884b83aa2062399c08d043623ea38fc20b0ead1a96352871f0e651eae10c8279046d11a6234808d06d20de40a984711a62022c010800f0f56086411d823703220924126827902e2212c3138633119a16d42fcc5110bf1212e04687db113e200c0938c168f570084007818d186111a6010800f0f6611a42f085f50f561e4441a87c10c662094158881d0fbf06343f247ab86f6008c01087ab04320ac415587df117218a449b859b0ace212c11c82490c3214a418984bc909700840078191096e13dc49547df8432008400786270c662334448859b0ace1f7c11c8191096e13dc46047df8b36092430c853103aa21323d5c021001e063440686330f5621a415387de901b13e418989268fbf189c3d58867111a166c16f86190a62075442547ab89f20c4c3ef87ab0fcb03245e947b386f20da423885cb0f3a0abc0db479d906a18b4421475f90f218b444446b391e61cb22e5c5cb126618bc45c45cb8c5a18cc46441b789ee13e40db862d124e253449541b7928a))) (q (ReplayFast.packedGroup 6 0x183e33e86c70df10a66171829887e71ca433742258f0218b43bc41cd845e07320bbc1770ca634e462987a7044a0c4416c88810ec508960bb8d39044a0a143c48784844b089416f88790c1e1d6a0bbc08b0162022c5cd808d182a0fcc0af8c4d02ee089416f860f811a3054010800f01161dac0938c430eae0abc0ea8763185e185c0c643f381162e6c046875b02e61d7c36781770c1e1d8c0f08c5082ef0de404683710116125c24883f302ed1ece16f864106211ebe203849a8f131e0431087888f4f022c16d88d88523084c09382908f3b084c148475f811a022c3af474980ee02aa3a3c7490e8d1e662e588c48f2310d40af812a8ee3095c18846d58e761b52367c08d01161b3a3afc2dd062209340b84753816e023c095871f9a0e19ca37fc08f064e1bee33e86c70db91b3e17381ed04b605c2364c6e30e521a0a361c6cf0da21d1235ec11d01010c2e045830a8d731d2436146b7841202c2358c14517951a863e281d50f951a7e0a28b5c868716d41a182f08d231db43c086290f1119a60d384ec8c872f243ab4617834607e40f645fb8b3235722fcc1cb04aa0c422d4c3f1092511961e3856683ef0ba429881a303ed0c2e03d80aa846b16641448d5c83bf160c2fc41b784aa09240e7417b836e34aa0b1c599051216a2083c5990b5103c63d786fe81bb05ec11a86330c4e037408380f101160c2c0ef884709ee13e44768955129212dc2c1851109a20d5c056816283bf0a0c16f81df05660c320efc28306f20da42cd889505be16d420086c90c320c440ef846d068714dc2fb430b868606da11ac0dd020e05ec010800f106a08d427b84f91256249c25b85830a2206342694235820e03c406e830b05060de41b48021001e08642c3866310fa0ac406d823508da22d2185c17b020e20d406e81b70b6a166c27b84f912560c2c49343438b6a17ea0dbc8670685058e3bc86270f1103e6010800f032208e206ec0f102c605ec08380dd01f206dc2e5883105be21a43d3859b05060de41b8808d0116008400b830d02e20afc10c826103661d7c30e8619092615741f884e8836f045c5e4415786d2008c007840108160cd207cc7db0c5a1fa206ec16302f6041c2e5883105be166c07882830f3a0da4046808b00460084007815702aa0c4415780dd022e06340b881df036e0cec19a840b01f2186c30e855d0a6e134a0efc59b06f20dc42a685530c36244c249416382f6041c2e5883105be03c4141837906d211ac1e883d30f660c32083c0f102f6023420e810703be055423384650c86058a232c08d02a61dc400b800f010634e410582b9115a18a43178961044b0b9443441df811a022c0ef8173080e107420980c301b608942b7857110e10896414861710da0dc400b80230692164410882250d5e19a435c84f91a4a23543fd88dd0b3a358c07b8d5f03320914169885083bf101c20e8413011a12a40aa80c301b6045c468856f08ca1abc33486ff03be2352333c6670d6d185e13a826b10391196414886d04ea0b36108822483bf11dc2c8808d0116340407b87fb091a05c447682dd0599041e078841d0fa6041c078841d03be04743b842f18b3616d430b42cd8c5222b20efc08d01162384254817303be1fea156c55d09a1058e474862f115905663a086fa820f03c420e81070fa605040ac808d182e17d4611410781e21074209817b06d20de4239800f00460cd4083862f0c4205643f687cf05060b7c38f831082b3030c4ae410786d20de423989070fd2030c0468bed0786050c60c40f182f6056408380f102c60bc416686290c42232415684650fd20de41b4890708e62292232c08d0116055432184a908ca22240b98907019a077c40842cd82c6258431788cd059a242c34880cd0196223432187ec8d230234045869102aa12a40b981df10291a461bc836908e623843f64643811a0abc0a942f182f6041c0788159003e003c17889610c5e233432182cd01ce0abc406830e8cc322140884643803e003c16680ea85e305ec0788159003e003c314862111920bc415680ea85e3007c00782ad01ce0abc45c830e855b103c47441638f6e18843dd40f1855a03c40458d510ea503c615682f10cc603c403081590c860234045869102c612a405681730ece03240ef875a82c70564156864301e21a4417886630cc221340b1469180c2022c05687568cc30ab4178866302b2190c207886d109a1f4a178c159055a190c00f800f01ca0ab40ac801f001e190c43e80e681e305ec13b82ad02b2007c00782f10c8603c406180e501ce0444158827907f60c3416e87fe81e30564156817b04ee0bc4321808d0116198c330811101e203cc34881770f7d1a46046808b002e003c4708b53095202140b984030ffd19860ac82ad02f609dc1788643020e0234045866105ba05c407881128cc309dc1bc83710cc21f1c06687d508c60fec332c49b095d198606487f509df03cc08942f182f60ab40ac868f0cc21ac4277856f078209dc00f800f0c86039c33183c1003e003c073808d011619942548173044e1f1c17887f48ccb0f040b182278422033411344ef855a056427786650c87119c32146658116007c00b800f01ce1f54331887101922d4c6a8807e8cc7086415882790b0e08da277c2ad02b2118c2778643811a355a277c40f0fa6103c231801f001e21f4072884d10d9) (q (ReplayFast.packedGroup 6 0x170c14d4951830e00aa116c4ad08d5047e08f822c9053015402b82608873059c4144437886e10e41e286e78dfa1b9a1f4c3b307d20f140ac8700929b01044a4c38107b20cd208bc11f022e0982493c31d124d1fee08e87fa928b00e469e49418076020404281c3016124f602e8260926f00e41ea811d01cd0fb61f683be9267024c685808e91a3140404688d0925f0b8c368492b808e018a48bc917011d249e28088548df71bec45c46798d1619e248fc1830055246e072858d01cd245e37d832891ff141428185668f230e0c47f40b7816e05043c84913904a159c282837c8e1f1b94387490b86360e041be490789fe1b9247fc5190bd2150240ac381102920f60128190902b133440a46c9907a08da077c39509c607841a086c9110103a6077801101d1143e1c184cb098a23fa197c38109861324197882508e6143c1be49038892159a40cc5ef0bba209440c856691ff2094238846d0bba119247bc8f7011d23ee0a383c30dfd23de33b83f300c523b602184cd108d23a619b833506fa130c26483b5088a159a0a1c03d028523961c08353099a21f2470c3c3064d237602184cd067522d625b84ea912b0e6c44a469b872622d21ebc3d906750d7e34d835e8793141428183c907ae159a46cc4330259233601e83d91199050e1a98053010104ae05b81430255235600c808091a30e8c68e48cd86ae0cd2464c053005523161f883468cfb10c433e48c182fa00aa45ec3cf0acd133e26384cf0acd22e61e1832a916b138c1a048b18076070c03f48ad817204da452c02f011d228e1bf804107be0cea44fc047012522661cf8348912b011c0f08094911b011c04a48898d86173a3ffc3a100b2029a3fdc0b901cd1fc62e082e505351d060af8791000e024a39fc02501c91cee0df81c704c11ce61d08059014113ee18b84fa8e5301346914727871220c2392c38907590d0e31b834281f309e407c461587461852391c1411a9d197e1ce865e864f0c5c193432b862e0caa192c31706490ca618b832887cf165c1f343e98b2e0fa238bc5971a01168e2c885a287d7165c1f546098b261822302c5930c09182e2c9860a8c0f164c303434186320d02111c21104450cfe18c833e8da3086c3f846c78ffe0e243fd46958da21a52343c6c70d0d1b9639d86e48cb31cec32c47058e2e1c1237ec7170df91a7638b869c8e1b1d0439146eb8e821cfa32dc7290cb51b8e39486e28cbb1ce432e46578e72195a374c7390e19152639385488dcf1c942a4435f8dd20d7a372c6e706bd1afe375835e8cbb1b941af42458d7e0912005c65d0015196632c800a8cb7196c00546578cae002a442c08d011605ca440c3951a1921f601e83368ec70c6c3b1430b84120c2a334c59d0cd107ce2cd81f290f3023469948758b3a349a0e8c59d03a104e60468138826b023409a413b811a04ea09ec08d02790d3e18e834e868f0c741a3409f8116027a438c08b19f5029e04580a690db09c44fa42a184360a8214fc21b053d18662cd8618826f023409b43bf863e0efa19ac31b066918762cd861c8183087c0604237843208da276c59d09d921a62ce8cf889e3167427844e98b3a13a23dfc59d19ed13ae2ce84ea869b0c741a64349863a0d2225ec32109790cce18d833286770c6c19d433986360ce219bc31b066d060610e8180814b022c05240a1811602821fcc59f07f1028e1d380a28ab7156c3df449986361262433c6450469037630f80dc90c31644539485b878211b242ac39f06f9209621f882490a30c741a884988fc30dfc3f045a9873a16a2426c36106da11b2425c1e31a691c760f182608e231c4438e484786fe0c6c1e8833a8a47180c2914843807a0dfc18d83d106ae0cd241ec03f0321013e027805104c120d601a8088906300bc04446718d8e19c2044c3ad0de219d40474087810e0034044482d86360dfc1e8804306691aee02487b6832f09142a48d150d75063e0cb8013031d028e045805703d2028a414c16504c1209621e85668fff1ffc1c8839319d91b0612286d10d811a6639d869890430094075481d98b6051460b46758e7619d240cc31f06f9205618d8043066d1f2e04687ca902322ec4678627118d16fe2df861a901b013401c807e901326fc4dc862713750a7610d829c8e471c8c2a446a38e2e1a8a034c7090de1019e1e08472800301a400080668e630344344c7290d111a5e34b87390da51c0e39887028537086c14d45078a12141c2b34803801a006c0c847ff8ff633841cb8cde8ff70e341c58ce88fef009c1be47f58212039a30ac615092d1fc62dd829a8fdb0c842b347e985060c22116c22d01d51f861e8846c8e131cec38447d58876125a3e9c04d01691f3e04680b91a651f2e05c8447026d1f1e2cf859b09351f161b283610f83167c2cd84908f7f094c2b284ea89f713ec194475382821d4a3ddc4a518f91ede01780648e37039c15780ea8d371c6c34d45db8bb6179c2b347a783da14ca3ccc36306d21e2610f821d00551bfe01a86fe893301041bf83df0669125624c836d092914be1b783770925149e297852706f91dae2cd82e510e9186e2cd861a8ec700f41ab833885130a240e7475f8432036c13e82368533086c14c467f80c619fc39c866a8b971e642e58d3b125d1bb60a28c4a8d9f0de41b483d508e519f6376835e8cdf1b5437846178756) (ReplayFast.packedGroup 6 0x386630e876b05be0af270bcc1702be317270ac5b10b9d384e23d81149c23033c22b8d9e92c31634070896081f3163407080f89c1f09dc2fb4e0d8dd6340a705c41901c938262bb82cc8d8709c42b585b105e61b0c2e64e0784f238162c38d44985b30b40a08c049b5f15c46d74e0383860642700c2e90c3937fe3128dfd8b5a18226fdc5a30b9e37e6375872c9bef1c4437b83ae99a715ac6694df58bda11c26f9c27b0b16062411c4df1897e245a6f7c2dd061909fe13f82369bdb09fc2c08d448f57163407187aa8013002404a4deb8ef61de40154bf18e222fc235ec0390d7937a62be81629bcf17cc2b34d8d87323632683cd091a0d3796140831080cb012403287249bc702d468d4de189e6265a6e4c0590dee3724388835d0a3d23161ce88c49b530fc46d44ddf80961a6a6eec3750055118623083a89a7f079c69f4ddb803613541a54dd980a60d2a6ebc4b709d111461c78047075a019622880649bab342444a4dd38cea355a6e8c22f0319373e0a587ca9b5713fc6d54dcd899613142b34dcb874a028230bc6171aad37261d086f70dde1c443748483090205741f280a7069e077426e85249b4b127c6d24dc784d60b325bcc38d11c219bc5bc46c184260b3c360434180621bc437786f30daa1b7c1f98341065137161c683ae8fef023422582970fed370e0c8818f02fe08c42b34dc180620c9a6dfc035064d36f61c183770a1a11ca42dc13f10b536ee33880009b73344c6854db7863a0d4432f4db5863a197a6d9c43b03af0e0c0eb469384d21a4a08ac0f70e2d043608a823f021936c62d686049b5f09ac2d14a91805e2a4249ec05b1279183e019808f0c1e1c926d6c25b039d0a1e03b8287024536ae301851e9973011c1c7806307e632e26d4c43b073a12426d3c047071e19cc33b8d0907e6025404980651af603cc169819b04e63582548c047071e2a440314821807e20840ca4da587160eaa6d1c07901693686105830e9b3f0ecc1e24d9d85ba366237ac6f50755215630b808e89670c7442a41978966065a6cdc05907420d226ccc2830619365e20383489b2b25e46c9c97509f2259a3fbc7f7027536461a88332872b0dfc01e833a867f0e5419f4d8f871e0eaa6c6c15f113d362e27989c89b1317d42f984d09b0f054407445f78ade168a231c4630b0a17da6c2c48d1b070bac30e4d8184aa069c188820b010535fe267804306750fa623d83e89ae703846b94d7d865219bc1d54d7b8062018a33fc38f008e19fc04a4d798bda11ba683c6ef07591d066838d0907321d0248bc035122d35de080802a9aeb16742cd85329ae7163411c4d718b5a34542e78d6f8dd61d2a6b6c6670a9135ae23c87169ad31d1c3894d65871e0eb26b1c6b90e79357e02380649abb016c1a54d5b807e0392242c15d07ca1212690c1471aae348422f4d5980a60d2223ac43107161b921ffc3ff069111be237836508e92d2e17381ee867f012c19f4729807a0d4c394412b886604aa115c16702ca2d2a08dc11b045603926abc033028e023a6aac049067d354633783269a9f05146a4c035011d3506040808301f61cea69fc3a71a5134f61aa8085081a0d2269dc28f031934ce29681af09d516e62238138835300ac3c481a904c116de2db85b906f925260208351129134c6289832d09a134ae16a86069a4f003400d81948b6716cc3ce4d238aea116c2e74d1d855e0c3268dc059074234a268ac5ad0c0d342e2ba826f044d335e3128cd585960bca531c5290c39298616482f28a4f149c30c4a35856a1d7a519c0f30d2528c65308a35146613cc5184a6194c613e427b8a6094c7299c27a8a6299a718bc138885d8b4621741794cb98de60eb2653c5b50c352fe621d83a306f92e2641285dd08d52e1e1c683ac970b01245bec69b018a1c925bcc4a50751075e25681d69103078434088808a5f0dbc297849105d618625abc37708d922f61f088bc952311441d54a8f888204ea32dc65b0ced29d637883aa908f141428183dd079a159a37cc6870df1118632e86ee88a319c437c43419a160d02044c3590112010c618408986b202241ec8d150675075e2f4846a818b1b8c379408986b231640628cd519722fe40198ca7099a14dc4238cd719a60e340a38088818b31641c48359018a2a445ab8b7d170e2a3c5bc84cd108e0cec5c283c10792051c28c853b0b922e2425283a900d301a423040c598b20e2418c802f00921c9c39286f10dde1bcc36f83f306821aec03184f509ee114437281d70cb203145eb445186b23454423833b081e105453a845118b5345e1d284929a2b317c2668c309a1b10cc3724d0b89ea346a680c44702f11f2e0b487ca901b04744064cfd8726241a67dc71d02db05b40504cf9896e159a67bc44508862fb2676c04b072a024a674c3f506911fd6018832700c60f043fa492f827624bc09b47298742014c1a5872906913386029831d06aa197a66fc25b03dd309e2e082e50c31238601b88e097e313fc2904bef889611245f6c4c30992159a5e5c3d106a20cd25e3c1ab097606025a5c04d01521c7439d8b4a96b312a42354b4b82362032594c12102320982539c58309a527d61cb865c8e3b028438e8d2893730efc2b3496184fa08da0f4c1e903d609824aec04d015222c24acc16d02de098238ec2e70e39255601d804d0152343a2e1c37d0276)))) (q (q (ReplayFast.packedGroup 6 0x112c48140678cea019a1d8c66f07611ab61b286ab86ee1462005c00b15ad019e3788da48017002c54a806715bd11d61f7856682530054014818c80cf14dc094806683b70e940534067806a0c5c5818a8915a22bbc23a84ff03b60e3437883830bea19d436a86e5011e370421780668d5308a40c7467b86c20dbc28c465f8b163512291c54d0aba135a27ec2f1069d076e5448aef15ea076c38f803f157a02e40a5865f0f96370455c8afa86870f1c239432b82aa0ada178c59f02060982115c2b9025e0b0210bc2791bdd085627184a31bee34f2107c3970a45076e10b8af48253002c54a81db0a76083c09483a1074a31645c386f70e22318c5928b2709c634f2094c20f0a7602a402681db0252084c10880a11a520b9c0fe8c59045617740ef86d1136226944c5828f09f226ca107cd3f1656076e0948383001600d42fa853703b62c0c54e8b8702361bc425f86750daa1464047832706ee019a0edc53b0a6e04a42fa8383006a02a40ed838706da0dbc1d083a50a3212fc5518215041e2d0c59e8603122e04fc238847305e2103c4e7420f806a083a10acb3f041f291439241db8152013409485f5041e084c10a8035014234a40ee8201152608ac54184ff03b61ab433d808f027e2c3c160895d045203ec38e422b83ba0e0c1098215062e0e341158519097e13fc0ed86ad065610bc35f422b83ba0e0c109821509fa0ddc0ed86ab0d5a1b5c33d86f70f9e12741d8412995be002c54a812915ea14dc398871f04560dbc58183430a3212fc54f8aee86870e941d080a90a6e08442f8834309fe1aa44ce8aad15562ad45c38e210ddd2676026803913391aa65658ac71c421bbc354499d86da0dac045814b017222b4015813b013a135415589a9133a14744d54ab98cde369254fc035023504a61b0800b0a6e04a41158a94950b08bc0c7422b8e621c7c1098215009a02a41158d2903ba13fc0ed86ad0dee11d2354cb87159104a61b08213042a04a454f8b47009a02a427f8b871a521bc40ee86a8845702a402680a11a7e083c5428ab904562b3a178c2f11c3135ce2bc8e109a9f15cc2e646c38c5e1b0a69ec3971b5534760298d3c946709a45194b378ae6088a47dc2791a3922e618b88fa806f00dc45c4b35859637fa58dc5711b8d16ce16885b287db110c1f64b19874a05bc17480a68f570abc3d54ac58562381a53ac27d1ae528d62c38a3482530e0c59b400b825212fc005803515862c623fac66f1ac904a656f800b0fea17d41c18213042a146427e8501160607840ed86ad0dee2e1c58c400b8252002a195c0350d561ab436b867b0656019c6a4412982521404581837709fa2b7c2fa8383006a084c10a81e103b61aac35686d70cf6352409f847307820c9a033c13f00cd04a656f85f5070600d418b8213042a146425f853716060e6c0f084ff03b61aac35686d70cf61a1435f832b1a92025c09483c11c5e29d2354c6a903b52b0e1c78aa093e712fc08d49bf93e226fc31789f295472cd4550ca4507591b26364818e952714dc5814a7582362b22522c66f0651002e0058af48feb002c58d46578bea38ba08dc3290cde2e1a005c00b0dae1bcc08d8b0308eb2e1c57742178e622a8a005cd4f0cae002c67082170e622ab210bc11b16060e6c3988ab509fe127c18b847514e9002e00582170e622aaa005c035155a2cd40a3804b0015195e5778d4f023a1c7c6a78039006a0c9c6b283c10de219d46a4813f01ce03a405c86568cd7162c268465f878203b41178ade8cb700fc3fa411b806a19ac398871f15de353c10b811b158e2a8418e80530cbe04745658da50de219d436a8d49064e04fc1e080e90caf2b141178ac282371cc45518aef042e353c33586570236352433a86f11b4a2b9c6da8afa823702e401c820f042604fc56f8ae7023604744a2831d073e0d2432f80e706960fd457d83fb19fe127c1498a448caf014c5734217871e00d418b8217042a012c32b865b0da61bbc54983269a9f2bbc1c78035062e085c10a8e3f0cae196c36986ef15123704549c4570755236608e89408e3f05146a7871f11b119ae71b866b028a051c09f8035062e085c10a8aef152636fc1e084571b1e1bc432c804b1c7638e43fdc0390ff52a4e10b82150da6195c0258e3c8cd705140a3813f006a0c5c10b82151c7e195c33586d30dde36fc22b8d8f155a2b2454980b90fea00fc5874e37862e38dc32d8e3f808e2a2271bce371c7b0d545734e3b86aa2aaa71cc355158d236610b821311b138de18b804b0cb7085c10a80350cb63522701c03b1c0538d605c8ddb00551efe25b87be9ba30d544a24731806a085c1088d5707861cc242dc03f1ba11bee01a86fb1aad1cc60a387310ced1f3e6df885b1a911a2e18b86fe8017085c10a83170f9e1a2c00547cf842e08441e180d0829b05343e74e3386a621f26bdc0491af538c61c185f51c5e05d45acc43b16b138be220814f08e534862188d209a1f00ec6874e2d96520212715c36d014138a606b802a8e431c84713c73d0b9d38961be87ed863e1fb21adc35b0755388e02c8db69c430c6421883910cb91bd6246861a87af01041eb445f88be0e2c38586f491bb0e0446e4e1f807a0d4c19a4bcb86fe2f2a70ec399012534fe02680a91a7d386e05c813491830c7402e88c089a7135c1c084d286630cc4268838307c5) (q (ReplayFast.packedGroup 6 0x9820e3c5f50706071a10ac0350cea1b540478329064e04fc44641c79c5e103c6b0412b842a02a410681c3101a00ec724895d03ca078c0958d3f075214ec0e3838716522cac4d843a9838600ec724895d03ca078c5708b28842b08340fe8c37186208340f2812b1a7e14ec40682150aca30e4729835515260ea437886d51685159602680a9074a02840b6853b1a7e022c1c1843b070e12a4718807f07fa0054248837d0a0a186210ac355186e2a4c10a43878bea0e0c0268119082e2cf47188e2a841b0e1c10681c3187908361c380a9009a34a41b6836b06c2027c68d812b064634fc10682dd1882257401d8ab901f6203429e89ab0c960c144258b3d17fa159445c8b449883340465543879882070c054804d1a520e941c38d1b1a7e14ec10a4c418152346c095880d009a027c10682dd0a7634a41d2836b070e34fc10a895d00762ae407d82831b32105c4d58e31109609844d881c716572be45548b791611085661b8c41187e30d410a8c3a9357375c4d5436f85ba03ec0ba412b825607f40548087025607940f1895506462b4c594859d0a96155c2cc84d71461071e5798af1165106fe5808aff165104ae054804d1a520dbc04f8d1b12aa34fc35e8b2b196a06d40e381bf025513ee17182a08257057401a8c31186a2b545698c3f17a6138c21c8c1309f604ac25f8e51187132d6595804d01521af469483a506c2027c4aa8d3f010e03ec106853b05ba05d40928cb517a535862fa8e20996b30dc61f8c4116f230e46098c310bea38bc2098e20965702a468d89551a7e35840e88cb5165627226b0c955015234fc655820d1a030c1429e4b4b8bc2379a495cc1b02822f6a2b0c5550ac119c6117803f1695031e680813a800300040638ba9125619c2561c6f11ac924ae62f8dab027e2f8c6118c3d19062bfc58088b9191600d449584bf158524ae0e1803b088238f47018903107a05f409d829705c6370c178867f878e0efa063cba9018e19c601a808f0cea1bc46b28c82818f320c0008ba916e200d45f187f5062e0c9c02380c68cdb10ec2d441d3838206ec13040c7818e032c33f892b03a619b2000cc3d0002070c3388917097e2a1462f46ff92ce13d44bb4671864604fc6b08c5e80032ea461e8c5f006a0c5c3388917011e1bfc25f867707820fcc0008b708ce308bc01f8035027e2dc4338866d0daa2d2e1948327097e0f045a54d61838638fa54ec2a50279223625f83c1153919661c483aa835b06a40d6826083a7074c32c4741828a1d02139c05306aa02140b1842c812709cc023888d0126066c6b04e5b8d2a043a72cc37708e52f0e1c68bc29ac303cc1698d609be304fc6f84e57991605146114e55845e216c012811d01c9394e61c84a518810ec61d883288ce300d433881b51abd39462fa83830a311a7e34f8b6c9c9f17d454e4dd180a637426fbc21f1bed39360a588ac9c970a8415c480d81522032724c219043a0632723c3a502d20282721c329064e12fc1e08e429c8b22e45b64e43807e08bc0a88b4a9b7b08646de4671806a2a14117885b097e00941948d5b0dba0424338892a9c8301640dd84e7109538fe01f822f150a216c012817f1a5e03b271ec14f107a21e271dc7470c110d7e30088090c5218ac4f040b7886a0d7c05b4e3980a60d3271bc025002603b204bc38f1aca1be404b4d519aa20eb23e7c6750daa1f3a232c3d308c93886220814f08e12b461178ad09c3305040474dbb836a36ea708c221031d381e16c82a70da1047e01f811e9bff0c840bf802a9bef08640754def888204f26b4c6091ad2129a146c2290519371e08e8af49b7b09e41304dab82822f8a564c05907420d2c68d81af159119761cb865c971b0e345c64d8f9b4a361e4d286ee9af3167c2cd849483e718e40f94d3d92c208dc65bc58708dd10ae2cc842a87970f2c65b4af587aa2bd266fc4e7069d0d061c48340996f02ec1f6434186820eb221bcab3156210dc5e64c9b8de62e1a64ac49f16dd316e02c8bf387e20d3a373c3b30dce367a5ebc6110b8d2d2e0768025032915965938564968f095c66f4b4391c22f4a59fc219043a064a59ec41d082e11aa595c4e3196d159603f8b29043208742a9856509a2064a593c1c5037a0982592c14b02752b1e07d826081ff03fc56346b38d6636ba587c48f0ca92bee012818c95eb08bc6c34aef83d61ffa54fc3a1153d1b961d281690dca04f256fc1eb02de21c256bc14f095a35e205ec0bd02792b4605c814b1ab52b3e220813895970fec2394ac98e722d2c68d4ac785c604c40ba45f3957a11b42f98824957b11c423783d310492ae6045804d00761e22391c72317e6051c60f49518316254241ec01110792ad610c821d032905b602a816c955b0c741ac87729557015c38e4aa383ca029254fc59d0b3e01641a74a9d870636f428c469798b6051c5eb412b91c21a5c0954a9596ea12945b64a93871a0e2463d4a89891a123c2134a839936128c6494a45893e129464a49f58b3a0d3a4d8cb05160e2ca2489c38312250d061c48049068126ae26a8191038233fa32ec4350cb900061178821031e04240da80009353063c693820903fa34a24d2c43109fe27d24cec0490d35240e0e086a88f97257409083a5009a02a467d4731843e086c09d471f9872051460946e58032028235fc0b9029600fc11780ec8cdf) (ReplayFast.packedGroup 6 0x6860d281a083eb068c04c81f48ea7051c3934435886a1d4a34dc53103dd1426284837c8b870d942e140c58096031434d40ef809603ba3dbcd0907e6024c3db41a1834200aa474c1511c9d23161ce8db706a223a402e84b9118933ee18b89a499db022c1d38d1e96af0d9c5ab4cb58ac615742264c419c2e2e722e1c4db053602e422585c29857095412481c88df30e2441a465999da1be432c450d8bba14342f78e24874714041d1890a97fb0e0470f4bf9920e1bc2062c0c51ac916a622385a896b3051c24f838b14692bfe1e98b5890e3021c0418051165107ae0f588708bab16c42e68d630f3917460d18afe85f317442a285d485eb0b740bc423d85f208f417a4bf18c762c920a1c05306a600f40a1808308021efc71c4b858636130c4894ab987022ae2527c629149d29861378a6096eb00cc70c46c3858a1b0a18cc31919f912f626284bc95c70a145714b618af22b6233fc43d0cfd2bc610f8af0968b06c46c045c3811a170a5a1c3971b912cfe59f8dc28b7b16f41be44bd82fe139425e4b3d8cea2b0a597c35110292cae5c38dd50ddd196e41e865a91ab004446a4b258a622c1e1748618960b004400c808283eb0b9c0fa4aff85ce0bc2527c6210c4e293a4cec44b13391d4e019875295ef0fe42134af3896e0d2a474c31b001a005c4744ae99b6e00345e54ae582d2125a0edc04d03b512ee0d584bb09d92b8e328810695b309a41134ad3807e08bc0ca49bd8c4226f2565c35f13c912f628184bc87ff10541ff4ab997da38ca245cd2905ce0282243c48b090e0df254bc145011d04061dd810101812a362568df49517011c70e4a69843e2cba533c05907420d2a52dc50107062fe24d5c0a9189d26a624f8d208fa70e9c43887d301491e26021878891ef1bc43924789843a08642668194843f087c56c878915c623dc57f8357102a2b4a47bca8b043e2a5c56c878915c62b4c01788f7036a114247bc0431c911e265698a970002299c01a821d170e046c37784bf1a12380c44a8a8a843f2b6452d878915a6087c57188f715d20e8410c803f154a26ac48b84bf13511e2657f808b0f120c74574806914cf14dc5824a5b95b2016457488f780d22c1429b8afe843f02a45458219043e00bc52d800d008a01645748a67154a0f6447b8df694cf26ac3934a5b8636022c10e821f0056010c56949ab827e051c0a08af713562afa47bc0ed021204fc47b4a498706249a51ac03310a9232610e821f063a2322372c4470dc926c62bb8e1493571104398488d87b21afa0ddc05907422a7c0dd81c11119267605c8297164922364ac832a8e73223439c495587420d4402c8041063a022c71a488d84061ffa370c04317951b6e5658470897312e427543d78b16159a197c2eb0ffd074621c826103ca029a034c0a9065e2d840e8832f00d202a435d8b70872713341eb41d181520cbc5b080a9065e0cf45b58b6716e201a41ac86e1006a138c5458a8d0a3600fc11781d109fe14ec1c98b75150a240c693895504121b6c54a84af14b51b860548b64865f1b845c2832300d2022c5788af318b2320c197888d186d1b865c280690632319c0178c37133a1b8436a8cfd18b219c4721814b18fe10cc60e48a38daa19c21efc4bf1af907460e88dd709aa0642197c381063605442fa849907be228c197873f86da11ca35dc4cd07020f5a031c02f045e00fc02486bb00c606d4084873f10b519fe05f867e8e3b09f469e406980d202a438e8b6a92bb05a4053471d80d21c74641899d0dc21b544ae82150bea31624aecbdd11c231fa38ec0690e3a257463388ed19052576034871d111b0c640458c6715e22bcc63f8c8306360e0446e899d0dc233f41e4842f08620df41d28c808db70e9467d451f888e05a468b406980d20c8c38e833d01520d645c2803501520cf428d8b7109c613fc446895d0727138c1c9833d0a3612fc6eb83290db61b5c29d85110e221bcc5ba8a690a3e188c6e2495d815214ec5ba8b6512ab17d4728867b0a0626a4274828f14ce29a4518862f040e2922446ce4516a5203637886f30cea1b541f988a51b82032c6bd40698e3a02a45c28b6700d22dc23e5c1470c1d01a65458b53151a23741c084cd07820f441e4853b16da2a5428c81471b8a172403447298706358238ecc3701522e145b0432b814e07ec050412b81722c92054c32b12aa0d5c394832b12aa0d5c4d8832b12aa0d5c054832b12aa04ac1aa8c6481530cac4aa83570151048647f8e5081530cac0e1803b1c920c64195812b01521f2c63540a9825631b4095888d0656257402680a90242046438e880d1b1e31a2446c32b12aa0d5c446432b9a7e0cac583832b153e2bb44d580a9065616742718357139126c60958ae486570cac69f8c3e8e5334fc0958c6e86570cac045804d0e520c6c01e87888e5304ac571432b8656013405489ab0d7b0d5c35e432b81520cac4d58729186926ae0958c32865704ac02680a9186e26ac694809f06c230cc01e835710863504041833702ce0b8c16e8df3065630c24d5c1dd09c60e4c3928bf10ded24de3788b86911b04ac633416d874a05b2425c557030120364aa895d082e10740e1838306da213459e8a350a22063a1d4c14118550836160822b02a906fe2cf842682570ea44ae812b041a07940f181be8acb054449b43a9825630f21c3caff1602))) (q (q (ReplayFast.packedGroup 6 0x17564bc89b3024e260a2a8c089055e095413e825d0432013c15880ff131a0694355867b05460c443d9861f023a265c69486c9138e0ea40d482390aa215a406081250baa199439e82f913da27bc27b89988e7b1d0c39e872f0d7226b42d989f1133622b44eb49ad9366262c45689ac8bab25ec4b5897d05a217524e3c0751461265e08e8089055e069412a80ff1c9e0a8c4cb8011018e268e3918d94932f047404482b104fa095415781a5131a03fc3d98e4f04ba086402782a30752020c11c83550816153c2748995004a07c40d94995814a069c11b84db0cca32223a4c36906f614620d4c25504ba06a2355c36306ea14620d4c08b035234a219dc381067519e602b80a0834f19ec32f86ab092d034e0a38d570cf2034a0d2c0890562081c33d81a3034a264c3a481a7039a01f407f89cb1b16271a4c9cd2900ee07324c6c65306210736103808904fa073409149878b5a11f416b8d6885230b3c148497f88fa0b5c6fe44db92fe136c510497f92fe280c2798a0492ff13dc27c8a1e92ef107419a496192e215bc4bc409f809a027a460c56f0aea2892456c2750bed1d7e3168623144d054e0a98a0e8e7f127c624473389da28c238ec97312ca11f44be45ff8bfe282a37fca1b143213e450046d186c21cfa044c0891885199609f899713a9197e1b08365092d08de11b865f130e11e44bf465f88f611f44ee45c385ba05d22aac05d073e337a1d4c17d032109061208147075111b60348b6886cf0d9c72c411588fe0452156ca130c42283a11bc9e513b211fc4c041b19c720d241cf84d482af0df4190871c8113022407fc651051d036e18d84d08113082c04440a585ba170a044c96101b6162c3af80a502ae02242368d9d04fa08dc07f81b103560ab2236c46f03be157421f8d3108d90ab670d82ac85ff13dc4bb42ad8816207439941b184aa3662044c1570aaa036c0c3858b040e09f429d8089096e27f41a884d08113155406d858b0ebe055c05289610c9611bc196853b05fe09f411b8201040e086408e808909a20d642ab893d1a6a36f2044c27d0b1608dc08e83510111055e052855501b6162c3af827d046e062c07f82010cbe081c4b082190cca18040ab81b11b32187c32589948363054c12c82dd05fe386c0d8881d08de143c15681de8363237437f833482af029413e80db0b1608dc2aa818b030e258425b81b1115a095427584ed0da214dc2958157069122b62aa8961014a036c2ce827d0b1608dc06b818b030e081c6de84b7084636644fe853b1182055e0ab84d0836306c42768345084519964e782df0c8236620a9c9ff09ee2832052c55501b6162c13e823701ae062c07f82010cbe081c4b082190ca636646ce825904aa0b7c0a9841d023a101c33288ad096e1314052853d073e0e9c02f48ad915a1342332c33509320d841b28664915b142c288853709d61c741b680a5814a0d1c02f471d877e171c2b341538ca6366416f825504b209f42c5823701ae15540c580ff0432107420381531bfe25441b983750fda171c1b8c31b060f1444268415386e234941a4846881b7155432f820701b60864401815301be06440be81ab13d20c1c20e8a31097613541cf8d96860f277c3138c6315c20c1a0d5c59b05be36f20a9c555040e200c13e81ab02a6343c09141ab84fa08dc2a582191b3a0c1c0be8d0082a709f40918555040e20f406d80ff1c0610741aa84bb02a604d40d5871d103a287a352c27503721a942d146d181ae37fc67e831d09d91b2616d859d035e36f232fc20101fe0e161c289b28b87031c0b8438583aa268a196c513065a0e1206dc2070416155406d8013007e340206dc65f083a155425f883d0b8603fc3648d9d1b32096416f82db0da2036c0a946ff8a7a0d841b3853282a7056c6f781528da312fc401883d1bfe06444b08219026a22b43688cb70dfd22b626a853718bd1cce24a89f918b91bfe368884d16ae209423683830a6614f2368c81d0dfd1b2629d8c5e8cbf082c4e584f9131917fe4ff84f9141d170e25f8d430aab09f46a2854f0a962b146f6865f043215546de830705be081c2e184eb0a6e32aa2e1c20b0b8606ac53e8a7f1502188463141ab8356279a2e1cc630b8613d46f045c393d613e451d86211479155612a8cab0a76366226dca2309ea281a0d5c4f71325031e0638134826306ac09840ff84fa0b6407f8d211a890a6e22d845911f104c60d88cfc81ff0b64399827d043217fc6cc8309115a170c36887f10536136c2aa854d0aba158409881d3046e037c46089fb142a007402781b10d9203fa4cbc45b08b22742364c961095609f430f820b0ca21b244ca8d31011126564ca89c909ee283c51f8a6f14a62974536845905aa14742ba8d70932b265c4ca8a2b145e27fc51b8a39145a0b5428e84570ad635c250ac9fb0e6609f416c829b0ac20c2445685c309b604c42a6823701be230410c855503a636642ff81b313fb14e46eb86c893f709f416c8201061122b6690875e8b8734f416c85c3115a136a2e1c36d06e6170a4fcc9f913f6285423f8a1c93f711f423d8a1693f327ec4fc847913f934f613e82d9046e34862a6829a9a3f27544b9845512e127564bd89d508ae278a68bc40b06960fe2680c27d046e048c2c58e0281ff0b642ff817901fe0c2402b80a9005600fc09145ff82fa17fa67ec0df1c51) (ReplayFast.packedGroup 6 0x8041884071802604746f9406d85be186a02fc0130b162b8a01bc2df0c7a0c42012c4bf004a00dc0a38c4a806f2f945c980ef17b500966a486770dae312c01b8bd4802701cc20c807301c229d4044827d00260bec09180ff0386105c0e4401380e6038413e812301f20224157807314ea01c4070858d004a004c15182b104fa086407f81ab0802104c20b81810c86017c1db80c107c621f41b08365092204e416e8179160210e202fc06d030600ec02f8deb0eb211643c340ff807603fa07cc02500263322038c0250026322c044807301c20a1c53a827d024601c41d4880301f220f46ff8079082610041e08025055e0a8c084837b014a366c399437b83560abc1518221026a1254069872313f22f821a2c36506c20b7416f849a80af386c09580a508720db41b98056867737e470a423798d2051c5ec4077816a26ac058407380e601dc11b801301120abc19d8345045e17fc1028ca2868b08dc03b807306760224157834481a700cc0694345850e17fa19dc33b0026051c5f18013068a0222039c013011209f40398123068b08bc61e407381120abc19d8077046e01cc08e896f028e2f52039c11d011202a417d8025055e0a8c13e8345002201cc06387230bfd027e16e82db013d0d1610c82fb068a08e42a5873b10e10d160e18180867700940098c8a80ef09f403b812301120ac4157841f067619941a280888677022419d807701690cee182828e80ef16042cc8237011209f408e823900760cec03b83a91b7a0bf4147433b84fa160408e82390b32022410c8181051e0bf4593423781120abc158841d0676199411b802500260dec3b180a9000231a21bdc08904fa048c1a2c22f004a30e219dc20b046d0bd60188cb8846f02241588025055e0cec20e8ca1046e0bd219dc41d004a004c04482af056209f4117812300f2199466442f599422ddc03c8664846f018405a866484670dec6ee41cd86f20dcc01541a5809a029a098c2dd05ea02a41884025802600942098131072a12b42a180a902af00046364131804a004c256854301120ac4157802508261b4413e841d02460a8c20f84a90432035c1178407095a1b3c0d282fb04660d9c0e4825d146204c4531836306e6055a0e4cdbd0b3a28c20d2c20718560c42012c089055e0ac413e846f01c2048c04482af056211bc53a803b004a03fe0de83a8804b022415782b108de29d401d80e108020f1c20c8417004a0db41bc83730882030402f81a4804b022415782b108de038420b8419078e100453a8013054611c407f813b004a380c62740ff86d20d8401d80c101fe06964018dff06921cca07fc36306d2017e01d806d123d004e04482af05621ab40098e4f0706104c2384013834a03fc10c827d01120ac415182af002606ac02f86ad0cf604ac09d813900320b741788dbd0922152c0bc8239015220f418889930a6a07ba07fc1a5043209f404482b105460abc00981ab0d5a19ec0e681c901fe259438e897b12d625d44be89730b620b3c2b986230b9a35bc30440ff8392022402f807900ee0abc07f85fe839b0b74178849102e9072602f811d0e4506a6058806b014d069604482b10ca6004c0d586ad0cf6069420e805f023a004c13e8dbd131a152c1058207030208e205bc399016d069e08080c1076e108a0c0c03b1006020a055c5990b3e08dc5668b490d92175202fc08905620abc13e812301c208bc474805f01560604332820b0169060600981ab01120ac40c0884b1b79060632986ad0cf60692055c0ab011209f409180e111d2004c0d582b10d5a19ec3298181034b0b7403a4181880e017c00d8089056219ec20e8349083e004c6de81cd0aae1cca055c05f01120ac413e812301c223a41178013035602ac57c8dbc8157006c33d82dd05b60bec05381a703022f1c05585631a2e08dc64440758f5e12ba02fc013011209f409181a505621d243558cfd0546038411980d70356086403a86ad0cf6096416e82fd05b615043e9850100be14cc2e3834509ca26e203ac089056203fc009827d024608bc0e480e101be0cec15188e901ae06ac1578dbd131a167c2ce84231b4601d20d2c27d0246038406f833b011223a406b801303560ac415782a305f6082c1038dbd01fe167c2ce8a31083a01d61ac8a9f1329004e044827d0352004c117817d1c06048a009c21904fa0224158867b0352082c4d682a304020abc07f8537060a069412a8a751c9e2614008800d0026037c06380a50366048c11c80750a9e13a41a484070cca265c6144985811229d413e82b10cf603fc0d287490d560cec4c28123026228c41ac840b00ba0d3a4d6c25d155526160d4820b034a095412e827d0432013c041811d04aa09f412e8219009e06a40548089055e29d472782b1041603fc1008537060a06941518239083a0d54205854d0a9e13a430c81b3004a26520d4c1a5035202d403883a914ea022413e825503520c4415780b500e206941d480790ca2393c4c285ff17aa266e0a38c38930b06a42a8c11d016906a604482b1055e09f42a889851c9e048c117899a80af015c0d4499b84aa263465086658cca347a4cbc5d50d9226046c949858aa209f44c1c0e1024515460d2855114ea05f401d81908aa309f412a85510a6a0c424c0c1450282303a364c6c91302049c4b9862d12f526064da862d135d1b264c0862d1309)) (q (ReplayFast.packedGroup 6 0x2b1a085c577044504165b088390d25035e2a285470789034e07a8112818f0abc10b40c188fe0b5c08a8dfd0e0a1d3a05fc26f0d1e1b2c682810a8157160413f409f825e0a6204ec1051aed022607a811080e315d416686b50cce1bf43a283c50a8e173a02fc031112a1a0434186d507e6017c194406f86a2299a02fc4f51abd015e2798782804b123c17581030c36157c1fc40138026009405a820b0049013e2508c80809b27844f1862113c9009613e808905620abc02b80250026048c07086651a950096009805701120abc158827d130611ba009c05700be004c04482af05460ac40128305026208bc026806f009e0da41bc8a8d179234e43ab406f831208bc30f858b004e0d8c1b98a8d046604ec39182010fae1f9c3f587cd0f86230445684550675013e0268089026208bc009818b030e0094182805700be162c15782b102120884015804f0aae1564060806f07820cc47108af901a62aa2037c59f084601e423786651639013e04482b105460abc009805f00ae009417e8131045e01340c3818b0056062430f80610b1608646de819900de105c03c835708160d540388665013a02ac09280bf0b22027c4cc898f1322262c2b583b3042616c470a804f0e4102fe092861f013a19944f789b313a6276c10985b10aea165c1d987211a46013e258804f0e79027e30f858b09ee027c4f68dd70a6a248a04fc56b0d49027633280c680e3022415782b100ae09f4098822f0026061c0c5804d005601bc1aa840b00f2009417e8dbd0312162c10c80a31bae04ac038809d013e147c06083bd0c82124204fc41708de170c05f8133013d031e4b8896712f625844bc896b1c2a37e4456409f935623fc196837c80e3022415882a3055e004c02f8057004a0bf4098822f00de0d5403c8dbd0146375c0c58189043219e41b681390156259c17f897880df022401282fd04fa0ac4151801300be015c1828131045e01340c581870312162c10c8083034e02fc037855d098a01c405881e90a7d01be0d380bf0ace112c18287b30b8e142c283853e80d7313439f8c4a809f02fc2b3844b0c1a05e409c404d84fa0224098822f0026062c0c4802505fa015c02f82af05460ac410c801900de01ac026804f018e1674055815280a30c6c19084d6804b0094105805080e3162c10c8cf902550146012806b04fa03e40288089026208bc02b80130b160abc15182b104320c4412c82dd05be01c40d483b703060302038c18b030e04d40cd81cd0e460da4238402580a209f40448131045e01c402b8013055e0a8c1588219013e035c12c825505ba0b7c16d82fb004a006409a87230a1e0722012c18b0106105c1ab835508d211bc11b872302720db41bb85330049035e13e809f01120abc0988051045e004c0c5807100ae12fc15182b1043202ac0638b05082e0d5c23782370cca00d419486d70de631fc6b28ba481571c8c237841701ae21c2028c27d011204c4009818b00e2015c15782a3056208640c08401082e076c04f8083160a02940288135035612544fc8c4d05f602ac43841db84fa0224098822f0302004c0c5818700ae162c15782b100d6076c0e6823312a2082c0bb4233863e0c6c1b1847107c508063ee87db12a1076e151822f0b160abc10c83b701820ab40c1c25905ba2b3c09c83e30896133a0c0c27d011204c402b805f00260abc151818101f201e421182ad05ba0bec35081828337062c0c3858b0432066a0d4c05700be01e421180131a72060a0cdc9510466073406f418380d602c40d487ff03b60dac1fc83bb12a1060613e8073011201c4030805700be0abc1588180813f02a404f8310830325a44b3897b12c225e44b9819b0c5a1a92098c01304fa04745a8412b843236f402781b281bf171c3f6405784fa004c32980570312081c2fc4057883a04ac06f801300ae144c209833501120d8411782010306162c26b84b709ee2722095c01300ae144c13e865300e606042098089055e0a8c158812306ce107414383851c5e035e56081411551015e0c0865301120abc151827d0262015c091841d0709015e06f8089055e09f4329822f01ae04c40c082a3043204ac02b871e825709f420e865304b2097409583108263004c0448131045e107424c831282630224151827d0ca60abc0c08123095204c456781c886f7322c0a38be28403194c04482a304fa01cc1008361131607544c4412b81120bec06f8413045e0604009858b054636f42ab84d7066a0d94095871e840309f432980730302104c04482af05460ac4091841d070a1b44254813104020dec4c543858e4612bc22385b902760b741568b0486f7107403981d51455060e20980130b1602240c184b706ce037c11784d312ee135a1b3c013096e194c13e8b51080e048c0c5841d168a22d4276852b1ab107266d58c22830710740c1805f01120a8c0e48361070907260c181c9050d0d86105855080af386c02b82dd055b082c18842878302194c209801301120abc15182b104fa08645a88123030e062c1438723095e111c2dc813b05ba00640d98dbc850f0d9c36884a90262080443882df05f614cc2a04201841606a20e4c65304fa0964188820b0306017c04482a30709060e13e865300e50606329805f01120abc158827d030210744b74181883a082c18882df18a60ab450840f985b607fc188407385b6) (ReplayFast.packedGroup 6 0x8d61ba83630a32029411a85268ab30d642a9c42100fd08d618d8029002a0c74701819106b208d42a7c8df09e6239a293c31b19490a9e0ea885e8373091c2a98106814b052c18d81b9014a14dc59940a586360c74596859b0b32097c2ce837306d6009c271894f12ae1884314860312a6230c59882a705661f1c03480a48373052c1ba836306420c6c18e8af10a6e0b3c27485190372135c2be8527040e152418d831d0a9e138c657454f863632ca2a4c55912a5149e1ba836315e20b3c28c831b0642135c2be831d0a6e13a42a48359015232c46578cb3018a2ec20dcc37506c62bc416785190a6e00a400a85271a760634114831d064213a40dc854e8abb209c31788408ab3253c31788c283730c7419084e90372155e4a9855192b613dc42241b980c20c7419084e90296155c473894f108206742a888c70c6209b431289310372257c6c28403083a1a9c407891d0f6a353407b81128aaf052c3178551118613dc413455195e200a400e807304160bec0d98b291161153e18d831d06b21526415854791ce13dc471452782960c6c18e81c31bd2081c1ac850f915e239c31788ea82970c6c6388c530a1e0c740a585270642151c29b84e911c6138c67983411721151e6788341171d143e18d831d06b2052e18e8c7d18c6321c10f837306c60c8418d831f004e2c24638814b191e15945a58be70df204fc287846508e5052e643831b18e22c241c4821f11722f9c0a58181028a20d20a5c015004e04740a5899d12361fb20d7c281035d151627b87828a5719a44134527863a31f2292c4f511c514862ce825904ba166c3d3450f86ea0d8c1b5833b0fee318a285c31b1559142627187e28a0f0e9404584450a11139607a82770cc2168a269c24d0ee113161bf83d11b2112ee0468441149112d6013892e896337a469d4499954e024a24acc090942301a237c4a31911117e60784a31815116619d86b117fd10ae0a38aa886db003400883ef077e0db41a44423888637321f6c4451b990fa623283ec87c31664211432d865a0e0419b424388f21d1c69b8dfd048635aa1c8c281040e1eca164c6210b5a348a145c8630c5e217a13ec56b19a6168c121889084cf111c1d28ae483f315ac31685a2835f0b6c0fc40d78ca2035a091c269019215dc44d40d781ae04d2085c647026903ee07a869281af15fc52a857b01ae16942c08a430afe295420f840d14be295c07d8a291c261c1c6a9810b14960994164828b05e5042e2bf8a550b02290c07d8a290af629c42d2841f14be11542068a570ad2117c1f480cf142611ec24a8459148209f462e40fb8b4a169c2be8a650b02290c2bf8a550af629c407d810b14960b741888b3704ce0f82085c57f14aa03ec2bd8a710b02290c132810a81f703ec2068a570af629c420f8a5f08aa169c2be8a650b02290c2a985990d6a199c37e87451ae6284c2158391148206bc0918a6b09ea28e2215c5a50b02290c2bd8a7105ba0b8c5258a47051626c21c8c5a50af629c41c88a4b05160be21c8cd9d04fb0a9421540d78b02290c108857d14ca29c42ba89f7019a09a416686af0d6a199c69b8d4d0dfa1d14237827d080a297c22a80d70ba509f64fb8575078223bc52b84250b2e0ecc07a871707d6367c24e827d072210c4241c70f090511be2c08a331485117e07980f713ee103452b445985b60a1409a854f0afa116451c81f983f20c4222cca6509ea34cc535428b8516107c2fd8a5f0c6229c221cc0f5020910ae0ea8a4687c328e410289ce879f1acc16643c7927a0d3a1ddc5bd0a4d0ede19d8bcc82930cec0a44161824e05821d4c829014d0e8e06780cb0f290e562a68134835f16740d78260870b12ec276832100550d9e2cf842a8247068c0914361878208bc71b8ad286b72af42f983c716950d1e2cf859d068d0cee0a08180866b29e453d862f14a10cc6316845513610cb667b83a2860b00c455042ff859e1aaa17ec41f01090b9e2eb85e30fd90b3e2ef85f10fd90586167879d02c21a8c3624287858e334a13fc603041e14941ae84dd09020f9471c427d8ae616bc25a8548842f1b6436b870b0de60d6c22e4201888e04da0f4c49f0862117a02fc8950d0a1c4427f81e10736017c29041db8b620a420d5ca9903172a7c5764181830230520c3c48b02e9017602e84e7069506066098c230302306460e81ab0a6e1b8c64d8c24830306045ae80a90002305c0c38bc503022d7460e81c3150a12fc48b818b0bea076a0d5c18116ba02a45cb853711ca30946ef8c1a830f06045ae81ab1832210c60f8d570cea1bc40c08b5d1086307c0c38c1c835722e40d58c1e83b706045ae80a90002307429b8215126e30920d5c18116ba02a45cb8c1d0002305c2fa8215158506a625f8aa0830330745608abf035230945c386f10cea22940c08c231826305c2fa82151832133446e88471ca106a629b8c228303395c0c58c1f157e06020c5cc1503161b5c3798e57170e14dc612418b806a1c8c40e813f0ce21c7a0c3cda50e4a30846708c1a83070e0455c83cf1c3d06062278c190e3e1c8c560881d0702237426683e1079e2b4c47f817f0a32177c2b3415384220b24689810a82731154311898680e311640678070822b09dc2b58dfa81e315bc08a80f10b4504d6142810682670b7c2df413188b2222466b412b8ade0ecc386412385ce))))) (q (q (q (ReplayFast.packedGroup 6 0x164c18f831d032e217c16d864700e6253c125826305020a0c0b081ef10821ed4357851b033a1d1c30587a308ee03d41fc891c832f052c31085bc82c3098c1114127819200940a581050c42231c3008af10cc200a400a8127055e23ec18780df040e162c35581911955049e13c8149029618844538373004e1f9c09d81530622134c16e8013101e1ed4079812682a7082c3c1414984f20b64151830c824f16b4148812702c21b1423f869d123a052422d83fb1209037e1ba837304b20b6406f4105804a232c0a98105032d054e0a98953019215420cbc02511961804578837506e60c7c14082070396150c188830f04b20b642fc4153804a232c190831d09da04163c3825504960ab2067c4f9128d032606480cf0842106c20a87b9081224d414789091242222c23c80f5019a09a438b8e5b0e0d033e47580c98246052c31180c91252048c35040c98b5a052c3118593014a15cc0678421083610543d48409051e23e448880c910f5033e0a58623019e236c20888d2819f16b40a586230b26236c0528573083e0a3c202879f10de235c064c3b3042213046b68b60804b052c17780250c02189435980cf0c790096064814b05de143c01280c912b6052c17789630bc6152427b855d0aca1e1a064c1230191033e20d88ea819300944b185e312a61654147888b042209944758415121203240b184090842153449087b917e203d44318693058e067c68840c9928e13d44224025829618c406480cf004a04143218b250a9a058c0dc4105804a032406784110246106c32388f1080a2c942a685ab0b82107c0b1882b11a6237c3cf88d7112e238c136819d0aea03d42cb83b304260b140cb40258192033c082802502a6076c20d88f083b7361420d81231056237c294852482a7106c47880fb0a9a058a012c14b0c620c8418e864310b2009416389110b2e054c14781630cd221ec2bf892d0422099447c819f11b610843d480f51b71054e0a581b90c85041606480cf029618c4082864310b220140a981b98372048c49441b9906e178c27a892c82a70b1c0a5863106420c7414781630cd221ec2bf892d0422099447c8595033e236c21081b90f51041606480cf06420c7420d8105051e19a420f88530ffa238c437879f0b2a067c13280f302a506e668580f31a25041606480cf0246106c20f828f08220414478882b0bc61492082c8fd100e1eb443f80f30209048e6f4855e821f0c8418e85f2819f052c31782ef0fce17fc31e810f101e048c06788a70b821dac1728b2509121864145891d0a5203dc2a4819f0c7a18bc3f882a9110e09940a940cf829618bc0a581b9019e1e0c1018540819f0bbc06741b98c7a0bbc29880ce8247052c190831d0b2a165c2a4891d0a5213c424482550c39043e0a5863d0bfe0bbc317861b0d0614c445380cf83aa0a2a064c0c9027e005401380cf021e0a3c705410f819e030c0a5862f05de0c8418f85ff0c7a178c2a4859507b6104c1fd8d470f6a2474453826f01ea084c162810f0d1a1ae43d181db033e203c14585310c3503ee17586f4819f04fc0a582ef002a009c07680e7051e1b2c2ff40c9827e052c318862f05de0dcc1b18315063a032407d85ff0c7a1a9c0678473120a116c2ba85e31562300c559854909be143c6028403071210dc48e84610b5e1b9a067c14b0bfe18bc06786c907f6221c209891d0f6a03d409140fb81920a3c09f86850372106c07d41b983720a3c09f84710d0a0bbc14d8bfb057616640a58321063e190c6a3857d05fe303207dc14b0c62236c43788d3083e099470484050f3e1ad446b8d4d01f50326064828f029618bc17785ff019e1b2448280cb0bf61b2e20e850e8d930c6c18f858d07c5033e09f814b0bfe0bbc1b9836308e6103c28740c9827e052c31880c90d0a0e8c20f887b019e23e2064c62f05de17fc44380c9019e17ec209890487470e8c43980c90f411a1620886848d67190c46788cb0c4622ea358c1b90ba911c61b9836308e2104423946a38d462042353c373004e04ec34181368c7b18f4317862912c51a962cd85b515e21fb2335c321063619aa351c6a3127618a449846a38c6618ac4af46a18836237a06dc32101b51a161b9857f04651a0e246876a8cf7005401380e5082603b22f1c321063a178a33cc5450efd199e41181d5103502960528665863631b2330c6610cca24ec31089348ccb189c31689628cc3256c4af86231261191e190831d0a5a21a2321c64312c618ac49a46438c62189449d45ff8bfe256c31989348c7b257c312895a8c37052c2ff862f0c4a36144af45ff8c5e18c449845fb8f6a18bc3cd45f98b8e373417f45f391c619a441545e38a5213a2295c321063a14ac46140a5814a175e18d8c448bab166c2da87ec8ba7231c27988be8b9f0dd41b58391050201cc29945c389ee239a2dec1d5114d15be22a87dc8acb0c6c18e807b06b1158e47388eb0c4223c2145c28b109d08d618d831d197a138c65d40a5846a14dc05285628abb157442245458a8a1d822b1c31b063a333c2718cd0846b08d4288831d064214dc2748563029637a410385488ac7254c0a5831b002a007418e855f129e1524316820b11c624b41ac841d00fd157e190831b0052005469d85278afa135a11ac0a5063a0c8429b84e9046a0c6c29388e306b2070c6524527863600a400a81911949) (q (ReplayFast.packedGroup 6 0xa2e07b80710d4a1a8a0fac5990b361a8a08cc1f515e200a40138015003a37ac14582a5029601c41b98321063e0dac2ed85d50f821e2c08c8afc854b03dc3b780710c561a943c5428b81ee1dbc03885e70af6052c319878283eb01c41b98027125e07d2142c029004e005400e8deb00e20dcc190831f06d617542b3878b0f82046462e42218d2e136a103c8b708f2233a0fac81d0eb1049e2bd85d4824b16142ea40f781ee01c409281f5024d08162bd878283eb01c42da859b036a0c8418f8af10a52159c3bf857b0a8904963c5807106420c6c0928583060d049609281f50ef608143c180f709f21df2102c41b0ee507d60a580710c4e042c3c141258c9601c208cc28b050903de3b080f700e2081c325854081ef1d840388321063a19a432585ce80fb15b4134407180fa1d8403e850b002a007403f8083083a108407b80710caa178c33c407180fa005400e850b00fe020c2058119084210743c380f70c3e0814320801304420b1c0fa837306d6124413a85a30e561cb435c86eb024a01c443b81b9111d04961b9836b0922244449d80c1100a0dbc09285b30592228409787dc80e301c419882d1113a1f6416c82a50fd10b4669b8e130372205c45587ef025e0dba163c07d002a0074285807f0106105c3ba42bb928613dc49f42a788ee11f423c8813048a2482148c84109e620ea145c47708f209143bb42878ae209a20fac1f50f050a1623e875c83eb01f40fa428386420c7c10c83d680fb01f43c34277849a36b2134c26b079d091618f831d02060fe2121c2770b45089e13b826f118d08862bb856b110d071e06b861f117622cc22a81b90e26129a03ec7730442071c30080d706e60d8c0148015003a0dac013807d0caa37ac20a840908d61dd43bb849108aa11e4644407d838e08843b782cb0ee601f43aa831b063a0d6403080d70c3e08141ba83630c9e100c20787830eee1dd42b58e0f09ca1cac06180cd0e8e1da468a8df30a36146429f42218ee6035c32986510502071c2d6861f06420c743348af1063600a400a801d004e0d6403e80610efe1e0c6f5875504ee07e439587350e8e35340a981f70eba1d942e880d30eed07de28e8d2a838f035c11081c680fb0c6c18e807d06b1071e0e3878b01ae18ec0fb87830ede0a1c3b241c7840a0dac00e8d290346071c3c54223844622dc48e86c31139088e069879b0f2e1b0c3da42218c821e2a108c025063e0c7408183f909562c3a012c02501ae232a064c0d70192258a102c2050f0e035c0fec31b003a0dac29d81fd1a52055a102c2050f0607d62858015003a07d2102c78701ae07ee2d08321063a14e4274867883eb154c04141f388f624920f7c3210636149a0edc3770a5d071e174869a81bf0b7c06f41b98c46090a0d8c0530361065e01a832882a7188c4bf4037850a00da0a4c4a90cd904ae0fd81f4821715ec085405d873e0172093c2df03e5035e2e480d6820b00c46d340fb887a0d0a07bc78701af03dc0a580d701f6049c1058104824f00a400a80f70296035c07d866107221ecc13c818d185d04160148015003a009c3c1862d1bd503ee07d841d01ee03240148015004e04143de8153061e049c16c8149054a0c4444787ef01ca0a043ef4127819203dc08281531156049c16d8197189d049e0ea8864820b03dc06b80fb02560414187812703720a9c45341b981ee03ec095830f0052041409387b304f200541c8818d081e178c3338015004e03ac0dc84f7110506e627b8be90f620334480419f989e05a40e384ae832f032407b83110502212412580d712be0dd41b1831d0a3211a427b895682a7082c3c5412b87220c6c00a801d063a082c41f412785be170415082a50d4d03ee06b80f7029603ec1c8856281f7035c07d882b0bc6151a082c7b304960b7c34d40fb81ae158c0a540d7820a106c07b80c901ae03dc0828285006e049c095877301ee0a14082801d06d603e405680a7072a03ea095c015003a0bf2093c2050ee5041607b80c906e60d8c00a8027020a0884093893b01ae108420a87bd08d6243407580cd08aa2f7a093c2850f660e44105877304160c6c00a801d063a1562082c0f7024603240958105024d04ae1c8828f111d049e147881e820b06d401480150d56064461e40f7804a03dc0938153020903de01288c70296054c435857704d618b445d80f70256143a0b0c15f030104ae20184af116e113c20e840f0f3622cc06682271b3e1bf435a40f7804a052c463862d1176054c435826b0aee084406488cf08ee122424688b70ff203dc0b088930b6204ac3cd850f033e1c5c0cb419f804a231c135870111e6089c0cbc40f1165058607b8025118e16440a580c9119e0c8418f85c11a8e309c592852905161524169819f048a1c142798717117e1624459412b804a0324467814b118e18b445d8489116e12343fc80f708ee054c435826b0b22084420988b30e2e1c04383812b0d82178c270854882a70a3c012814b0192233c0a9858b0bc6174c2a441538b3608643f688c70bc615242e9831b0a46062427b855c824f1084457410590d61e6c08288b3115e102421c88b6820b105445740c9804a052c06481050c42231c093814b0c42054c0b082d9110e00a400a8027061e0c44152828105061f9c0c687b501ca1f920b0c14b0c42229c0a984d3110e0b442bb82110b5a) (ReplayFast.packedGroup 6 0x3ac06682b302b50336066886b111e07e444340cd833e1cb439a88f31a9a04440fe80cd0f7a1ed43cd81f98c5207e20fec1ff03f319240a5411183f2089c0888b6101ea23d20fccb1b0f69067e0fe8579033e089c06681f90d1e23cc166419f8f7a1ed40cf879a83fb24140ff8dae83f307e4463879b116e09ac04441f990da07e404487bd033e1ed20fcc925123a067e3148dae833b004c20e819d033e103c3eb87c90fa21e342bc826515b2033435a8d4d03f2018404484030fb107e618d831d06b1067e0098027002a039420783a3033e16ec2a6819d17aa015c10482b7025209a40fd41df856e31620cfc013002a009c0cf841d01ca103c0ef83a3043e2aba0efc027002a03943eb87c903fa1e320cfc01306360c741ac819d00e207dc324814b023207e40cf801300ae0dcc1b1801500460dac013807900f603940ef82b702520904585850c83bf009c00a801300ae01e4072807b033a01c40fb8649029604640fc846307460adc0ef81fa83ff24344828629116507ee014801503262faa0fcc19f03f2052c10d8321063e0a8414f82590bb507e610d819f00ae00741b581f904060a8414f825905c60b3c053800083f3086c30f819f00260dcc1b584fb03f20b8414e81fb059e17d43e384ae83f7187c2a141f98436015c00e836b014e0a8414f80af04b201ec16781291945067e1b98731004e0c8418f819f03f2176c49741f9833e07e4256867b15f214ec45c8ab683f30dcc013805700ee17ac497419f86e6009c02b813702ba127400981f903f602c40cf892e83f71674038805706ea0dac18e8203041214cc0948b17161a2c4432c8069153507e61b98731004e015c09b8321063e07e41678b4b00ee12bc0b4800083f30dcc25a41f78b3215ec3f6419d80ae1934578819d03ee0b3c1278259055907de02b864d1b41067602b8013024b0c6c18e8077024a02a41ac412580ae000403b40fd87862384252821680e3166c2da80fd0026015c18d8015004e0c741ac856500f2067457887ed024a01c407586370bc607cc2f782cf02b608820f9c9ab0002150a0cec57b0c6a1ac20a9c19d1a2104ae1ba836306d61c8c3fb8696824f015c18d82090a760c4c335812881bf094406f40e18cd60c6c014801501c104663f787e70c521f42087c10f127607cc40b410f821e201423c8800821f11f423f891081fb0c8418f811881c30634189407f86e6162411940718b061752009c07111b6004c457807f11ce18cc138814b01c218dc475823d0d9a1cbc0fc407f915e03dc03f88f081ef2bc431d81270049038657888af11b60c8418d88f10c560b2c0a5807f11ce195413880e10f3e10b42c282f30d9a0d9c39782e7048615b426888de81c3236c478862b02960dcc190831f06d6038446984010922235c23c8c5d15fa176a070c2710c5617dc39b8d5319a901fe315814b0c8a23ac03f87511aa61d2c37585ad1a06234c66b826f08321e7a03fcb3502a611dc23c87fd048a235a009c071002601fc07082df0c72346457885d50b0a15ec21640e1802601c446d88f10c96052c313810b11cd01fe009805703fe214c70381d5112d004e47580d70c8223ac06b8071002620ac070807f11c5038607088eb01ae194447888db11ae11e447585ad01ae187c47382750c8e07e4429872b05aa38ea070c8eb11e216b406b861f11b60384471865111ce09d432381f910a61cac16a87470c12054c23b82450ff9038647580d700ff19442e1401391d623c42d680d70c3e01c446d81b505022bc4328810f11ce15ac03f80130e561d1c0fb815310a617443fe40139b5e090c437879f01fa004a03fc8e70ad6035c30f88d708f201fc3a6872f0e0607e46d78243047e153c437879f1ad637cc07088d280ff16b406b861f00ae07dc03f8db110a61ff428d812a80ff0b5c23f8dfc80e301fc41580f711ce09d4038861f0ca6192431f88af11d623c4165856b10b901c603f882b01ee239c06b88eb00e213e446f40f780ae2bc4190831f0b32193c06b88eb0af6159c2dd889701ee080c0ea885281ef035c475859915e2150c1678c4280ff01fc473864f10ce035c475407f836a043c2d0807f01ae23ac038854e80ff06d408780570c3e194c324863f115e23ac47882710ad616b416585a30e561cdc3a38d53166a181c0fb851b10a604ac3fe847f11ae101c530879e80e3015c57886490b0614440a585d511e218a4457820b00ed015e3b980f708361074038805700fe160c3be407f858e07ec0a5807106420c6c03f8629060e250a03fcaf100e21754142894a80af0c8418d8015003a0c741ac807f0cd2015c3bf428b918e174c45f84f90a550a16038820586420dc20fec0cd154907ee07b864900e1046610c85870acd03de07b876f0052005400e80271bd6046403882a50c66081208cc14b00e204642ec85e50bda2bc414241bf8b3206fa08cc071023207ec2bd828b0c8a052a0fdc029004e005400e8deb01ee1dbc3c18633029607f40fd41578636055a162c2cb058a22aa078c27101e109a6190831b0a22136208cc11904d20a2e152877a84d3052c13480710c8a1e0a134c11900e209a40a58af118860c8418f8add0bb509a62d0828a823301c42bd81190f061dec0a580f70c661dba08cc11904d201c42c3876884d301c42f3815b0af61e0c061861f0ad209a2163c0f70edd))) (q (q (ReplayFast.packedGroup 6 0x326405895312ae240409c892c818f008c009831b063a00a4204801d004a193c07b837306b20dac248837515e216642d287ed0b8e02640878023003a0094014864f06e603dc1b58013063a10242488c7709c6324c29a8c90813301c4011837506c604bc0b980a90a32313a044c111002501fe011801d004a00a432780f70c3e004c2108409082a1ee43d487bd0f4a1e842ba8455037216b4713402980e2015c18d831d002604441ac807901120074038828b00260444014801d0046009432a85e3003a089c009831b063a0d64030807f018e01c404c40c780460074012861f04f901fe038802300fd02660ce88408053004c02b831b063a0d6403c811100e200a4044c7b50f5a13e43c940298026008c0888071005201fe42280cf12b500a6009840f022201c401488fd120a13e44174029803a089c02b801302220c6c18e835900c201e401180250c7e103c20184ad00fe057424e80710c3e0dd41b18029002a031c4a1895f123a032404483c30a3206444d5809919c903262d6868f0dd6353a063c0130222100c03880c7106613e448a40c780260c6c18e805706b201e420780c70e5634dc2ba8023003a0094030861f076603d427283eb0786015c009811106360c741ac806100f2008c00e80250c7e103c20184ad00fe057424e807106ea0d8c01480150a3206444d58099976e1964675407f80e201fc04c801d044e008c012861f01e6044c34a8737018e24144ad895f01822472063c023003a009430f8e0f01ae242204cc807101e13e43f9407f80460074012861f0f421ed43cd87bd0f4a03c43c74071804e0c8418d807109ae16242c580150026015c18e835900f203ac011801d004a0dcc1b1822d024e37c4160809880e312fc063807080ef33ec37740718026015c18d831d06b201e403081110046007401280c900fe0dcc1b1822d0052005401380e700e2100c03b818d01b604ac215828281b7008c00e80250c3e1f5c46087d90fce1e341e184e480ef008c00e802500fe004c064812700ae0c6c18e835900f201c424e8027002a039c578837306c608b425f8057006a245c03b83b10256132c59d87ec80e3009c00a80e700460074012837306c608b425f865500e204dc0a940c98026008c00e802500fe0dcc1b1822d097e015c1ba8029002a0dac013831d0b32169406d84210812106c2b28af101ee14d43f68491031a1b1c6f880e7006e02ac3fb8035122e2a8461640c7827e245a03fc31b064234bc2c483c1097e008c00e80250c3e015c0148015063e0c7400984170aca0d64207841507fa018432a8af10b36178c6a385350fda06342d5860d0d8e01fc07183e3089e031c0648797022a229a064c023003a009430f82f90e86243c06440d780460074012861f0ad6090c2d182710f35032611182270f6a1b0c3cd40c78046155a03fc023003a0af419286d70de60eb462c401d8046015c190831b0052005400e80c70416004c08880d70b12135c06f818d04f21eac064807e81af015c011836304160dd407e40cd882a004a064c85b0611031e00e840f002501c62138a89048900de01b89090fd6115c49a4037853615bc3eb401d803a082c02b401d8026044400e8037004619042f180d70aad007601180c90ca6004c02b831b063a0074028c07906b100760118373018e01c40df8057041604445788375003a03343f685c70546008c02b837506c600a400a818d00ee014428c40cd80460dcc1b1846b018e01c402b820b0133008c02b837506c601dc04c851880e3015c1058373002a0c7c1b58027063a03ac03882790199007602b802306c6082c1ba801d0b1603f628c8076819b0c2412b82dd092e2bda00ec02306e60d8c23580c70b1e007404cc4bf0d2e245a00ec02306e6031c18e80c90b1e109c2a5805704160444578831f06d60c0c03b80b10a6a375c00e8099092e2d1c1fc401d805200741b580a70366256412240c7804619440644071802a009c38d40238b92015c1b98363063600a400a802306d6009c18e801300e2031c08c80cd02961a8c0fa8867024610545788359051e064c03c80eb03e614341678ca918b203f45f540cd80260c6c18e83590026031c066813f024a26ac02b815700ed067615d84f909ea253a092c11115e2015c1b9831b005200541b5831d0bd20b9c28883590f82064403c81bf07822c4c58a81e91621046606680570566192c6d040cd802603340928056821702a400040cd95e203342f58ae105cd0336066801302220054014851103222bc4063807100ae052c351820b061e2b5416740cd8026044400a80290a2206441b18af10b92015c1b9831b00460dac013831d0b3219140fb850d059e0d640858415051e052c2dd807901ce077c0fd80fd1951031e0098071019a031c08c41538e46245a08cc027083a005420780e70cc6161c10c8373064200a418f8649083608140a581190222064411d82390556093c09d8b4b0e4504462b28056818f1924066858708ce015c15a8013083a01c41b9831b00520054011801d06d6009c18e814b1ace12bc2fe85bb0836100c24d80c70a220d642b280610322044411d8e050186092c131838510c20a2c162819d0f6a229c48e894f0112084c07a8152833b18a427c894a822321244208629104d0336009831b063a0d640098061033a119c20e8071002a009c20d840f0806) (ReplayFast.packedGroup 6 0x2fb419940df8b921c2422e40db867a00da06bc445013d01c61d2895c80a3097c12c81711af101262f78afe806f014463c80370a6e01c201bc05118f201240288b6918f630d40388aed043e035c63a803718ca2e1c37882150bea315a06bc051186a01245b480d700ca319206bc04900a22da461a803b00e2070c0548ba1071e00d45c3811b1aa222e437884bf07822f6c33a883d023a3524069c13f01cd01c60288c4680c70d5c01e80d6806f00f40e1837f11ba13341e688470a32177401b405180c601c402880d301b61c941ab88151086322c0e1803d0de21bbc33a86df1aae0cfc5f183e507b204744a284250852006c3278d3a81b70d5c40a80a91751034e61e805100c60d5c421894d01a50146038804900a214dc5b840518092014403840d787b204743b1808711aa062407540a5814a1132069cc390f962f4a009c0130a0d033e00983ba819b004c0d6409d80260272064c0130341031e0098cec818b004c46840c18026121a05fc01314b502ae0098912814b004c2db409f80260df2015c013005501c6031804916c630bc1ab8815189d01961ab881480c7012404f806300ca31b2031c09f0092018c0388b668133111c54e820080c7026403185f50149018e04f853700c501fe5228c8e80c7027c04c806301521be409f807f0156070c05f407f806a0e246a8807f0a7603145d68ba516f22e4a05fc0391ca902ae61f80c51731018e29b8062813f313c024809916c6027c2fa8c45014b085447b409f988a00d41c48d510df2312c1e0813f002a051c3fd8bd48133026462a407180e202a40628b9e8133012462180650a6e02640548b9d018a318204cc04916c9018e024805180a2018c5b9407f991a0f0c5f240718a6e31ba032c10b16e1018e0628b4c80c30ef46e64049813201fc030804911da1c9c1c483ad18be04fc580837f0712087c37786f30dbe0fcc6aa806307ca0724220867f07a235fc2f084728093026403f806500c2012429b872718be395c446837a809301fc0308049013e2df464b8753070201c204fcb7d19190266030804916fa30fc0328537187901fe0328061009201fc5be8c6f0a6e31b203fc34100c101e64ac83a880cb313c03c8061185e01944768c4480cb30bc017804907121c94032872715421bc4379880d036a04fc25f86d507e6196c5ea4079989e018403c8c4b185e23741ec875317a901e60308341188901c661f839317c9018661a8c4718f214dc623807118ca00c45758ae7152631ec0308b871aa22e8437886ef1972114433a8d090126032c4524071988e01c435d8c7880e32f6c63c807117420e3c46e83d10a7631d43dd861680e3018463d853718f101860348c7900d22e1c3788675114a04fc36a802f012206ac10f8c3518ae01845ed892b028e31d41c185f5042a38bc63283cd07ba133409040618ce21aec63240578cea24da028c0a908da2dca01bc191031e05fc2c685668053004c05c80410055009e0af8399028a24ca012c6250c5227ba00ec0b1034a02d200ac6ed0301004e02880250b32004c00e80a506ea0dcc1b1832106360c7401482190b021fb420d863b0b8e10542358c6d0a6a13a435581ef002a08bc1548297006e01fc22c850919b100561b980250026102420a842106ea08642cc85810fda171c00a80270156039c1b9836b0922027c0878c5c8053004c012801d06360dd41b18111025207bc28c8c6c804b02fc02880250052004c00e80a50c3e015c18d831d129e254c461856b04e20d642d1806100f21cd43d88d4d09de034c4058211123101460388098804b0074052864b003a0294320801300ae0c6c18e8051063a0264014801d014a187c190853509d2253c4a989570f6215ac2d68025048502fe18e801d014a0c842748539003a175a04cc01d0cc90226076841701c901fe00e831b063a336c6008cdd0676183a014c02909ba004c0ce8111052101c600e80a50bd60c6c5908b2305cd00a600e80a50052049c29a82348053004c02b856501c1009639686eb0b99008e2cf83e0803b00a40668089003a00a407b859915e201c401180250c3e16943f685ab013202fc03f890d11fa20bc48488b30fae15cc136813080ff007403f8099017e009c084801501ce008c01280290c9e00dc5788599002616943f685ab06e603dc1b5840909220d8c235861f018e15d406088b7124a1f641378130818f258c3f582a70196302a060c0bf15e200a42cc8023003a0094009831b063a16943f685ab06b20184204807f0c9e03dc30f80c1119e081c0e340c184de034c706868e817f008c00e80250052193c04c803706360c74009835900c2102403f861f117623e449a89110fba15d41d980cb078a056405f409980460dd41b9801d005203dc5788599004a004c18d831d0b4a1fb42e3864f06d6102424883590c3e026406380cf127624d448880c11009031e011801d004a0c8418e802901ee193c03f83730636004c1ac836b081212441ba8af10b3216943f685c70132031c06484e90a7213b40cc8d33021e022430f890d105e22cc47a88570b2609b407a8b1f05ed033e011801d004a0c8418e802901ee193c03f837306c611ac18d801306b20dac204849106ea2bc42cc85a50fda171c04c80c7019213a429c851b021e16ac030861f019e18144b18455198d033e3a6874f121e1c5408683c3094d)) (q (ReplayFast.packedGroup 6 0x159c69383f7088606641a484b302561234185869080fb04940a880130a6a14dc026807d01120c441f8834480fb04940a885370166004c29a806d00a2013425e839f0a0201f40518515016a0fc42aa81cf031e2a14401823102b2159c0c982970552268a051c39f07ee15540e7814a80fb0d9409281510026014429b804d073e092c35482290e32349c28a813907e2067405d8529041a126a009c537009a04940a8839f0a2614d405980130a22028c3d9831104b20b741f880b90935004e0a8804d0a6e144c09280b3002602bc29a84cb00a2140403e81070a22037449380c1017200960128b0881bb0374629407d8a6a1404127824b045202e4259800f004206341448c530f02144445440518a6e01340928151097a140403e80510a322bc42f885df01da043e0ab856681db0e7c1fb8443092612cc248801702410146092815100fa14d429b804d01660144076831104b20b7405c861481db1444051c501049e02e40bb84b280a3013403e80c5024a054429a85370166004c0288511024a14040514013953e004a051c0a30173110c1f640a38966058c629407d8a6e01340a8812506ca144c29a807d01120c4416e861481130a04354407d8a2604940a88537016601343e283650a2a022403e81b70c2a2a140b582e302aa0af2044c39f049a09241148d2717e614b42948de30cbe08ac0b8407d873e24f41f8849302421242036c28f0366063a026c535095e14dc051812502a201f429a839f0a0202cc02685190bbe0ac4036817b031d0136288853700fa02e40518535073e013402c84d302210136092815100fa14d405184cb026a14dc05980b9073e1404057817301da02244938133009a048c391822f021e05ee14081a2824705fc38e807f19dd01360998135009903b629b80af024a054403e85350146132c09a80b9055e055406180ed124e04cc0e4804d809a314a076c78101da0a1c3b34089815e007c3bc8757024608bc04440ed844a1e12051c535095e028a06ec0dd115203b2051c07d0a6e02e429a80a318a504ae28081250a3214d425980c7001e00840578ad3032a076415a8756817304940a884bd0a02023449381570892112c059866f1b9a04aa059c21d048e094c0d681cf10b5028e29b812502a201f429a839f0a0202cc28c85f10bbe050405c8927089a0ee42aa81a50e321aa4401834f0a5205ec05a80a282f702bc404835f159618cc4f840b9801e00840bd8191036e329a059c511024a14dc0a8807d0a6a058c49380b3007e08bc15c85c50ed602d422680b903be00941da842101d502ce03e812502a214d40b18927099614dc05981c703960a3c08382b90492171415041df939a271431889b6816702cc0aa872312f625cc318896c82c7003c01084b10b95054e522846e80fb145403e414b86ca20f4401814b077d05061478163031d048e091833b092a3012091c1d9094a0edc0a0845e80fb04940a8853702a608a409187b30a0214dc092815102a6048c15182af0a6a0a3c114851315e201f41b2839f034620f409d80b51345048e29a815302a2049411482310a2614dc57884bd073e077c2cd85310a521dac0f581b7078e02d40e4812303dd07260e481be83df26840eac1d5135d07ae2cd839f100634d41a783f507de0984309856683bf14d4257853702a614d414781cb18a507664c0833b17a1074e1718aee839707240af41538a2614dc29a8125031e06dc6f28535095e14dc092851302a2063c29a82b90ed606cc05a815318a5068e0db8277039e33fc0d185328393072425084a51989072666384a3198505f649e8ce904c101f609281510a02030c1178af10a6a14dc2898515095e02d45428ad302ae06cc13b81b702fa098414082b90ed6054c0df807c838f14c419785be837f01fc643406186aa0d22015c39f00a6056401d88c90056018449341b99bd2347204ecb29073e014c0ac803b010a22640c2809d164d049e1cf805302b202344648126821f06c404440ed9bd21e02044c03f01da02246ad805d0e32063400d810e8363004457d4127811a049a051c39f0142122c051408180a60d54040840d036106ce144855508120172097c05d025d06b63c4821f14d22abc45c8b38834b0ee41da842683430404015419f9a5a1a446314025937e00944de89ba833b0d3c201834a83330e7c1fb8443069e14a424d4193888a2f5a03ec9df13c201f44d34121873e14a40904187939618844e7417f92f61d7c4b9416782ce07aa0afc335149e29dc3128a4c82b3167c4fa4157873e2a7c29040a395e20e7c68d80a30a5a13f20a9c35f137d054629b8c42825b01640968a668297103c1a44139881e36d2098c1d3031904be178893d113104b61fe834e825717c428c412986a2366a093c66f124d044605a8110824b14dc6174123891212ba090c48f069d04661f28480822b36dc1a8800d002e0cb2089c0a9185d04460c380a0821f100444c40fd81fa043601b8c72819303240e5410b952e060207ec53701b6312205dc22f104102e605d80b9089903de04680b9005503d60468bef013d013e0278c7e8027031c009842281e3023405c8af1008608bc0788dff098e349a001c6990cea05142198d0d152e0764001812c819b03341d440f3852a171a078c99d117a1afa073c3e90acd03961c1865681c7216c0a8822f1c6d035e28280d681c3) (ReplayFast.packedGroup 6 0x2692010c07b015a113c34b815b071a2dc4227853b0056185c4b98a87070214ec01084ae80f725245b8405d868e016a013c0b3004e017401b80d51c46146c227807b0e4601fc06c807d1921036601780c3871a215203fc3511b360fd45338e230742022c061873880f7388c227807b094a127c03f853b192101ee578838d01162a7c1d083511b360fbc06c838d00f503661c0805b06660f041e483af12161464378842f01bd03564a48e230a362554648802f00ce042a061c17504aa13ac25c8cb51215016e1c084c900b5017601b838d16562ea41d689490de2374c5c9404187020d44020405b91fe03d2013c0b3004e016c01b8c971c4625246498b5917c9016e0598027006e004c54f805b00ce388c648405b805e355c085805b17c5009e01380b280830e741a38020804f2bc405680c5004e325c01b8351102a30fa013c013005e2c0401b804701b60d440618be30082009c0c0805b987a03c462f404186a201041ec8339138201745808c911b6e0fc41e5801900b6270c1d98c3d07ce047c2678705070e16ac308874f0586182c4e740c3805e00dc023838f089e030c0a3861716b224cc4b7849d192205742d48154818f07a45d340c5975202fe0098baa816730cc62a80bf016502060b38080817f02fc5b38b9f017203065958c6e817f2d9c05f80370742016428d802f007e2e1c378867502161afc07b84d5025902fe63780b9802631b2059cc6d089e02cc11b8b6700ae2292059c01318dd02be1c68bba81330e2c04c402589460092051c0130a81009601283ae813b0d246ed81a081330e3c5e140898b3a0d32042ca9f1659020e01884508103045c568407d893e322a03dc61717c501ce262887514cd01b61c08e3302862ff2030c13f10a9013602b8d488093114c48340258dee1bbc38886e9004900ee1d080590c060e2c25186ef00762d0c37481dd09ba1ffc242834e80770e8402c84a3072e180c37b86ef16861c4437484dd041e0d3c1ae81188057113c54a4029811a00a2012c39704fd008608a88c4803f2bc4286401d8f22004e00980fc802f061c4e640138026338400b401395e214dc009801d003e17a42fa830e803f007429b8535073e005c0298159024a004c25e8501061e39442658020803b007c1bc808b003a14dc00980b10055007e2808125073e12f400980170706014c0ac8819096610fc21e8dcd0a31007629b839f002e014c0ac81250076004c1c184bd0a0239442fa8535099606e44128a49018e02c43c088a918a5005e578801f00260074092839f017e005c0ac85350049007e009801d070601240308013003a02fc0928af1009a0e7c00b8159003e12ec25e850101ce064c14c814880c3004c00e80bf0a6e2bc4026808b015e1404728853501b901361cf8013003a02fc00b8159003e049425e85ef0bba039a00ecaf10a6a0494009801d073e1404012824f00e635d2012c5010a6e0c3c72884cb0bea12f4010c82502ee292200ecaf10a6a004c29b8025003a0082015c4bb0706292406388850055007609284bb003a0e0c25e84cb104a29240638885016200ae620875a804b14dc0098125097a140472885f5099602d4012882501ba2922012c5990b360092010c12500261404728801d070614dc29a84bd073e14640368af11032022c0078021015e06440db8ca7033d007612c839f0a02097454f8d750a6e07b2009c01319c204940a8802b0a6a004c257804f009a022400e8061038606bc18889a105b2075200ec12502a200ac02680890a6a013c2578013073e03e403081c300f60b7400e40618a6a063c542883d051e198c15182af0d5a04ec39186fe809b004c1aa812502a200ac29a804f095e004c03081c3073e014c040803b156a056425e8dd91132020c0264061873e054403e802b0026014c030812500760e7c02981590a020d546ec83ef167e14a42ef82950d5a171a03ec1250056004c01d8ab501fe0e7c04281c500f901360268c5280f7049401d8ab5073e014c0ac81c5038601ec6ec812f0a5a0072040c125002600ec0a8802b156a03fc29a839f051e05040c781950be2169c03e80810572074c35b40838be2177c23a404d8a52057a015c01319c2049425e8013099600ec026812702a214d4257802b026a020c0e18189038a0614269831104a20b6416f8511057e132c1cf805302b200ec280835511320fbc6e685c7039a069c06a80d904e5020e1cf802b010a0b7416d815105f60494009803b00a60d5400e8082809f06fc0a9804e810b0494009803b1c920e7c029815906aa0174716402b824a05440268535095e004c029803b010a070c0c481851bd2026404e802b0116007c0588deb0eda1e0431981be813b177c14a82b88133049457881bd038a0e7c03e4085824a054402684bd0026132c01d8127024a00ec724839f00a605641aa8dd100ba2264041808507de04045948dcd0a6e177c30982951a72066c15c407d80a605641aa817c80a305a404c404d824a004c0a8804d0076014c3cc851706ca0e7c0ac850106aa01740be889907de373430980f2809b004c0928249049600ec029879906d20e7c0ac83550139004e0928151097a1404026853700a2004c29a806d00fa146457885f10bbe02cc04480a28167043c1fb84430aaa12cc0e78d428147140409285190bbe17c457880c5097a0e7c12786a90452)))) (q (q (ReplayFast.packedGroup 6 0x2e6a010c0370016004c578803a80170044005800f189601bc035801f0756314403b8c4c8017004405a800f1896313c45c80310026002c010849d004e314401b80c300b2391c00a4021917200b40108027804e0eac56d8b9b0dde1bcc02387b7152100860188c51004200da016c8b9006200dc6288adb071a00845cd81051a92115c6a8402187e2147c024401f871a0e2c6664011804200440078af1005a00dc0208013006214ec00f8a8319260e2c1828d5110aa12fc1e0813f1c9e318200fc3a101162a7c1c68383170e00fc378842f003e0852020c037002600ee54f8088805b0084008800f15e200b401b8031153e01641d08c3d008232445f1838b0076325c0f38e410ffe057421a818102ca074462f81a9120500ee1c58031170e354401d86f10782326433a8d4918be2b5c19d4041987a00c41ea8c5f1c862bd407186dd021236ea01fc31717f22e1a016c0210022003c5788c3d006e036c04881ab007e0c8c62f804117c6325c016818100ae2dd2020c059074a079c7208adf0ffe01e462d8169120608a41808923096e36242a68e4a807f00dc0dd8c5f07aa038a016c16902910086008800f005a0004009809900422eac0008b870de208542fa8b9c8043002c00980311a0e227c3fa815d064e14ec01f80ad029a01045418be500422a42020cd07170e1bc404182f50cea35240658498807f004c5958c92805b00440078001002600b45d5838308762e1c37884a90f9d00b61c78d07113e05740a480368023003c5788011010a00b40098001006e016454f88b900622f8c6488067187a042c720808118bd00b601b8af1001e00440098001074e079c54f87ff18b605a42738e5712b2245c25f8c3d1206317a008c011001e00c4578802d117200fc5f280370082016c09f8c611926369461f88a30de1016e6a486750de236946494041874a316c26a804111722f94018810b0cee1b5c19484bf18c22b4c61f404980ae042a01fc031071a0c5c5c386f10cea1b546a48049064d00b66458c8d006e00b46448b87007614ec647402d8742316c26a802d187206ec0c8803f00821c8c026404182d21ce2016c03113e500460078011191a031445c8b03071e341c61f838f00620eb45508d5101060bd437884bf078206d408480930cea20f455d8d49007e034a010c0cb146900461c6800f00620c5c5c386f11aa219d46a4804916562e92007c00f0022036c5c08b7f00422e0c370800f16ee00460078011188900a602e809c8023003c01480410052003c008805b01b600b202dc0290dc200460148011001e016c06d8c9c80b7016c6f14029801e008406d8cbf00522cbc6644029801e00846504011801e00a400880418026036c66086e10026328a016c8ed198100a600780210052004c66440298042003c5dc8b2b1995003e0208b67006e01040148af1004201045b6800f005a2d3404583a1153e01ca016c37f06a20f442628ae9105a2d345338d9b07ea016c45a84b70ffe09545398175088208b429e400f95e201040108b6d071e0d445e583d1098a20b4006800f005a0db40118b7b01aa13242618bed093a02ac2ee80610da1025e0f080968083010405c8041004202be01b808506a220b403f40858026322a03fc013187901060108af1008201fc634803718de036c0428c6d011214ec1c68c6b18e200ec1d6408987060e84045843b01ae027c28184a907e211946d981da80ff01040608b9e808712a46d44041806e0044045802115e20e8454f80411c4601cc1bf8bcb06a213141e8805b0086299c6cd84b70ffe22d41fa8a7304aa05d47178c5e80e72f2c1a884c507a20db42648b8480b70d44039404195e2388c6458381074201641a88d9b07de01fc02e833307fe0fec29d804f14ba271452c84f9041228ba008c0210022010402d80af01b60222057c43b09521f8409f8b3d11490106008802115e202bc5748041178102be010801115d22bc4595804119e90046008803681132efc4768bb280b7036c5de8b2b19cd00460108af10021008e2cf80888023026402d80b301b20dfc1e8885117960d442628011001a0db406e80af093a008c09f88308047008c1ad884d15e50376220814f1c5e04dc54782e302f2097c0818b4b096e0d3206cccf516562f02059c099070203642fa83d117960d44262800d005a0db426484c301aa02cc24e806081b30d4440a8bb51656323202dcc5f01b20f4446e805b175d03661a888151951035626184c907a20e040118b8917d902ce23986d102b22092057c02f10aa0ebc19d86ef1a122f3c6088d8d172902b60b08a8a80b72cac656402180422d8c01b80b30042016c056835114ce02d42968d1a815b02d41a88ac880f70e0428283c901c1016e010805b00df004c627405b97362cac6284027871e02ba010c037004e0084014c01316e10086059802700520084227807f16e100a657880b3004e008402d8e2300422dcc64a8029071a185c5a9402980b22a7c0788029178e01ba02dce2316e23254227807b02b61a5c1d08a9f07020d446cd83ef00b60ccc1fd8a08804300845b8801316e500865788b710082325401080ad12920352056cb4f015a2e2a010cc950042036406ac35101a903661a8894d07b21afc5bd40d5871a035440a861716b503561c6861716a902b66d286ef0e822d7a015cda500131bbc68481e10012) (q (ReplayFast.packedGroup 5 0x1a2401983c30df600a4068405b806e01a4086405781160332000c02b00260244000404d862e19f2024c27b0191011e009803080830234220809e807f029404f403d870203d201dc25b09d63572001c00318b100de0018c84806b000c5a040318006320a016c003190100ae0018c66804f000c5ee4025800633ca011c003190d00860018c7e803f000c671401d80062daa007c003193d002e0018c368013000c5d140059892000e002800b000602a40134003800a000c05f801e800b002c00480a9003e004c0028317006a00dc670835514ce003c08d84bf01fe12e400e80231899003e005811300110016005800901520012004c0030012003c01b8b9b00160d5401a801f0a7627cc010400f8006003a004cb990007000c005803719c20d540048025004f007c0098c50804b007c01a8003004a0e3c009853b00422a0c1ef40098006007c00980088043007c00581c30026380c010818e8007007c00980910006002c01b83550162009a001c01f004a002c0e1803706aa000c01a8013023612fc701818f0a76008626a828f1461000e0058037071e007c00181e119c20d54635802118e214ec0024029897e3842013c1e103e2267a012c01f002630fc0128035071e002c6a8804d078204fc013899b0e3e1fec5e94027803e004c61f804d027e00d408d84bf1c9e30c2012c0031865008e6c78c4a803f002c00f89ab000300046274021804a002a00fc00318d9003e001800b188a02a45cf4009800631ba002cc450007000c037800880070024009800b01522ea4005803706a6014c00f800900460e3c0078013004214e464c84a50c2e0ebc5f186f101e219d40c0810b000a000a010c0090026317a00fc07f0011003e05780098016210c01b8009043e002c01e801f00da003c058401f8012313a008cad30f7e216a004c00b0012322c4728c388013002c0048c9711ca30fa004c00b0152004404c80090042002c5fe83c1043e0d4c0298023174e031c4d48145173a2e4c00f81808043002c472802b1875007e4ce81828013002c054801101322ea4648807d00120eba008cce10015003e1a88d9b07de25241c080590742022c014833680170084005800f004e003c005801116e20c5c0098b6d16e62dbc6c3801e80230084005800f0022009e5b885f5002608543788b8716e50046010800b001e2dc40088b6d004e111c6e78e4d02ba004c5b98097169900460098010804f22e45a940118d3e0042010c00b16c9007e64a8da5171a0eaa008c04d16e5002e0088c4f00160044051400b801e00440098021003e002c18284bf006235441e085e90d5a075a010c0130022314400880211656) (ReplayFast.packedGroup 4 0x14ec018401b8742016a00ac001074a00540b6815502b605a422386e51c8e1f1c154800d003604c2013c08b0001004600083a5021a01641f88e23069e00ac26a800b074a01641a780111172009a008c011000500a654f84c310ea00ec275855b0ffe095401e8174802b05bc551400f831601a401a40098676009a000c0010011001e61385b88003001c0138001003a00c4019800b0d76017c0154001808e00dc0058001000e009c0c0811d15a2000a000c001038600a46e8800f0866043418c8880801f0084014800b1b8e000a000c00f01220004029835511b2001c5ea4001802a00e41918001000e2fdc0778bf4802b310c08e803915a208bc57a8015078202ec6f880e8802b00543454039805602440588007004e047401c8063119a1af41ab83d906d20064043804901d500a60138007808e00dc0028003009a0114003804b021a002c02e802b062e018400e8ce1005a13fc05b818106aa02440e1894100620194010814700510136001805d00560c5c030801d07360244077810d00a60d54670802d03c213fc05b81810016250404a80310d0e013401080658e52104c072406180c201740154061808e017c01b405d80ba00c400580650039017602e86810cea355c010803107a22374005405d808e225401b4033808e00da014cd490cee))) (q (q (ReplayFast.packedGroup 3 0x21e400c80a10406029a003c00100660e940b484a9000e1f52006c00115e2002c01183a502d2111c007801503820cac00c800d00aa04f41498056802b00042238169006600546138039027a00640d88071163208a40f18561160d0056000800f1b9e111c0b483a500662bc4133849b004a01d42028035026e014400a828d04060ea201ac00102d2006403882031b95009600081e505f60a4c1764023806612bc0278025006a00840008033004600b401b84310c060e5c49c873902ba13fc2414025800200cc7008d830ffe016a00fc0010066007c012400f801e000200fc069003d00e60008165017900d602d80008067) (ReplayFast.packedGroup 2 0xfbc71183a1001e2bc41c0807b121600a4262803f0d5900360188001004e14ec02383a500b60cf439c801102de00841c1843b019e010a003c003008e00c40008015001e00340a780070066360c2208af107061ca42fa80e501f61b6c207841107a6366c47f801f0082026c00b40158002006c000800d029e)) (q (ReplayFast.packedGroup 1 0x4c007802b000202a400e8317002600dc0038181005e13fc32e800b0ce61b4c04781971b7e04fc0048003097e0d82007c001004e0d4453380070252) (ReplayFast.packedGroup 0 0x280010006011c02d40038006003401640038062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24028 : (runProg 6 (evenMask 217) (s24028,get4 s24028 0) p24028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h36 h38 h52 h56 h70 h80 h85 h86 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u22 (R u21 (R u6 Z1098 6) 21) 22)
  have u18 := (R u22 (R u21 (R u6 Z1101 6) 21) 22)
  have u30 := (R u22 (R u21 (R u6 Z1103 6) 21) 22)
  have u54 := (R u22 (R u21 (R u6 Z1105 6) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s24028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4224,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u120 Z1236 120),Z5081,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2253 108),Z7255,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3211⟩,⟨⟨Z189,Z4450,Z189,Z189⟩,⟨(R u91 Z1425 91),Z5856,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2403,Z2403⟩,Z3384⟩,⟨⟨(R u91 Z554 91),Z4604,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1643,(R (R (R Z6340 u16 16) u54 54) u80 80),Z1643,Z1643⟩,(R u101 Z2729 101),Z3718⟩,⟨⟨(R Z878 u85 85),(R Z4777 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1937 101),(R Z6820 u24 24),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2976 121),(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,Z5180,Z1307,Z1307⟩,⟨(R u108 Z2269 108),(R (R Z7302 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3265⟩,⟨⟨Z348,Z4488,Z348,Z348⟩,⟨(R Z1499 u85 85),Z6169,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,(R (R Z7506 u18 18) u24 24),Z2438,Z2438⟩,Z3463⟩,⟨⟨(R u108 Z611 108),Z4644,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6494 u30 30),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2829 u56 56),Z3833⟩,⟨⟨(R u91 Z964 91),(R Z4819 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1997 101),(R (R Z7073 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3052,Z4088⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4304,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1369 27),(R Z5550 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2311 101),(R (R (R Z7410 u16 16) u18 18) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u120 Z3299 120)⟩,⟨⟨Z455,Z4534,Z455,Z455⟩,⟨(R Z1552 u86 86),(R (R Z6236 u16 16) u80 80),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u52 Z2544 52),(R (R Z7657 u24 24) u54 54),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3579⟩,⟨⟨(R u6 Z676 6),Z4682,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R Z1788 u36 36),(R Z6624 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u120 (R (R Z2910 u104 104) u116 116) 120),Z3875⟩,⟨⟨Z1026,(R (R Z4859 u8 8) u36 36),Z1026,Z1026⟩,⟨Z2117,(R Z7160 u54 54),Z2117,Z2117⟩,(R u121 Z3144 121),Z4126⟩⟩,⟨⟨⟨Z141,Z4414,Z141,Z141⟩,⟨(R u91 Z1393 91),(R Z5774 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z7442 u16 16) u30 30) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3331⟩,⟨⟨Z501,(R Z4570 u36 36),Z501,Z501⟩,⟨(R u91 Z1590 91),(R (R (R Z6308 u16 16) u30 30) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2598 52),(R Z7774 u104 104),(R u52 Z2598 52),(R u52 Z2598 52)⟩,Z3644⟩,⟨⟨(R Z747 u16 16),Z4730,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1889 101),(R (R (R Z6779 u16 16) u18 18) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2941 121),(R Z3988 u8 8)⟩,⟨⟨(R u21 Z1164 21),(R Z4886 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2163,(R (R Z7197 u16 16) u80 80),Z2163,Z2163⟩,Z3194,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4234,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u120 Z1246 120),(R Z5150 u36 36),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u108 Z2257 108),(R Z7271 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3234⟩,⟨⟨Z193,Z4462,Z193,Z193⟩,⟨(R u91 Z1429 91),(R (R Z5969 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R (R Z7474 u16 16) u80 80),Z2414,Z2414⟩,Z3415⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R Z1653 u80 80),(R (R Z6348 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u101 Z2740 101),Z3743⟩,⟨⟨Z924,(R Z4785 u8 8),Z924,Z924⟩,⟨(R u37 Z1959 37),(R Z6838 u30 30),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2980 121),(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1344,(R Z5276 u36 36),Z1344,Z1344⟩,⟨(R u108 Z2273 108),(R Z7314 u18 18),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3271⟩,⟨⟨Z385,Z4506,Z385,Z385⟩,⟨Z1532,(R (R Z6176 u16 16) u80 80),Z1532,Z1532⟩,⟨(R u108 Z2462 108),(R (R Z7516 u18 18) u30 30),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3519⟩,⟨⟨Z622,Z4652,Z622,Z622⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6516 u30 30),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u120 Z2837 120),Z3854⟩,⟨⟨(R u91 Z973 91),(R Z4833 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z7079 u16 16) u54 54) u80 80),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z3100 u116 116),Z4096⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4312,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1379 91),(R Z5712 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u120 Z3304 120)⟩,⟨⟨Z471,Z4546,Z471,Z471⟩,⟨(R u27 Z1559 27),(R Z6261 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R (R Z7675 u24 24) u54 54),Z2584,Z2584⟩,Z3614⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4690,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1813,Z6688,Z1813,Z1813⟩,(R u57 Z2929 57),Z3881⟩,⟨⟨Z1036,(R (R Z4863 u8 8) u36 36),Z1036,Z1036⟩,⟨(R u108 Z2145 108),(R Z7177 u30 30),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3158,Z4140⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4426,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),(R Z5781 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,(R (R Z7447 u16 16) u80 80),Z2374,Z2374⟩,Z3341⟩,⟨⟨Z508,(R Z4582 u36 36),Z508,Z508⟩,⟨(R u91 Z1597 91),(R (R Z6314 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2641 u116 116),Z7789,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3666⟩,⟨⟨Z765,(R Z4754 u8 8),Z765,Z765⟩,⟨(R u101 Z1893 101),(R (R Z6784 u16 16) u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2946,(R Z4000 u8 8)⟩,⟨⟨Z1193,(R Z4893 u8 8),Z1193,Z1193⟩,⟨(R Z2193 u44 44),(R (R Z7203 u18 18) u24 24),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3198,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5155 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),(R Z7284 u54 54),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3251⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨(R Z1470 u30 30),(R Z5988 u30 30),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,(R (R (R Z7480 u16 16) u54 54) u80 80),Z2429,Z2429⟩,Z3434⟩,⟨⟨(R Z589 u44 44),Z4624,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1657 u80 80),(R (R Z6372 u18 18) u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u120 Z2790 120),Z3756⟩,⟨⟨(R Z932 u86 86),(R Z4791 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1969 37),Z6883,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4058⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4282,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1351,(R Z5376 u36 36),Z1351,Z1351⟩,⟨(R u37 Z2278 37),(R (R (R (R Z7400 u16 16) u18 18) u30 30) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3280⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z4518,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨Z1539,Z6209,Z1539,Z1539⟩,⟨Z2488,(R (R Z7523 u18 18) u104 104),Z2488,Z2488⟩,Z3564⟩,⟨⟨Z656,Z4664,Z656,Z656⟩,⟨Z1755,Z6552,Z1755,Z1755⟩,(R u120 Z2841 120),Z3861⟩,⟨⟨(R u91 Z982 91),(R Z4843 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7085 u18 18),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z3112 57),Z4104⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4382 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1383 91),Z5737,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2333,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2333,Z2333⟩,(R u120 Z3308 120)⟩,⟨⟨Z484,(R Z4554 u36 36),Z484,Z484⟩,⟨(R u27 Z1566 27),(R (R (R Z6293 u16 16) u18 18) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u116 116),(R Z7695 u30 30),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3620⟩,⟨⟨Z716,Z4702,Z716,Z716⟩,⟨(R u108 Z1846 108),Z6748,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2933 121),Z3886⟩,⟨⟨(R Z1041 u116 116),(R Z4869 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z2154 108),Z7187,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z3182 u30 30) u54 54),Z4148⟩⟩,⟨⟨⟨Z178,Z4434,Z178,Z178⟩,⟨(R u27 Z1401 27),(R Z5788 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2379,(R (R Z7452 u16 16) u80 80),Z2379,Z2379⟩,Z3359⟩,⟨⟨Z512,(R Z4588 u36 36),Z512,Z512⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨Z2646,(R (R Z7816 u54 54) u104 104),Z2646,Z2646⟩,Z3690⟩,⟨⟨(R Z771 u80 80),(R Z4759 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 Z1897 101),(R (R (R Z6790 u16 16) u54 54) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2950 57),(R (R Z4010 u8 8) u36 36)⟩,⟨⟨(R Z1197 u85 85),(R Z4902 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2201 108),(R Z7210 u18 18),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3202,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5172,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R (R Z7297 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3259⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨(R Z1494 u85 85),(R (R Z6112 u16 16) u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,(R (R (R Z7487 u16 16) u54 54) u80 80),Z2433,Z2433⟩,Z3443⟩,⟨⟨(R u108 Z600 108),Z4632,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6461 u24 24) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2804 u86 86),Z3799⟩,⟨⟨Z936,(R Z4797 u8 8),Z936,Z936⟩,⟨(R u37 Z1973 37),(R (R (R Z7068 u16 16) u18 18) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4078⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4290,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1357,(R Z5381 u36 36),Z1357,Z1357⟩,⟨(R u37 Z2296 37),(R (R (R Z7405 u16 16) u18 18) u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3294⟩,⟨⟨(R u65 Z437 65),Z4526,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1548 u86 86),Z6225,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2525 121),(R (R Z7634 u24 24) u30 30),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3572⟩,⟨⟨Z668,Z4671,Z668,Z668⟩,⟨Z1762,(R Z6606 u104 104),Z1762,Z1762⟩,(R u120 Z2894 120),Z3866⟩,⟨⟨(R (R Z1010 u18 18) u24 24),(R Z4852 u8 8),(R (R Z1010 u18 18) u24 24),(R (R Z1010 u18 18) u24 24)⟩,⟨(R u121 Z2102 121),(R Z7112 u24 24),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3137 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4396,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1389 91),(R Z5768 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,(R (R (R (R Z7436 u16 16) u30 30) u80 80) u104 104),Z2345,Z2345⟩,Z3319⟩,⟨⟨Z492,(R Z4562 u36 36),Z492,Z492⟩,⟨(R u91 Z1580 91),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2592,Z7735,Z2592,Z2592⟩,Z3637⟩,⟨⟨(R Z722 u70 70),Z4722,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6759,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2937 121),(R Z3980 u8 8)⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),(R Z4876 u8 8),(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u108 Z2158 108),(R (R Z7192 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3187,Z4160⟩⟩,⟨⟨⟨Z185,Z4442,Z185,Z185⟩,⟨(R u91 Z1421 91),Z5851,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,(R (R (R Z7458 u16 16) u54 54) u80 80),Z2388,Z2388⟩,Z3376⟩,⟨⟨(R u91 Z541 91),Z4596,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u30 30),(R (R Z6328 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u30 30),(R (R (R Z1632 u16 16) u24 24) u30 30)⟩,(R u52 Z2662 52),Z3696⟩,⟨⟨(R Z775 u80 80),(R Z4765 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1902 101),(R (R Z6795 u18 18) u30 30),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2956 57),(R Z4022 u8 8)⟩,⟨⟨Z1232,Z5065,Z1232,Z1232⟩,⟨Z2222,(R Z7239 u30 30),Z2222,Z2222⟩,Z3206,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4226,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u120 Z1237 120),Z5082,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u108 Z2254 108),Z7259,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3219⟩,⟨⟨Z190,Z4452,Z190,Z190⟩,⟨(R u91 Z1426 91),(R Z5922 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,(R (R (R (R Z7465 u16 16) u54 54) u80 80) u104 104),Z2406,Z2406⟩,Z3385⟩,⟨⟨(R u91 Z557 91),Z4610,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1645,(R (R Z6341 u16 16) u80 80),Z1645,Z1645⟩,(R u101 Z2732 101),Z3719⟩,⟨⟨Z911,(R Z4781 u8 8),Z911,Z911⟩,⟨(R u101 Z1939 101),(R Z6823 u24 24),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2977 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4268,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1329 u18 18) u30 30),Z5184,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2270 108),(R (R (R Z7304 u16 16) u54 54) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3267⟩,⟨⟨Z349,Z4494,Z349,Z349⟩,⟨Z1527,(R (R Z6173 u16 16) u80 80),Z1527,Z1527⟩,⟨Z2443,(R (R (R Z7509 u18 18) u24 24) u54 54),Z2443,Z2443⟩,Z3465⟩,⟨⟨(R Z612 u80 80),Z4646,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,(R Z6496 u30 30),Z1712,Z1712⟩,(R Z2830 u56 56),Z3835⟩,⟨⟨(R u91 Z967 91),(R Z4823 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1998 101),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z3075 u44 44),Z4090⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1372 27),(R Z5616 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7423 u16 16) u24 24) u30 30) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3300⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1553,(R Z6237 u18 18),Z1553,Z1553⟩,⟨Z2573,(R (R Z7661 u24 24) u104 104),Z2573,Z2573⟩,Z3589⟩,⟨⟨Z678,Z4684,Z678,Z678⟩,⟨Z1799,(R Z6625 u104 104),Z1799,Z1799⟩,(R u120 (R (R Z2911 u104 104) u116 116) 120),Z3876⟩,⟨⟨Z1027,(R (R Z4860 u8 8) u36 36),Z1027,Z1027⟩,⟨Z2135,Z7165,Z2135,Z2135⟩,(R u121 Z3149 121),Z4128⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4416,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1394,(R Z5776 u36 36),Z1394,Z1394⟩,⟨Z2367,(R (R (R Z7443 u16 16) u30 30) u80 80),Z2367,Z2367⟩,Z3333⟩,⟨⟨Z504,(R Z4572 u36 36),Z504,Z504⟩,⟨(R u91 Z1591 91),(R (R Z6310 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2600 52),(R Z7775 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3645⟩,⟨⟨(R Z749 u16 16),Z4732,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 Z1890 101),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2942 121),(R Z3994 u8 8)⟩,⟨⟨Z1180,(R Z4887 u8 8),Z1180,Z1180⟩,⟨Z2168,(R (R (R Z7199 u16 16) u54 54) u80 80),Z2168,Z2168⟩,Z3195,Z4172⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4236,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u120 Z1247 120),(R Z5151 u36 36),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u108 Z2258 108),Z7278,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3237⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4464,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1430 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2416,(R (R (R Z7476 u16 16) u54 54) u80 80),Z2416,Z2416⟩,Z3417⟩,⟨⟨(R Z586 u16 16),Z4618,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1654,(R (R Z6360 u18 18) u30 30),Z1654,Z1654⟩,(R u120 Z2780 120),Z3746⟩,⟨⟨Z929,(R Z4787 u8 8),Z929,Z929⟩,⟨(R u37 Z1960 37),(R Z6875 u54 54),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2981 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4276 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1345,(R Z5330 u36 36),Z1345,Z1345⟩,⟨(R u108 Z2274 108),(R Z7347 u30 30),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3274⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4512,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1533,Z6197,Z1533,Z1533⟩,⟨(R u108 Z2467 108),(R (R (R Z7519 u18 18) u30 30) u54 54),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3521⟩,⟨⟨(R Z640 u5 5),Z4654,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1737 u38 38),(R Z6525 u30 30),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u120 Z2838 120),Z3858⟩,⟨⟨(R u91 Z977 91),(R Z4837 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7080 u16 16) u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3105,Z4098⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4370,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),(R Z5716 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u120 Z3305 120)⟩,⟨⟨Z472,Z4548,Z472,Z472⟩,⟨(R u27 Z1560 27),Z6273,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z7676 u24 24),Z2585,Z2585⟩,Z3615⟩,⟨⟨Z703,Z4692,Z703,Z703⟩,⟨Z1814,Z6731,Z1814,Z1814⟩,(R u121 Z2930 121),Z3882⟩,⟨⟨(R Z1037 u116 116),(R (R Z4865 u8 8) u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2147 108),Z7178,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3161,Z4142⟩⟩,⟨⟨⟨Z172,Z4428,Z172,Z172⟩,⟨(R u27 Z1398 27),(R Z5782 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,(R (R Z7448 u16 16) u80 80),Z2376,Z2376⟩,Z3351⟩,⟨⟨Z509,(R Z4584 u36 36),Z509,Z509⟩,⟨(R u91 Z1598 91),(R (R Z6315 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2642 u116 116),(R (R Z7805 u54 54) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3668⟩,⟨⟨Z766,(R Z4756 u8 8),Z766,Z766⟩,⟨(R u101 Z1894 101),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2947 57),(R Z4002 u8 8)⟩,⟨⟨Z1194,(R Z4895 u8 8),Z1194,Z1194⟩,⟨(R Z2194 u44 44),(R (R Z7204 u18 18) u30 30),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3199,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5156 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),(R (R (R Z7293 u16 16) u18 18) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3252⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4472,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1476,(R Z5997 u104 104),Z1476,Z1476⟩,⟨Z2430,(R (R Z7481 u16 16) u80 80),Z2430,Z2430⟩,Z3437⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4626,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1658 u80 80),(R Z6380 u18 18),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u120 Z2791 120),Z3758⟩,⟨⟨Z933,(R Z4793 u8 8),Z933,Z933⟩,⟨(R u37 Z1970 37),(R (R Z7038 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4060⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4284,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1352,(R Z5377 u36 36),Z1352,Z1352⟩,⟨(R u37 Z2285 37),(R (R (R Z7401 u16 16) u18 18) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3283⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4520,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1542,Z6211,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R Z7529 u18 18),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3566⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨Z1759,Z6564,Z1759,Z1759⟩,Z2858,Z3862⟩,⟨⟨Z985,(R Z4846 u8 8),Z985,Z985⟩,⟨(R u57 Z2067 57),(R Z7086 u18 18),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3118 57),Z4110⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4384 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1384 91),(R Z5758 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,(R (R (R Z7433 u16 16) u24 24) u80 80),Z2336,Z2336⟩,(R u120 Z3310 120)⟩,⟨⟨Z485,(R Z4556 u36 36),Z485,Z485⟩,⟨(R u27 Z1570 27),(R (R (R Z6294 u16 16) u18 18) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2589 u116 116),(R Z7699 u30 30),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3632⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4704,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1848,(R (R Z6749 u16 16) u80 80),Z1848,Z1848⟩,(R u121 Z2934 121),(R Z3974 u8 8)⟩,⟨⟨(R u22 (R u21 Z1043 21) 22),(R Z4873 u8 8),(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u108 Z2155 108),(R (R (R Z7188 u16 16) u18 18) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R Z3183 u30 30) u54 54),(R Z4150 u36 36)⟩⟩,⟨⟨⟨Z181,Z4436,Z181,Z181⟩,⟨(R u27 Z1402 27),Z5829,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2380,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2380,Z2380⟩,Z3372⟩,⟨⟨(R u27 Z518 27),Z4590,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1629 u16 16) u30 30),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u52 Z2649 52),(R Z7817 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3691⟩,⟨⟨(R Z772 u80 80),(R Z4761 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 Z1898 101),(R (R Z6791 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R Z1198 u85 85),(R Z4903 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2203 108),(R (R Z7212 u18 18) u54 54),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3203,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4260,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5175,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2266 108),(R (R Z7298 u16 16) u80 80),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3260⟩,⟨⟨Z335,Z4482,Z335,Z335⟩,⟨(R Z1495 u85 85),(R Z6116 u18 18),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,(R (R Z7488 u16 16) u80 80),Z2434,Z2434⟩,Z3446⟩,⟨⟨Z605,Z4638,Z605,Z605⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6469 u24 24),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2806,Z3823⟩,⟨⟨(R u27 Z941 27),(R Z4798 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1974 37),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4080⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z5410,Z1358,Z1358⟩,⟨(R u101 Z2304 101),(R (R (R Z7406 u16 16) u18 18) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u65 Z441 65),Z4528,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1549,Z6227,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R Z7643 u24 24),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3574⟩,⟨⟨Z669,Z4672,Z669,Z669⟩,⟨Z1763,(R Z6608 u104 104),Z1763,Z1763⟩,(R u120 Z2900 120),Z3868⟩,⟨⟨Z1016,(R Z4856 u8 8),Z1016,Z1016⟩,⟨(R u121 Z2106 121),(R Z7116 u24 24),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3138 121),Z4118⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4402,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1390 91),(R Z5769 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R (R (R Z7438 u16 16) u30 30) u80 80),Z2348,Z2348⟩,Z3321⟩,⟨⟨Z497,(R Z4564 u36 36),Z497,Z497⟩,⟨(R u91 Z1584 91),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u116 116),Z7739,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3639⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4724,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u37 Z1879 37),(R Z6761 u54 54),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2938 121),(R Z3982 u8 8)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4880 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2159 108),(R (R Z7193 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3188,Z4162⟩⟩,⟨⟨⟨Z186,Z4444,Z186,Z186⟩,⟨(R u91 Z1422 91),Z5852,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,(R (R Z7459 u16 16) u80 80),Z2389,Z2389⟩,Z3378⟩,⟨⟨(R u91 Z544 91),Z4598,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1634,(R (R Z6329 u16 16) u80 80),Z1634,Z1634⟩,(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3708⟩,⟨⟨Z776,(R Z4766 u8 8),Z776,Z776⟩,⟨(R u101 Z1903 101),(R (R Z6803 u18 18) u54 54),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2973 121),(R Z4024 u8 8)⟩,⟨⟨Z1233,Z5066,Z1233,Z1233⟩,⟨(R u108 Z2250 108),(R Z7242 u30 30),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3207,(R Z4214 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4228,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1244,Z5083,Z1244,Z1244⟩,⟨(R u108 Z2255 108),(R Z7266 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3232⟩,⟨⟨Z191,Z4458,Z191,Z191⟩,⟨(R u91 Z1427 91),Z5946,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2407,Z2407⟩,Z3388⟩,⟨⟨(R u91 Z558 91),Z4612,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1647,(R (R Z6342 u16 16) u80 80),Z1647,Z1647⟩,(R u101 Z2734 101),Z3722⟩,⟨⟨Z913,(R Z4782 u8 8),Z913,Z913⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6833 u30 30),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u121 Z2978 121),(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4270,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1330 u30 30),Z5190,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2271 108),(R (R Z7305 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3268⟩,⟨⟨Z350,Z4502,Z350,Z350⟩,⟨Z1529,(R (R Z6174 u16 16) u80 80),Z1529,Z1529⟩,⟨Z2449,(R (R Z7512 u18 18) u30 30),Z2449,Z2449⟩,Z3512⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6497 u30 30),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2831 u56 56),Z3840⟩,⟨⟨(R u91 Z970 91),(R Z4826 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1999 101),(R (R Z7076 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u108 Z3090 108),Z4092⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R u27 Z1377 27),(R Z5665 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u120 Z3301 120)⟩,⟨⟨Z460,Z4542,Z460,Z460⟩,⟨(R u27 Z1554 27),(R Z6249 u30 30),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R (R Z7662 u24 24) u104 104),Z2574,Z2574⟩,Z3595⟩,⟨⟨(R u6 Z680 6),Z4686,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1811,(R Z6664 u54 54),Z1811,Z1811⟩,(R u57 Z2915 57),Z3879⟩,⟨⟨Z1029,(R (R Z4861 u8 8) u36 36),Z1029,Z1029⟩,⟨(R Z2140 u44 44),(R (R Z7173 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3150 121),Z4134⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4420,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),(R Z5778 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2368,(R (R Z7444 u16 16) u80 80),Z2368,Z2368⟩,Z3337⟩,⟨⟨Z506,(R Z4578 u36 36),Z506,Z506⟩,⟨(R u91 Z1592 91),(R (R Z6312 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R Z7784 u54 54),Z2632,Z2632⟩,Z3661⟩,⟨⟨Z761,(R Z4751 u8 8),Z761,Z761⟩,⟨(R u101 Z1891 101),(R (R (R Z6782 u16 16) u30 30) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2943 121),(R Z3996 u8 8)⟩,⟨⟨Z1182,(R Z4888 u8 8),Z1182,Z1182⟩,⟨Z2170,(R (R Z7200 u16 16) u80 80),Z2170,Z2170⟩,Z3196,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4242,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1248 u86 86),(R Z5152 u36 36),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2259 108),(R Z7280 u54 54),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3240⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4466,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1446,(R (R Z5972 u16 16) u80 80),Z1446,Z1446⟩,⟨Z2418,(R (R Z7477 u16 16) u80 80),Z2418,Z2418⟩,Z3432⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4620,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1655 u80 80),(R Z6368 u18 18),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 Z2781 120),Z3750⟩,⟨⟨(R Z930 u86 86),(R (R Z4789 u8 8) u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1961 37),Z6876,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2982 121),Z4052⟩⟩,⟨⟨⟨Z35,Z4278,Z35,Z35⟩,⟨Z1347,(R Z5373 u36 36),Z1347,Z1347⟩,⟨(R u108 Z2275 108),(R Z7371 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3276⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R Z4514 u36 36),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1536,(R Z6201 u104 104),Z1536,Z1536⟩,⟨(R u108 Z2473 108),(R (R Z7520 u18 18) u30 30),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3524⟩,⟨⟨(R Z643 u5 5),Z4656,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1750,Z6536,Z1750,Z1750⟩,(R u120 Z2839 120),Z3859⟩,⟨⟨(R u91 Z979 91),(R Z4840 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7081 u16 16) u80 80),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z3106 57),Z4100⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1381 91),Z5735,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2325,Z2325⟩,Z3306⟩,⟨⟨Z475,Z4550,Z475,Z475⟩,⟨(R u27 Z1564 27),Z6276,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,(R Z7680 u24 24),Z2586,Z2586⟩,Z3616⟩,⟨⟨Z704,Z4698,Z704,Z704⟩,⟨Z1815,(R (R Z6733 u16 16) u80 80),Z1815,Z1815⟩,(R u121 Z2931 121),Z3883⟩,⟨⟨(R Z1038 u116 116),(R (R Z4866 u8 8) u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2148,Z7182,Z2148,Z2148⟩,(R (R Z3180 u30 30) u54 54),Z4144⟩⟩,⟨⟨⟨Z175,(R Z4430 u36 36),Z175,Z175⟩,⟨(R u27 Z1399 27),(R Z5786 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,(R (R (R Z7450 u16 16) u54 54) u80 80),Z2377,Z2377⟩,Z3352⟩,⟨⟨Z510,(R Z4586 u36 36),Z510,Z510⟩,⟨Z1603,(R (R Z6316 u16 16) u80 80),Z1603,Z1603⟩,⟨(R Z2644 u116 116),(R Z7810 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3670⟩,⟨⟨Z768,(R Z4757 u8 8),Z768,Z768⟩,⟨(R u101 Z1895 101),(R (R Z6787 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2948 57),(R Z4006 u8 8)⟩,⟨⟨(R Z1195 u85 85),(R Z4896 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2197 108),(R Z7205 u18 18),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3200,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4250,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5165,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2263 108),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3257⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4474 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1477,(R (R Z6109 u16 16) u80 80),Z1477,Z1477⟩,⟨Z2431,(R (R Z7482 u16 16) u80 80),Z2431,Z2431⟩,Z3439⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4628,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1659,(R Z6384 u18 18),Z1659,Z1659⟩,(R u120 Z2793 120),Z3762⟩,⟨⟨(R Z934 u86 86),(R Z4794 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1971 37),(R Z7050 u54 54),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4072⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4286,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1355,(R Z5379 u36 36),Z1355,Z1355⟩,⟨(R u37 Z2291 37),(R (R (R Z7402 u16 16) u18 18) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3291⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4522,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨Z1545,Z6213,Z1545,Z1545⟩,⟨(R u57 Z2493 57),(R (R Z7536 u18 18) u54 54),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3569⟩,⟨⟨Z665,Z4668,Z665,Z665⟩,⟨Z1760,(R Z6569 u104 104),Z1760,Z1760⟩,(R u120 Z2887 120),Z3863⟩,⟨⟨Z989,(R Z4847 u8 8),Z989,Z989⟩,⟨(R u121 Z2096 121),(R Z7089 u18 18),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3132 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4386,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1387 91),(R Z5760 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R (R (R Z7434 u16 16) u30 30) u80 80),Z2341,Z2341⟩,Z3313⟩,⟨⟨Z486,(R Z4558 u36 36),Z486,Z486⟩,⟨(R u27 Z1571 27),(R (R (R Z6296 u16 16) u18 18) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u116 116),(R (R Z7702 u30 30) u54 54),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3633⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4706,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u108 Z1853 108),(R Z6750 u18 18),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2935 121),(R Z3976 u8 8)⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),(R Z4874 u8 8),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z2156 108),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R (R Z3184 u30 30) u54 54),Z4154⟩⟩,⟨⟨⟨Z182,Z4438,Z182,Z182⟩,⟨(R u27 Z1403 27),Z5840,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2381,(R (R Z7455 u16 16) u80 80),Z2381,Z2381⟩,Z3373⟩,⟨⟨(R u27 Z522 27),Z4592,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u30 30),(R (R Z6325 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u30 30),(R (R (R Z1630 u16 16) u24 24) u30 30)⟩,⟨(R u52 Z2651 52),(R Z7840 u54 54),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3692⟩,⟨⟨(R Z773 u80 80),(R Z4762 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1899 101),(R (R Z6792 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57),(R Z4016 u8 8)⟩,⟨⟨Z1199,Z4988,Z1199,Z1199⟩,⟨(R u108 Z2205 108),(R Z7229 u24 24),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3204,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5177,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2267 108),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3262⟩,⟨⟨Z346,Z4484,Z346,Z346⟩,⟨Z1496,(R Z6137 u104 104),Z1496,Z1496⟩,⟨Z2435,(R (R Z7503 u18 18) u24 24),Z2435,Z2435⟩,Z3456⟩,⟨⟨(R u108 Z606 108),Z4640,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6472 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2824,Z3824⟩,⟨⟨(R u27 Z945 27),(R Z4813 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1995 101),(R (R (R Z7071 u16 16) u30 30) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1363 27),Z5411,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),(R (R (R (R Z7408 u16 16) u18 18) u54 54) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3297⟩,⟨⟨(R u65 Z443 65),Z4530,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1550 u86 86),(R (R Z6233 u16 16) u80 80),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2537,(R Z7650 u24 24),Z2537,Z2537⟩,Z3575⟩,⟨⟨Z670,Z4674,Z670,Z670⟩,⟨Z1765,(R Z6609 u104 104),Z1765,Z1765⟩,(R u120 (R (R Z2906 u104 104) u116 116) 120),Z3873⟩,⟨⟨Z1018,(R Z4857 u8 8),Z1018,Z1018⟩,⟨(R u121 Z2109 121),Z7139,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3142 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4410,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1391 91),(R Z5771 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z7439 u16 16) u30 30) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3323⟩,⟨⟨Z498,(R Z4566 u36 36),Z498,Z498⟩,⟨(R u91 Z1585 91),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R Z7746 u104 104),Z2594,Z2594⟩,Z3641⟩,⟨⟨Z724,Z4726,Z724,Z724⟩,⟨(R u37 Z1885 37),(R (R Z6764 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121),(R Z3984 u8 8)⟩,⟨⟨Z1148,(R Z4882 u8 8),Z1148,Z1148⟩,⟨Z2160,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2160,Z2160⟩,Z3192,Z4164⟩⟩,⟨⟨⟨Z187,Z4446,Z187,Z187⟩,⟨(R u91 Z1423 91),Z5854,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,(R (R Z7460 u16 16) u80 80),Z2392,Z2392⟩,Z3380⟩,⟨⟨(R u91 Z548 91),Z4600,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1636,(R (R Z6332 u16 16) u80 80),Z1636,Z1636⟩,Z2700,Z3713⟩,⟨⟨(R u65 Z859 65),(R Z4767 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1904 101),(R (R Z6818 u24 24) u30 30),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2974 121),(R Z4028 u8 8)⟩,⟨⟨(R u120 Z1234 120),Z5072,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2251 108),(R (R Z7245 u30 30) u54 54),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3208,(R Z4216 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4232,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u120 Z1245 120),Z5085,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2256 108),(R Z7267 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3233⟩,⟨⟨Z192,Z4460,Z192,Z192⟩,⟨(R u91 Z1428 91),Z5964,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2411,Z2411⟩,Z3390⟩,⟨⟨Z560,Z4614,Z560,Z560⟩,⟨Z1650,(R (R Z6344 u16 16) u80 80),Z1650,Z1650⟩,(R u101 Z2738 101),Z3724⟩,⟨⟨Z918,(R Z4783 u8 8),Z918,Z918⟩,⟨Z1958,(R (R Z6836 u30 30) u54 54),Z1958,Z1958⟩,(R u121 Z2979 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1331 u18 18),Z5191,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2272 108),(R (R Z7309 u18 18) u30 30),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3270⟩,⟨⟨Z352,Z4504,Z352,Z352⟩,⟨Z1530,(R (R Z6175 u16 16) u80 80),Z1530,Z1530⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7513 u18 18) u30 30),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3514⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6513 u30 30),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u120 Z2834 120),Z3841⟩,⟨⟨(R u91 Z971 91),(R Z4831 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z2000 101),(R (R Z7077 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u108 Z3094 108),Z4094⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4310,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1378 91),(R Z5671 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3303⟩,⟨⟨Z466,Z4544,Z466,Z466⟩,⟨(R u27 Z1558 27),Z6257,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2577,(R Z7673 u24 24),Z2577,Z2577⟩,Z3613⟩,⟨⟨(R u6 Z689 6),Z4688,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1812,Z6665,Z1812,Z1812⟩,(R u57 Z2924 57),Z3880⟩,⟨⟨Z1032,(R (R Z4862 u8 8) u36 36),Z1032,Z1032⟩,⟨(R u108 Z2144 108),(R Z7174 u18 18),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3155,Z4138⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4422,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1396 27),(R Z5780 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2371,Z2371⟩,Z3339⟩,⟨⟨Z507,(R Z4580 u36 36),Z507,Z507⟩,⟨(R u91 Z1596 91),(R (R Z6313 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,Z7785,Z2639,Z2639⟩,Z3663⟩,⟨⟨Z764,(R Z4752 u8 8),Z764,Z764⟩,⟨(R u101 Z1892 101),(R (R Z6783 u16 16) u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2945 121),(R Z3998 u8 8)⟩,⟨⟨Z1184,(R Z4891 u8 8),Z1184,Z1184⟩,⟨(R Z2191 u44 44),(R (R Z7201 u16 16) u80 80),(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3197,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4244,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R Z5154 u36 36),Z1254,Z1254⟩,⟨(R u108 Z2260 108),Z7282,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3245⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4468,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1461 21),(R Z5986 u30 30),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2427,(R (R Z7478 u16 16) u80 80),Z2427,Z2427⟩,Z3433⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4622,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1656 u80 80),(R (R Z6369 u18 18) u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2784,Z3752⟩,⟨⟨(R Z931 u86 86),(R Z4790 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1962 37),(R Z6882 u54 54),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2998,Z4056⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4280,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1350,(R Z5375 u36 36),Z1350,Z1350⟩,⟨Z2276,(R (R (R (R Z7399 u16 16) u18 18) u24 24) u80 80),Z2276,Z2276⟩,Z3277⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4516 u36 36),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1538,(R Z6202 u104 104),Z1538,Z1538⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7522 u18 18),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3563⟩,⟨⟨Z647,Z4662,Z647,Z647⟩,⟨Z1752,(R Z6538 u104 104),Z1752,Z1752⟩,(R u120 Z2840 120),Z3860⟩,⟨⟨(R u91 Z980 91),(R Z4842 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7084 u18 18) u30 30),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3110 57),Z4102⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1382 91),Z5736,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R (R (R (R Z7431 u16 16) u24 24) u54 54) u80 80),Z2329,Z2329⟩,(R u120 Z3307 120)⟩,⟨⟨Z478,Z4552,Z478,Z478⟩,⟨(R u27 Z1565 27),Z6285,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2587,(R Z7688 u30 30),Z2587,Z2587⟩,Z3619⟩,⟨⟨Z707,Z4700,Z707,Z707⟩,⟨Z1817,(R Z6745 u54 54),Z1817,Z1817⟩,(R u121 Z2932 121),Z3885⟩,⟨⟨(R Z1040 u116 116),(R (R Z4867 u8 8) u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2152,(R Z7185 u54 54),Z2152,Z2152⟩,(R Z3181 u30 30),Z4146⟩⟩,⟨⟨⟨Z176,(R Z4432 u36 36),Z176,Z176⟩,⟨(R u27 Z1400 27),(R Z5787 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2378,(R (R Z7451 u16 16) u80 80),Z2378,Z2378⟩,Z3353⟩,⟨⟨Z511,(R Z4587 u36 36),Z511,Z511⟩,⟨Z1606,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1606,Z1606⟩,⟨(R Z2645 u116 116),(R Z7811 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3689⟩,⟨⟨Z770,(R (R Z4758 u8 8) u36 36),Z770,Z770⟩,⟨(R u101 Z1896 101),(R (R Z6788 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2949 57),(R Z4008 u8 8)⟩,⟨⟨(R Z1196 u85 85),(R Z4901 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2198 108),(R Z7209 u18 18),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3201,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4252,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5171,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2264 108),(R (R (R Z7296 u16 16) u30 30) u80 80),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3258⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4476 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1483,(R (R Z6110 u16 16) u80 80),Z1483,Z1483⟩,⟨Z2432,(R (R (R Z7486 u16 16) u54 54) u80 80),Z2432,Z2432⟩,Z3441⟩,⟨⟨(R u108 Z595 108),Z4630,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6396 u18 18),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2796,Z3763⟩,⟨⟨(R Z935 u86 86),(R Z4796 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1972 37),(R (R Z7053 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4076⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4288,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z5380 u36 36),Z1356,Z1356⟩,⟨(R u37 Z2294 37),(R (R (R (R Z7403 u16 16) u18 18) u80 80) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z411 1),Z4524,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1547 u86 86),(R Z6224 u54 54),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2516 121),(R (R Z7564 u18 18) u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3570⟩,⟨⟨Z666,Z4670,Z666,Z666⟩,⟨Z1761,(R Z6605 u104 104),Z1761,Z1761⟩,(R u120 Z2889 120),Z3864⟩,⟨⟨(R u52 Z999 52),(R (R Z4849 u8 8) u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2100 121),(R (R Z7092 u18 18) u54 54),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3136 121),Z4114⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4388,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1388 91),(R Z5767 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R (R (R Z7435 u16 16) u30 30) u80 80),Z2342,Z2342⟩,Z3317⟩,⟨⟨Z488,(R Z4560 u36 36),Z488,Z488⟩,⟨(R u27 Z1572 27),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u116 116),(R Z7703 u30 30),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3635⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4708,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u108 Z1859 108),(R Z6753 u30 30),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2936 121),(R Z3978 u8 8)⟩,⟨⟨(R u22 (R u21 Z1049 21) 22),(R Z4875 u8 8),(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u108 Z2157 108),(R (R (R Z7191 u16 16) u30 30) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3186,Z4156⟩⟩,⟨⟨⟨Z184,Z4440,Z184,Z184⟩,⟨(R u27 Z1404 27),Z5850,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,(R (R Z7456 u16 16) u80 80),Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u27 Z531 27),Z4594,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6326 u16 16) u80 80),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u52 Z2656 52),Z3694⟩,⟨⟨(R Z774 u80 80),(R Z4763 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1901 101),(R (R Z6794 u18 18) u24 24),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57),(R Z4020 u8 8)⟩,⟨⟨(R Z1200 u85 85),(R Z5020 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2207,(R Z7236 u24 24),Z2207,Z2207⟩,Z3205,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4264,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5178,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z7301 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3264⟩,⟨⟨Z347,Z4486,Z347,Z347⟩,⟨(R Z1498 u85 85),Z6145,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,(R (R (R Z7504 u18 18) u24 24) u104 104),Z2437,Z2437⟩,Z3460⟩,⟨⟨(R u108 Z607 108),Z4642,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6473 u24 24),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2827 u56 56),Z3830⟩,⟨⟨(R u27 Z954 27),(R (R Z4816 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1996 101),(R (R Z7072 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4302,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1365 27),(R Z5548 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2310 101),(R (R (R Z7409 u16 16) u18 18) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u65 Z450 65),Z4532,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1551 u86 86),(R (R Z6234 u16 16) u80 80),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,(R Z7654 u24 24),Z2541,Z2541⟩,Z3578⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R Z1787 u36 36),(R Z6621 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u120 (R (R Z2908 u104 104) u116 116) 120),Z3874⟩,⟨⟨Z1021,(R Z4858 u8 8),Z1021,Z1021⟩,⟨Z2112,(R Z7142 u54 54),Z2112,Z2112⟩,(R u121 Z3143 121),Z4122⟩⟩,⟨⟨⟨Z139,Z4412,Z139,Z139⟩,⟨(R u91 Z1392 91),(R Z5773 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u38 38),(R (R (R (R Z7441 u16 16) u30 30) u54 54) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3326⟩,⟨⟨Z499,(R Z4568 u36 36),Z499,Z499⟩,⟨(R u91 Z1586 91),(R (R (R Z6305 u16 16) u30 30) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2597 52),(R Z7771 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3642⟩,⟨⟨Z739,Z4728,Z739,Z739⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6776 u54 54),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2940 121),(R Z3986 u8 8)⟩,⟨⟨(R u21 Z1160 21),(R Z4883 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2161,(R (R Z7196 u16 16) u80 80),Z2161,Z2161⟩,Z3193,Z4166⟩⟩,⟨⟨⟨Z188,Z4448,Z188,Z188⟩,⟨(R u91 Z1424 91),Z5855,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u91 Z550 91),Z4602,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1641,(R (R (R Z6338 u16 16) u54 54) u80 80),Z1641,Z1641⟩,(R u37 (R u21 Z2716 21) 37),Z3716⟩,⟨⟨(R u65 Z866 65),(R Z4776 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1936 101),(R Z6819 u24 24),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2975 121),(R Z4032 u8 8)⟩,⟨⟨Z1235,(R Z5078 u36 36),Z1235,Z1235⟩,⟨(R u108 Z2252 108),Z7251,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3210,Z4222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24028 ok24028)
