import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s41293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 8707800059272789360708) (lf 57349)) (node (lf 11745419427) (lf 954862086377865268) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 102266661453876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 130852890460196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436219407) (lf 3547567) (lf 5436219407) (lf 5436219407)) (node (lf 91277957943850287122137102) (lf 14228676692) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 138553901154406) (lf 1744981) (lf 1744981)) (node (lf 7449960547) (lf 1153002877057400844) (lf 7449960547) (lf 7449960547))) (node (node (lf 10404368998033204142098) (lf 3260783) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466519) (lf 7084324429206577840156) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 135805256138764) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8121131109) (lf 8117234003248553295886) (lf 8121131109) (lf 8121131109))) (node (node (lf 53330676293657) (lf 1026927927893983260) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 9150620974244193681436) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 14764703756) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8389566557) (lf 1044923081459761178) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1204359) (lf 3293455) (lf 8191345275000580702288) (lf 1204359)) (node (lf 101716705222821) (lf 900827140340645946) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 105565599039546) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 129755526299716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 1144037463741677664) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 417818) (lf 117112149942421) (lf 117112149942421)) (node (lf 13429788191944845590572) (lf 990879885126008844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (node (lf 3825541145) (lf 9297942725255005323292) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 1112485875721568288) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 8117360104038119899150) (lf 16443547861) (lf 16443547861))) (node (node (lf 1008911880453079192) (lf 900806796221415454) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819226783) (lf 9371954882630858309662) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976316379168) (lf 127552879132686) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70927023726687) (lf 1062970465587003418) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630814725) (lf 3326235) (lf 9445795942803289505896) (lf 4630814725)) (node (lf 1417261) (lf 954868683447631936) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 9076870067985174806694) (lf 122060555403356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957885309060) (lf 3244381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 1144050654123114616) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 16577511494) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 110621361574202983892762670) (lf 1044931877552914444) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 52229017165851) (lf 900827138058944536) (lf 52229017165851) (lf 52229017165851)) (node (lf 1007675) (lf 9371783744745506291740) (lf 1007675) (lf 1007675)) (node (lf 12839492374438441811996) (lf 1112510067393658948) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259417144) (lf 8781650056275731136526) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88255274414894044026257412) (lf 900812293779554344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194036617376) (lf 7084360466799689891884) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345474209) (lf 140747421515796) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841401) (lf 8781587015776552484896) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1206988891270258692) (lf 3440943) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 59926672416781) (lf 963880280748900424) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 136352864600136) (lf 6510223433) (lf 6510223433)) (node (lf 128108608659625) (lf 720654007852449804) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1261025489527685140) (lf 3359079) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1098979476296319140) (lf 86871887822876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101255833) (lf 16577839214) (lf 15101255833) (lf 15101255833)) (node (lf 2056437) (lf 999913472794427404) (lf 2056437) (lf 2056437))) (node (node (lf 999903581619609742) (lf 878294296783290396) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8389091373) (lf 9150539909450900865052) (lf 8389091373) (lf 8389091373)) (node (lf 53332690001951) (lf 1112516666074136668) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 8117450179329202356244) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905692565637) (lf 13087637548) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953868501719538221060) (lf 9371846803936382615596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162520133) (lf 108862389141536) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969569) (lf 8707800041680603316260) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 9445723865418042146884) (lf 155655)) (node (lf 15503515783) (lf 1026919680415924276) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575462789314) (lf 9298023803242437673012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 134705812644037) (lf 114361021104176) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5436219425) (lf 3260741) (lf 5436219425) (lf 5436219425)) (node (lf 131404458762415) (lf 1035945571368353878) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995510293) (lf 139654889193596) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007723) (lf 108856348983308) (lf 1007723) (lf 1007723))) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 8412490002516081475612) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 1112477078420455438) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 7231844330904412749838) (lf 8389566549) (lf 8389566549))) (node (node (lf 123705863954589) (lf 1116978478823964700) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 139648446742556) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 15972810764) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 936838887815544858) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335435) (lf 3277077) (lf 8560289163674697580624) (lf 1335435)) (node (lf 828759099802173604) (lf 1008908580441292858) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399365) (lf 123157785346106) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777123) (lf 120959567364166) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339626131) (lf 3260753) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477613) (lf 1135032459752079460) (lf 4362477613) (lf 4362477613)) (node (lf 16443416773) (lf 12013797408) (lf 16443416773) (lf 16443416773)) (node (lf 139104127590573) (lf 1071944679626637324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 7379508363183486566428) (lf 12416622761) (lf 12416622761)) (node (lf 53332555816989) (lf 1071944679626792992) (lf 53332555816989) (lf 53332555816989)) (node (lf 1040503) (lf 7674728318260832927758) (lf 1040503) (lf 1040503))) (node (node (lf 319523) (lf 1008913529518686238) (lf 319523) (lf 319523)) (node (lf 8657575993) (lf 94569274638376) (lf 8657575993) (lf 8657575993)) (node (lf 123710025212065) (lf 9932324884) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985919) (lf 9445471644047699640352) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 1008913531800387648) (lf 7315267629) (lf 7315267629)) (node (lf 128657491771530) (lf 138551351017536) (lf 128657491771530) (lf 128657491771530)) (node (lf 57731273498665) (lf 140752253354076) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838725143) (lf 3162463) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 6346382606463792283672) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 16577593424) (lf 14967038103) (lf 14967038103)) (node (lf 139654017663206) (lf 990899676335603724) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 52228882915343) (lf 1035911486507892760) (lf 52228882915343) (lf 52228882915343)) (node (lf 137451705688242) (lf 9298023790048298139676) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103053766813) (lf 1112519962998456388) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114361) (lf 936830091722440724) (lf 16712114361) (lf 16712114361))) (node (node (lf 125905424130211) (lf 1008898684836642856) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 7084387488397454164012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 13153894426) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808577) (lf 9445723845626832846880) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 5301985295) (lf 3522869) (lf 5301985295) (lf 5301985295)) (node (lf 7315234829) (lf 1035937874786959432) (lf 7315234829) (lf 7315234829)) (node (lf 1712328) (lf 139652204838996) (lf 1712328) (lf 1712328)) (node (lf 136904835899593) (lf 999877188910170124) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1261038684137005076) (lf 3211625) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 466983) (lf 6346436651858344083484) (lf 466983) (lf 466983)) (node (lf 15101239497) (lf 12012699660) (lf 15101239497) (lf 15101239497)) (node (lf 2056439) (lf 1153035862406725644) (lf 2056439) (lf 2056439))) (node (node (lf 2214846493) (lf 878297595318222876) (lf 2214846493) (lf 2214846493)) (node (lf 8389140533) (lf 9371909845535072895004) (lf 8389140533) (lf 8389140533)) (node (lf 69825364418591) (lf 1153049059969204328) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 8560226080294565445652) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412490009117514285188) (lf 900815592314437678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404162) (lf 9371954890327439704108) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 64328477483045) (lf 127554087092256) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304224751809) (lf 8707746005082144538672) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 8191291226307494019142) (lf 548899)) (node (lf 57728185999397) (lf 13087703092) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 9298167918430513791028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134706081079461) (lf 129754184122416) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 855780697969049742) (lf 1144031962425442390) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308438262509879316) (lf 974860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040943843) (lf 127550328356876) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129505521691) (lf 3506547) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 6862972507520915324956) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 882803943187972116) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 7231862345302922264590) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677893785) (lf 1144000076588236828) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341855) (lf 7895981169550786134046) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329681) (lf 87970459942926) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527069) (lf 1044942872669356058) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597603) (lf 3473689) (lf 8781695128555888640080) (lf 1597603)) (node (lf 1044936280432255142) (lf 13087752250) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044949476249747652) (lf 126456320278586) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608413863) (lf 130855172161606) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 99516071190661) (lf 3359063) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783081) (lf 16644137080) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330671253) (lf 16577232932) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135037413930598572) (lf 936838887815544844) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6241361933) (lf 3178881) (lf 6241361933) (lf 6241361933)) (node (lf 12953526425) (lf 7084387479601361141788) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 1153057305299779620) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 7674737325460087685134) (lf 2089207) (lf 2089207))) (node (node (lf 1017911383462019235) (lf 1116979578335592478) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 123156577386536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490641) (lf 107762072190996) (lf 141302345490641) (lf 141302345490641)) (node (lf 140204578824415) (lf 8191237162221244547104) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134610055) (lf 3457321) (lf 10134610055) (lf 10134610055)) (node (lf 368653) (lf 13087801408) (lf 368653) (lf 368653)) (node (lf 5436465167) (lf 116561655005256) (lf 5436465167) (lf 5436465167)) (node (lf 66527500738633) (lf 140752387571806) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429659287) (lf 3318163) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 126454038577176) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 14899634270) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144045712696983726) (lf 1153029265336860684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 105014166282383) (lf 1116976279800709144) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559541) (lf 8265042150715703230492) (lf 4362559541) (lf 4362559541)) (node (lf 1135030266232520916) (lf 999913478498795600) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712016057) (lf 7231844334202947633172) (lf 16712016057) (lf 16712016057))) (node (node (lf 99517413531813) (lf 1144006673658003496) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 15504023779) (lf 14898937882) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 7231916400593078714404) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 95667109314694) (lf 3522871) (lf 95667109314694) (lf 95667109314694)) (node (lf 15839133869) (lf 1135017066589290568) (lf 15839133869) (lf 15839133869)) (node (lf 6107603027) (lf 138553498501216) (lf 6107603027) (lf 6107603027)) (node (lf 1117020816129425576) (lf 81365605449740) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 101715631349909) (lf 3195245) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 8412471988117571960860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 135801497583628) (lf 14295834777) (lf 14295834777)) (node (lf 2056403) (lf 1044957166320730124) (lf 2056403) (lf 2056403))) (node (node (lf 53328528793625) (lf 864776899690758172) (lf 53328528793625) (lf 53328528793625)) (node (lf 3557138461) (lf 9298167905236374257692) (lf 3557138461) (lf 3557138461)) (node (lf 105785658228184424395685918) (lf 9932275724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846119099) (lf 8707854076080038838292) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368103) (lf 1035935128356700206) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 138550008840236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076773038304280644) (lf 96768029491236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1157564759124410560) (lf 8191291214212866113584) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 9445669823322025230406) (lf 1204357)) (node (lf 10920940896786848227364) (lf 1144013270727770164) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 57729796874311) (lf 136351522422836) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 114362363281476) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 1117015862219309152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 9530433550) (lf 14295916741) (lf 14295916741)) (node (lf 68726792429613) (lf 792721498568917004) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1946378253) (lf 3408249) (lf 1946378253) (lf 1946378253)) (node (lf 8120639541) (lf 8264925057125391384604) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 135803645329434) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 9445471634152094990350) (lf 16712114357) (lf 16712114357))) (node (node (lf 864779649745649816) (lf 810734803673841694) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114341567) (lf 9371783745845017919518) (lf 17114341567) (lf 17114341567)) (node (lf 53332555735073) (lf 108861181181966) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606910172) (lf 1044949469739221018) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 2483134469) (lf 3195163) (lf 8781650099156684619868) (lf 2483134469)) (node (lf 1342104577880981538) (lf 1144016569262653498) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876611) (lf 8265042170506912530496) (lf 876611) (lf 876611)) (node (lf 9076870068535266394310) (lf 127557308317776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822122132367603810436) (lf 3490139) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409704) (lf 17046790270) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761367) (lf 16577331248) (lf 1761367) (lf 1761367)) (node (lf 13503584176538450182222) (lf 882802288551657484) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14765236372) (lf 837753102903230488) (lf 14765236372) (lf 14765236372)) (node (lf 16711622809) (lf 8412553052910864777244) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 1112516663121346608) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710259515496) (lf 8560226076996030562318) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 55528894308389) (lf 810740301231980584) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 138549740404776) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821469) (lf 122055723565076) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099733975230) (lf 8117504229121800667168) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 1144019867797536832) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9298167929425630068808) (lf 7449862223) (lf 7449862223)) (node (lf 13282196222757368004680) (lf 130857722298476) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14429708439) (lf 3490145) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 7379409283991684235292) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 15839158380) (lf 16711868629) (lf 16711868629)) (node (lf 1007699) (lf 1044943972181000204) (lf 1007699) (lf 1007699))) (node (node (lf 122608365592719) (lf 1144021517937393688) (lf 122608365592719) (lf 122608365592719)) (node (lf 3959857197) (lf 9298059818845317169180) (lf 3959857197) (lf 3959857197)) (node (lf 1135030266232471708) (lf 1062963873282097232) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615707) (lf 7674584206371291693076) (lf 8389615707) (lf 8389615707))) (node (node (lf 125906229469349) (lf 1008913530458210348) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 8265042159511796252716) (lf 1859779) (lf 1859779)) (node (lf 8634112179769926238370) (lf 17180917786) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 14167680482238152835136) (lf 8560172045895129923620) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 3288457229) (lf 3326269) (lf 3288457229) (lf 3288457229)) (node (lf 3288719375) (lf 1008922874092453972) (lf 3288719375) (lf 3288719375)) (node (lf 14698602707) (lf 138553766936676) (lf 14698602707) (lf 14698602707)) (node (lf 1117020815994978472) (lf 936830091722391564) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 828750302635278484) (lf 3342701) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 9297915703657241051164) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 135803645329420) (lf 16711950489) (lf 16711950489)) (node (lf 1728691) (lf 1071984262045827084) (lf 1728691) (lf 1728691))) (node (node (lf 4362346525) (lf 954870333855924252) (lf 4362346525) (lf 4362346525)) (node (lf 11658900736126495391788) (lf 9150611967044938924060) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 140202699612375) (lf 11811553292) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615709) (lf 882793492458504218) (lf 8389615709) (lf 8389615709))) (node (node (lf 11342766243) (lf 878304193998700596) (lf 11342766243) (lf 11342766243)) (node (lf 47833655336967) (lf 136351119769646) (lf 47833655336967) (lf 47833655336967)) (node (lf 128108474425541) (lf 120957285662756) (lf 128108474425541) (lf 128108474425541)) (node (lf 1157563659344150720) (lf 8560289146082511536176) (lf 1157563659344150720) (lf 1157563659344150720)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 9445669822222513602628) (lf 155653)) (node (lf 15503515811) (lf 963869285632622644) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 9297996781644673400884) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081112293) (lf 140748495257636) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 3288604685) (lf 3178821) (lf 3288604685) (lf 3288604685)) (node (lf 97318524477583) (lf 1135023663659057236) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 139653412798566) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255299691) (lf 87963077918732) (lf 8255299691) (lf 8255299691))) (node (node (lf 10404369013426501156891) (lf 3285391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564839) (lf 7379472334386467536924) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 135805524606988) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8121131093) (lf 9445399576558056931342) (lf 8121131093) (lf 8121131093))) (node (node (lf 6510092321) (lf 1035935127148740636) (lf 6510092321) (lf 6510092321)) (node (lf 4362592315) (lf 9298194926834138529820) (lf 4362592315) (lf 4362592315)) (node (lf 1144037465621479582) (lf 14898937868) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8389501021) (lf 1062937480237678618) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1335431) (lf 3326223) (lf 8560280156475442823248) (lf 1335431)) (node (lf 128104984289445) (lf 954865384912748602) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399367) (lf 9298023806540972556346) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455))) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 15301959780) (lf 3288719401) (lf 3288719401)) (node (lf 14832804037) (lf 1466394) (lf 14832804037) (lf 14832804037)) (node (lf 1639378441399468076) (lf 999887084514967564) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 51129505521685) (lf 3539321) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639529) (lf 9371729701549977747484) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967399051474) (lf 1112496870838009888) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16443547829) (lf 8560081961807954444302) (lf 16443547829) (lf 16443547829))) (node (node (lf 1008911880453062808) (lf 954849991749959710) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 129751902421006) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634747966) (lf 1153042459476590618) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 954870336271843392) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 1908841) (lf 127558113624156) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 13959299123) (lf 14967038163) (lf 14967038163)) (node (lf 131407411994799) (lf 1062946276330831884) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52229017165847) (lf 1008889888743620632) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228341787) (lf 7379562406379015110684) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218715) (lf 1112511166905303108) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283625) (lf 8707908115977032499214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274414894044227608580) (lf 900827139132686376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 7379508371979579588652) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 10737680410) (lf 17248821457) (lf 17248821457)) (node (lf 70927023841377) (lf 9445669802431304302624) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1171471) (lf 3375413) (lf 1171471) (lf 1171471)) (node (lf 3020201997) (lf 1008916277022687304) (lf 3020201997) (lf 3020201997)) (node (lf 1513262256791076936) (lf 138551887888456) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136904835915977) (lf 882783596853706764) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330428900450345598996) (lf 3424615) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098979476296319124) (lf 9150296715071022415900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868617) (lf 17181335680) (lf 16711868617) (lf 16711868617)) (node (lf 2007267) (lf 1044949469739221004) (lf 2007267) (lf 2007267))) (node (node (lf 999903581552427150) (lf 774704907143184412) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389091357) (lf 9298113862040845713436) (lf 8389091357) (lf 8389091357)) (node (lf 69825498701855) (lf 1112516666208354398) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 8191237155624174780436) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229436549) (lf 1135014320024813612) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 55531981545509) (lf 114359947362336) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358969537) (lf 8560280132286187012132) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 8781695121958818873412) (lf 286727)) (node (lf 8486285992611741450374) (lf 1026927929504596020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 8265042163909842763828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134705812644005) (lf 120958090969136) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1225005489071439884) (lf 3293509) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 131403519221903) (lf 14362435670) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 135805658841139) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040960235) (lf 114354578210828) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143888236565) (lf 3359091) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023591) (lf 94568469331996) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 1112485874513608718) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 7674566188674247294990) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910169) (lf 1116999920441557020) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 9298275991627431346204) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051153) (lf 17180917772) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 936845484885409818) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3375385) (lf 8707863116264642429008) (lf 1597579)) (node (lf 8560118009301034123428) (lf 1008913531397734458) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 9298167921729048674362) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608643271) (lf 122059079008326) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525670547) (lf 3293521) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477609) (lf 15436177510) (lf 4362477609) (lf 4362477609)) (node (lf 14295802005) (lf 10738393120) (lf 14295802005) (lf 14295802005)) (node (lf 138554371817700) (lf 1153009474127265804) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946329101) (lf 3359103) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 936847139790258212) (lf 68725718605909) (lf 68725718605909)) (node (lf 974951) (lf 8560172033800502018062) (lf 974951) (lf 974951))) (node (node (lf 811043) (lf 1035914785042776094) (lf 811043) (lf 811043)) (node (lf 4362477601) (lf 102265856147496) (lf 4362477601) (lf 4362477601)) (node (lf 15101321425) (lf 87970862596116) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887647) (lf 7674638256163890004000) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 368677) (lf 1026926277485690944) (lf 368677) (lf 368677)) (node (lf 5436465223) (lf 139650862661696) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755017) (lf 127558247841886) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268893331) (lf 3211615) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 105563317338136) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 14764703795) (lf 14430036119) (lf 14430036119)) (node (lf 131407344877742) (lf 999906875724562444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86441664369572614550765582) (lf 1035935126880305176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 137451705688242) (lf 9371810766343270563868) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103322218709) (lf 936857586157355078) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018089) (lf 990873288056193044) (lf 17249018089) (lf 17249018089))) (node (node (lf 99517413499043) (lf 1026927928699289640) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027619828400288) (lf 7379535393577343860780) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005126304) (lf 13288128538) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023611969) (lf 8781650066171335786528) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9961593105864873598982) (lf 3359031) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 1035937878545055816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1835217) (lf 139652339056726) (lf 1835217) (lf 1835217)) (node (lf 136904835899561) (lf 1044913185854963724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520954929301) (lf 3228009) (lf 88520954929301) (lf 88520954929301)) (node (lf 466967) (lf 6420223628153316507676) (lf 466967) (lf 466967)) (node (lf 16711950549) (lf 16576102412) (lf 16711950549) (lf 16711950549)) (node (lf 2023651) (lf 999920069864292364) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749213) (lf 810733704162213916) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362444829) (lf 8412724189696705167388) (lf 4362444829) (lf 4362444829)) (node (lf 105785658228184424664186958) (lf 1153057309863182440) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 8781587009179482718228) (lf 17114816731) (lf 17114816731))) (node (node (lf 8412526037914533249156) (lf 900827139535339566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954873085387358340) (lf 125355869110316) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139018789) (lf 129753110380576) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224555201) (lf 8781532981377116962864) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 8560226107782356140102) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 1116999922052169780) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 130853695766576) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410598) (lf 1026943869671735392) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308434414017740820) (lf 2023436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16846282987) (lf 129749620047884) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944730714125) (lf 3539315) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543157) (lf 7379481341585722294300) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 990890334245060628) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 7674584203072756809742) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863938201) (lf 1144021518205829148) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 8264916051025648255006) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 90169483231246) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131228) (lf 936857579513495578) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 9445777915210640457808) (lf 7158066364012550996100)) (node (lf 1044936280432255140) (lf 1116994971498381370) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 745551) (lf 136351925076026) (lf 745551) (lf 745551)) (node (lf 131407143526599) (lf 140750776959046) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136316053) (lf 3408215) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 16644595832) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206549) (lf 11811577904) (lf 134705007206549) (lf 134705007206549)) (node (lf 138554371768492) (lf 1062939679260966924) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 121506840682645) (lf 3211649) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 7379535384781250838556) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 882803945067020336) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 9445624756539425865742) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 1134993976845107230) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 125355600674856) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 108861583835156) (lf 123710025113761) (lf 123710025113761)) (node (lf 140203773386943) (lf 8560172043696106668064) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208351879) (lf 3506473) (lf 11208351879) (lf 11208351879)) (node (lf 892973) (lf 1116999922857476160) (lf 892973) (lf 892973)) (node (lf 6375989319) (lf 8265105225299742343240) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738601) (lf 129757942218856) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546515) (lf 3342687) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 16577708126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007733) (lf 936857579513495564) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 1116999920173121560) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559533) (lf 8412616103305648078876) (lf 4362559533) (lf 4362559533)) (node (lf 1008927827197329564) (lf 1112511167710609488) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445854497302812360888) (lf 8117288049742616723476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95119098552453) (lf 810742500255236140) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 15772459235) (lf 15570108442) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 7674638258362913259556) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 95668115988618) (lf 3178813) (lf 95668115988618) (lf 95668115988618)) (node (lf 15839109284) (lf 1135017070347386952) (lf 15839109284) (lf 15839109284)) (node (lf 6107619411) (lf 139653010145376) (lf 6107619411) (lf 6107619411)) (node (lf 1049465172316979368) (lf 720657306387382284) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805780629) (lf 3244397) (lf 10805780629) (lf 10805780629)) (node (lf 1515699) (lf 8486258964412544385052) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 107764152565772) (lf 16711852185) (lf 16711852185)) (node (lf 2056371) (lf 1071978764487606284) (lf 2056371) (lf 2056371))) (node (node (lf 4362346527) (lf 878307490923020316) (lf 4362346527) (lf 4362346527)) (node (lf 8389042221) (lf 9371954881531346681884) (lf 8389042221) (lf 8389042221)) (node (lf 140202833862875) (lf 213004) (lf 140202833862875) (lf 140202833862875)) (node (lf 9372081034554964132026) (lf 9445723839029763080212) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3154452519) (lf 11678081070) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 107598382910851810972958756) (lf 107763145932836) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9482770506747171569856) (lf 8560226095687728234544) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 8560280150977884684358) (lf 1335429)) (node (lf 97318121824421) (lf 1144021519816441908) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 138550545711156) (lf 57729796874309) (lf 57729796874309)) (node (lf 8707908163813707907236) (lf 120959433146436) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664227982) (lf 1117015865977405536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 16577052686) (lf 14295916693) (lf 14295916693)) (node (lf 1639378441399517284) (lf 882793492458504204) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 51129237069837) (lf 3424633) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 8412499009715336232988) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 122057803939866) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 7231916388498450808846) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008894837821505688) (lf 837756401438113822) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325103) (lf 8265042151815214858270) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313249) (lf 114358739402766) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054703836) (lf 1071971067906097178) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630618117) (lf 3244315) (lf 9445732885811436437596) (lf 4630618117)) (node (lf 1342130966160048162) (lf 1144021520219095098) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876635) (lf 109964048269376) (lf 876635) (lf 876635)) (node (lf 9076870068535266394278) (lf 129756331606096) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957885309074) (lf 3539291) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105564995961004) (lf 17046683715) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 13154803780) (lf 52232641372183) (lf 52232641372183)) (node (lf 13503516619794991923246) (lf 891809487940616204) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120957017759892) (lf 864774700667502616) (lf 120957017759892) (lf 120957017759892)) (node (lf 9150449853405299277976) (lf 102265050841116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669852) (lf 1112497972765573188) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943288) (lf 8707800029585975410702) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 55528894341157) (lf 878300894658461736) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 139649252048936) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304993) (lf 127553281785876) (lf 15101304993) (lf 15101304993)) (node (lf 9445881518900173848766) (lf 8191291205416773091360) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 891803995751956615) (lf 3260715) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926672416805) (lf 1144021520621748288) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 9371954905720602493000) (lf 6375989263) (lf 6375989263)) (node (lf 13282128667113555558440) (lf 140753327095916) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14429642887) (lf 3514795) (lf 14429642887) (lf 14429642887)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150809) (lf 16577822828) (lf 14430150809) (lf 14430150809)) (node (lf 811091) (lf 1062958370958917644) (lf 811091) (lf 811091))) (node (node (lf 855771900802154638) (lf 711654512359882780) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 3959857181) (lf 9371846795140289593372) (lf 3959857181) (lf 3959857181)) (node (lf 1826911) (lf 1071971072536854608) (lf 1826911) (lf 1826911)) (node (lf 8523833435) (lf 8117306064141126238228) (lf 8523833435) (lf 8523833435))) (node (node (lf 125905424130181) (lf 1026915282369413164) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 8486403088396713525292) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 90170691190816) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 7674737337554715590692) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 5435940877) (lf 3350935) (lf 5435940877) (lf 5435940877)) (node (lf 7449485359) (lf 1008922877850550356) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 139653278580836) (lf 14430134419) (lf 14430134419)) (node (lf 1925227) (lf 990873288056143884) (lf 1925227) (lf 1925227))) (node (node (lf 32437673631771) (lf 3162479) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 6420241642551826022428) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 135804450734092) (lf 16711753881) (lf 16711753881)) (node (lf 9224480056518695862450) (lf 1153052355081388044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830173) (lf 963856091493089308) (lf 6509830173) (lf 6509830173)) (node (lf 11658900736126495326236) (lf 9298185919634883772444) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 140202699612319) (lf 13153894412) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492573) (lf 936836688792256538) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745435815) (lf 878307492533633076) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 139649654702126) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108474425509) (lf 122056797306916) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162371) (lf 8781713125362212110384) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 8560280149878373056580) (lf 286725)) (node (lf 11745419399) (lf 1008905281906409524) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 8265006135112823734324) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307766132933) (lf 107763951239216) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436088333) (lf 3195205) (lf 5436088333) (lf 5436088333)) (node (lf 131403519221927) (lf 1144030862913814612) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 138555109113976) (lf 46734814781461) (lf 46734814781461)) (node (lf 909419) (lf 96760244682764) (lf 909419) (lf 909419))) (node (node (lf 10404369013426366930962) (lf 3309935) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564823) (lf 7822194192156302082076) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 135805658841100) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131061) (lf 936826793187557390) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357631641) (lf 10470121500) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523358271) (lf 136349911810076) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 15570108428) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768237) (lf 1071944679626637338) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597575) (lf 3440913) (lf 8781641085360360095824) (lf 1597575)) (node (lf 128105521160357) (lf 954870335869190202) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 8265042167208377647162) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029942616135) (lf 140750642741316) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477615) (lf 15302418532) (lf 4362477615) (lf 4362477615)) (node (lf 16443482325) (lf 2023450) (lf 16443482325) (lf 16443482325)) (node (lf 139104127639781) (lf 1044923081459761164) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214830093) (lf 3187075) (lf 2214830093) (lf 2214830093)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1112497970349654048) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 8707655914397899292686) (lf 16443416757) (lf 16443416757))) (node (node (lf 1335331) (lf 963857191004717086) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 6862963506918730334248) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212113) (lf 130851414065166) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634616894) (lf 1153043558988234778) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 401453) (lf 963875882702389312) (lf 401453) (lf 401453)) (node (lf 1794187) (lf 126456722931776) (lf 1794187) (lf 1794187)) (node (lf 66527500755045) (lf 129757136912476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2080579607) (lf 3293533) (lf 2080579607) (lf 2080579607)) (node (lf 483379) (lf 1144052853146370172) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 13960110160) (lf 14430134471) (lf 14430134471)) (node (lf 140203773485231) (lf 1071953475719790604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52229017165839) (lf 1008913529116033048) (lf 52229017165839) (lf 52229017165839)) (node (lf 8254873627) (lf 105563585773596) (lf 8254873627) (lf 8254873627)) (node (lf 123709890977949) (lf 1112516664463523908) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114409) (lf 720657306387431444) (lf 16712114409) (lf 16712114409))) (node (node (lf 95119098552483) (lf 954855489308098600) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119008) (lf 98967589650476) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101206689) (lf 11006148634) (lf 15101206689) (lf 15101206689)) (node (lf 70927023841345) (lf 8191345248612301635616) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 3154239495) (lf 3391797) (lf 3154239495) (lf 3154239495)) (node (lf 7315234853) (lf 1008916280780783688) (lf 7315234853) (lf 7315234853)) (node (lf 15034097864) (lf 139651399532616) (lf 15034097864) (lf 15034097864)) (node (lf 136904835915945) (lf 891790796242665484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1261038683667218452) (lf 3457383) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9002839869819446395028) (lf 9297870667660967264284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430052505) (lf 17181892736) (lf 14430052505) (lf 14430052505)) (node (lf 2007251) (lf 1062963868517138444) (lf 2007251) (lf 2007251))) (node (node (lf 1318945) (lf 878296495806578716) (lf 1318945) (lf 1318945)) (node (lf 4362510381) (lf 8265105201110486532124) (lf 4362510381) (lf 4362510381)) (node (lf 69825364451415) (lf 1112518865902731368) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599003) (lf 7674737328758622568468) (lf 16980599003) (lf 16980599003))) (node (node (lf 6641602578041397330052) (lf 1144008872681259052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910645915652) (lf 9371909854331165917228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930430971973) (lf 120957017227296) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358772929) (lf 9445777891021384646692) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 9445795923012080205892) (lf 286739)) (node (lf 1384489) (lf 1035935128759353396) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 109963242962996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474179749) (lf 122057602613296) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 14362894422) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 417804) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 15906726115) (lf 120952453283852) (lf 15906726115) (lf 15906726115))) (node (node (lf 18143888236557) (lf 3391859) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 9150359765465805717532) (lf 2023575) (lf 2023575)) (node (lf 6376087635) (lf 1112503466699915278) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 8191075022739054264334) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863954585) (lf 1134992877333479452) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 9372062967922403770396) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 81373390077966) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 936856480001851418) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335443) (lf 3408153) (lf 8781650092559614853200) (lf 1335443)) (node (lf 1044931881915957412) (lf 1026927929907249210) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638012101) (lf 125356808634426) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 127556637229126) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 15436636262) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416725) (lf 16577200160) (lf 16443416725) (lf 16443416725)) (node (lf 130307833233580) (lf 882795691481792524) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 51129237020685) (lf 3383707) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622837) (lf 98966515908636) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 1112503468176310308) (lf 51133398294557) (lf 51133398294557)) (node (lf 974935) (lf 8707745986390446866446) (lf 974935) (lf 974935))) (node (node (lf 11208532131) (lf 10604339230) (lf 11208532131) (lf 11208532131)) (node (lf 8657575985) (lf 9371810772940340330536) (lf 8657575985) (lf 8657575985)) (node (lf 17248821471) (lf 90169885884436) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887615) (lf 8560081971703559094304) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3375401) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 1035935129564659776) (lf 3020201997) (lf 3020201997)) (node (lf 6376005711) (lf 9372081002112122585152) (lf 6376005711) (lf 6376005711)) (node (lf 66527500754985) (lf 129757271130206) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671562903) (lf 3277151) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 9298059816646293913624) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 14765416540) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654017663150) (lf 1044942872669356044) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 88521357582479) (lf 10201686040) (lf 88521357582479) (lf 88521357582479)) (node (lf 16778748082) (lf 7822320292945868685340) (lf 16778748082) (lf 16778748082)) (node (lf 139103322218653) (lf 1071965574978715718) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956185273) (lf 999880487445151764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125905692565667) (lf 11275427880) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 102266124582956) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 13959299098) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 9445732852826087604256) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 96217938911367) (lf 3408183) (lf 96217938911367) (lf 96217938911367)) (node (lf 11812577444) (lf 13422911560) (lf 11812577444) (lf 11812577444)) (node (lf 15034097864) (lf 125359358771296) (lf 15034097864) (lf 15034097864)) (node (lf 136904835670185) (lf 1062927584632881164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893333) (lf 3309929) (lf 10268893333) (lf 10268893333)) (node (lf 516135) (lf 6862945485923151052828) (lf 516135) (lf 516135)) (node (lf 15101239449) (lf 135800423710732) (lf 15101239449) (lf 15101239449)) (node (lf 2023603) (lf 1044956066809085964) (lf 2023603) (lf 2023603))) (node (node (lf 2214846489) (lf 878300893853155356) (lf 2214846489) (lf 2214846489)) (node (lf 8389140525) (lf 123155772080156) (lf 8389140525) (lf 8389140525)) (node (lf 105784551419033653416149022) (lf 1153057310131617900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 9445669795834234535956) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526040113556504708) (lf 954858787842981934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 126455380754476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 64328745918533) (lf 130852622024736) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303956119745) (lf 7674737344151785357360) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 8707800060372300988486) (lf 1106053)) (node (lf 10920940892388331929636) (lf 1135006071473012788) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535120453701) (lf 125356405981236) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705543946405) (lf 140749300564016) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 945853788350218387) (lf 3293511) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1071953480082833550) (lf 15033524320) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509764628) (lf 9529876494) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1126030764565946594) (lf 130849265893388) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (node (lf 3825639465) (lf 7822203199355556839452) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 1112510064172433428) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 8560027918612425900046) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454621) (lf 756691608145297438) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 9371720695450234617886) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329633) (lf 96766553096206) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975724) (lf 990906273405468698) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1089541) (lf 3522841) (lf 9445804936808404729936) (lf 1089541)) (node (lf 3959808045) (lf 1116999922454822970) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 138550948364346) (lf 876623) (lf 876623)) (node (lf 131407143526567) (lf 120960238452816) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136348821) (lf 3424599) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912544936) (lf 16912572540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704470204565) (lf 12013928496) (lf 134704470204565) (lf 134704470204565)) (node (lf 1957999) (lf 1071946878649925644) (lf 1957999) (lf 1957999))) (node (node (lf 10738704532) (lf 3277185) (lf 10738704532) (lf 10738704532)) (node (lf 12416524441) (lf 7822257242551085383708) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 1112496871911751728) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023639) (lf 8117504219226196017166) (lf 2023639) (lf 2023639))) (node (node (lf 29140078370853) (lf 1144021518340046878) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 126455112319016) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490593) (lf 114359142055956) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106334) (lf 8707745996286051516448) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 1135012668542779456) (lf 7315234829) (lf 7315234829)) (node (lf 7449731143) (lf 8412724213885960978504) (lf 7449731143) (lf 7449731143)) (node (lf 57731139051561) (lf 130857453863016) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429642899) (lf 3375457) (lf 14429642899) (lf 14429642899)) (node (lf 3557072917) (lf 6420178592157042720796) (lf 3557072917) (lf 3557072917)) (node (lf 15101255893) (lf 15570722920) (lf 15101255893) (lf 15101255893)) (node (lf 958563) (lf 990900775847247884) (lf 958563) (lf 958563))) (node (node (lf 122608365609119) (lf 1134990678310223896) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362559517) (lf 109961632350236) (lf 4362559517) (lf 4362559517)) (node (lf 1135030266232520860) (lf 1044949474772582480) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 8191075026037589147668) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 878300894926897196) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 15838576666) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238421467232) (lf 8707655926492527198244) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 783713206178758790) (lf 3277117) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 129754184655012) (lf 1144024265844047944) (lf 129754184655012) (lf 129754184655012)) (node (lf 14430150867) (lf 126459138850916) (lf 14430150867) (lf 14430150867)) (node (lf 9150634525732254580904) (lf 792714901499052044) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416393365) (lf 3260781) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 92369446043676) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 135802839924748) (lf 16711950537) (lf 16711950537)) (node (lf 1859795) (lf 1153043558988234764) (lf 1859795) (lf 1859795))) (node (node (lf 6509830175) (lf 900827138327379996) (lf 6509830175) (lf 6509830175)) (node (lf 8389042205) (lf 8486529180390187106332) (lf 8389042205) (lf 8389042205)) (node (lf 123710025195679) (lf 10737680396) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 9445777882225291624468) (lf 2072701) (lf 2072701))) (node (node (lf 6912548903) (lf 13087653934) (lf 6912548903) (lf 6912548903)) (node (lf 47834058006599) (lf 105564793733166) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304034852) (lf 108862657576996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1157564759124213952) (lf 8707800048277673082928) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 8560289158177139441734) (lf 1597573)) (node (lf 128104447402149) (lf 878307492936286266) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 139650057355316) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003056068993060733092) (lf 122058944790596) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801155093) (lf 3260747) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1135030260728823904) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 12013699092) (lf 121510330785989) (lf 121510330785989)) (node (lf 1639370194860933164) (lf 891800691847462924) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (node (lf 4362543129) (lf 95667980976156) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 135804584968218) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 7305703364793423233038) (lf 16980549845) (lf 16980549845))) (node (node (lf 8265006124671624773784) (lf 878304192522305566) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 109961766567966) (lf 12819325087) (lf 12819325087)) (node (lf 70925010214945) (lf 120955809267726) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609204256988) (lf 1153035862406725658) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483200005) (lf 3277083) (lf 9445777921807710224476) (lf 2483200005)) (node (lf 1342130966965370924) (lf 900825487919087680) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1486246157188972610) (lf 117660629778496) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9076843046387410583718) (lf 130855843250256) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961000) (lf 17047249022) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104422856248672326) (lf 16577495108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13503584176538449985582) (lf 936845484885409804) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302559) (lf 878307490654584856) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 936856486645727300) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872528070710259515448) (lf 8781587005880947834894) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88253503491431971867082756) (lf 837761898996252712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 95669054717996) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345474257) (lf 129752305074196) (lf 141302345474257) (lf 141302345474257)) (node (lf 9408965512754617893054) (lf 8560226086891635212320) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171595) (lf 3309867) (lf 1171595) (lf 1171595)) (node (lf 3288702989) (lf 954873081494143048) (lf 3288702989) (lf 3288702989)) (node (lf 7449731087) (lf 125357748158536) (lf 7449731087) (lf 7449731087)) (node (lf 136904835916005) (lf 140753461313646) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7895918115861830975622) (lf 3391845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 8264852999531353325596) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255881) (lf 15972810803) (lf 15101255881) (lf 15101255881)) (node (lf 111830139851395718072385586) (lf 1153030364848504844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 999887088878010510) (lf 878288799225069596) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8389091381) (lf 8412670146501176623132) (lf 8389091381) (lf 8389091381)) (node (lf 69825498701915) (lf 1112519963803762768) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523833403) (lf 8560027921910960783380) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517413499013) (lf 1026927928967725100) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 109962706092076) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 96767761055776) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304359002337) (lf 8117504231320823922724) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 3288604687) (lf 3440961) (lf 3288604687) (lf 3288604687)) (node (lf 7449468967) (lf 1026937272601968724) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 9298276031209849946212) (lf 14698569875) (lf 14698569875)) (node (lf 7449976939) (lf 999880487445102604) (lf 7449976939) (lf 7449976939))) (node (node (lf 32437539397651) (lf 3211631) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564851) (lf 6641602571436743295004) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227720) (lf 135804584968204) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157))) (node (node (lf 4362346521) (lf 1008892087766876188) (lf 4362346521) (lf 4362346521)) (node (lf 11658900732827557789724) (lf 9371972895929856196636) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 140202699579551) (lf 13288128524) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658067565) (lf 990879885126008858) (lf 8658067565) (lf 8658067565))) (node (node (lf 11342766215) (lf 900818890849321012) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 7084387492795500675124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681093) (lf 127554355527716) (lf 130307497681093) (lf 130307497681093)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8707854102468317904964) (lf 548869)) (node (lf 15503581351) (lf 1008913530995081268) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 105565196386356) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132901) (lf 108863462883376) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436219405) (lf 3227973) (lf 5436219405) (lf 5436219405)) (node (lf 105015240155279) (lf 1144030866671910996) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045637) (lf 139654620758136) (lf 64327672045637) (lf 64327672045637)) (node (lf 876643) (lf 107756703137804) (lf 876643) (lf 876643))) (node (node (lf 10404369013426501148690) (lf 3342703) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023615) (lf 8264916049926136627228) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 140754065293324) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 1152999578522566670) (lf 8389566565) (lf 8389566565))) (node (node (lf 106113677910173) (lf 13087506460) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 138548935098396) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088606) (lf 15838576652) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768221) (lf 882795691481792538) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1204363) (lf 3227925) (lf 9445723872015111913552) (lf 1204363)) (node (lf 128105521225897) (lf 963872584167505978) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012103) (lf 109963645616186) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 114362497499206) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 99516071190675) (lf 3244369) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 1117018065000661092) (lf 3288703017) (lf 3288703017)) (node (lf 14832803989) (lf 10737836064) (lf 14832803989) (lf 14832803989)) (node (lf 139104127639725) (lf 1062937480237678604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129505521677) (lf 3219847) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 1112503467907874848) (lf 68725987057755) (lf 68725987057755)) (node (lf 991351) (lf 8781442890692871716878) (lf 991351) (lf 991351))) (node (node (lf 303139) (lf 1008893187278503966) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7379472340983537303592) (lf 1581121) (lf 1581121)) (node (lf 141302345490653) (lf 140747018862606) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 1153052355081388058) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 3288702989) (lf 1008911878976176192) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 136352327729216) (lf 1925259) (lf 1925259)) (node (lf 57731273498697) (lf 130856648556636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5838675991) (lf 3342685) (lf 5838675991) (lf 5838675991)) (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 14967038151) (lf 13959618640) (lf 14967038151) (lf 14967038151)) (node (lf 140203773452463) (lf 936856480001851404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915351) (lf 1026904287253135384) (lf 52228882915351) (lf 52228882915351)) (node (lf 12752216242) (lf 9150449837458353291292) (lf 12752216242) (lf 12752216242)) (node (lf 139103053766869) (lf 1112518863486812228) (lf 139103053766869) (lf 139103053766869)) (node (lf 136905641238713) (lf 882786895388688404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99517145063587) (lf 963862688562855976) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231053472) (lf 9297969755648862617644) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 17248821409) (lf 11811553306) (lf 17248821409) (lf 17248821409)) (node (lf 70927023808609) (lf 8560280130087163756576) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 3154370575) (lf 3473717) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 1026930675532202056) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034097864) (lf 126458065109076) (lf 15034097864) (lf 15034097864)) (node (lf 128108608430249) (lf 936826793187459084) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1261038684137005078) (lf 3178857) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1098977826827436180) (lf 9371657643955939688476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711868569) (lf 135799215603724) (lf 16711868569) (lf 16711868569)) (node (lf 2007219) (lf 1071971067906097164) (lf 2007219) (lf 2007219))) (node (node (lf 18144022470681) (lf 783712106397941788) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362510365) (lf 117658213859356) (lf 4362510365) (lf 4362510365)) (node (lf 69825364451359) (lf 1112519965414375528) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980598971) (lf 8117504222524730900500) (lf 16980598971) (lf 16980598971))) (node (node (lf 8412526040113757855906) (lf 1144021519279570988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 123156845821996) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930430971941) (lf 122056528871456) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751841) (lf 7674728336952530599984) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 8117504250012521594950) (lf 548883)) (node (lf 57727649128485) (lf 12080734260) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081079493) (lf 127555160834096) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 1135024763170685014) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544200348022960848916) (lf 1466380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846266603) (lf 122052099129356) (lf 16846266603) (lf 16846266603))) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 9297933718055750565916) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 1153057303823384590) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 8560009904213916385294) (lf 7852564533) (lf 7852564533))) (node (node (lf 123708011454623) (lf 1135014318951071772) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 9372080982320913285148) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051105) (lf 9529671694) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 990899676335603738) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3424537) (lf 9445732879214366670928) (lf 1597587)) (node (lf 1044936279962468516) (lf 12483387450) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638077641) (lf 9150611983537613340730) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 129755660517446) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 1135033563021803622) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 12013830180) (lf 134705007206597) (lf 134705007206597)) (node (lf 138554371817644) (lf 891802890870751244) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (node (lf 12953526441) (lf 9297969746852769595420) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 1071955128611618852) (lf 68725718605853) (lf 68725718605853)) (node (lf 2040055) (lf 8781532962685419290638) (lf 2040055) (lf 2040055))) (node (node (lf 15235063971) (lf 13087522846) (lf 15235063971) (lf 15235063971)) (node (lf 8657575969) (lf 109962437656616) (lf 8657575969) (lf 8657575969)) (node (lf 15101321377) (lf 96766955749396) (lf 15101321377) (lf 15101321377)) (node (lf 141304358756543) (lf 8781442900588476366880) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4765048839) (lf 3408169) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 12886040640) (lf 7315234853) (lf 7315234853)) (node (lf 7449747535) (lf 8265096218100487585864) (lf 7449747535) (lf 7449747535)) (node (lf 57731273269289) (lf 130856782774366) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10268893319) (lf 3293535) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 123155503644696) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 16577691740) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654017630382) (lf 1062957271447273484) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 122606352326807) (lf 13087473688) (lf 122606352326807) (lf 122606352326807)) (node (lf 137451705688242) (lf 7896107269240841109532) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103053717661) (lf 1153057307581481030) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249018041) (lf 6051252713483388846100) (lf 17249018041) (lf 17249018041))) (node (node (lf 125906229436579) (lf 13087604776) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 9297996777246626889772) (lf 565315) (lf 565315)) (node (lf 7181475939) (lf 14764703770) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590849) (lf 9445804910420125663264) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 86871016292486) (lf 3424567) (lf 86871016292486) (lf 86871016292486)) (node (lf 129754184655012) (lf 13423370312) (lf 129754184655012) (lf 129754184655012)) (node (lf 5839167571) (lf 136354475212896) (lf 5839167571) (lf 5839167571)) (node (lf 1117020816129425608) (lf 1071934784021839884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805780631) (lf 3178861) (lf 10805780631) (lf 10805780631)) (node (lf 319511) (lf 8264898035527627112476) (lf 319511) (lf 319511)) (node (lf 16711852233) (lf 98417296834572) (lf 16711852233) (lf 16711852233)) (node (lf 2056419) (lf 1153042459476590604) (lf 2056419) (lf 2056419))) (node (node (lf 35736342749209) (lf 878304192388087836) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140509) (lf 9150593952646429409308) (lf 8389140509) (lf 8389140509)) (node (lf 105785658228184424664121374) (lf 9529573388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846250171) (lf 8191345242015231868948) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412526040113757855876) (lf 1008913530592428078) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 136350985551916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162274341) (lf 140748226822176) (lf 59930162274341) (lf 59930162274341)) (node (lf 1157564759124410592) (lf 8117504237917893689392) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 8781587036667273412678) (lf 1138821)) (node (lf 10920940896786848227366) (lf 1135014320561684532) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 57729259987013) (lf 126455917625396) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229124) (lf 108864805060676) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410574) (lf 15033983072) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 12013649934) (lf 14832804051) (lf 14832804051)) (node (lf 1941613) (lf 140746078502924) (lf 1941613) (lf 1941613))) (node (node (lf 51129237069845) (lf 3375481) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639449) (lf 7895990175650529263644) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 114361222430746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114389) (lf 8707601871202370748430) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454617) (lf 878297595452440606) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 8264979101420431556638) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 107761669537806) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975708) (lf 999913472794427418) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409392645) (lf 3162395) (lf 8707863122861712195676) (lf 1409392645)) (node (lf 7181033507) (lf 1135014320964337722) (lf 7181033507) (lf 7181033507)) (node (lf 745539) (lf 139650460008506) (lf 745539) (lf 745539)) (node (lf 131407143297191) (lf 122059750096976) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 16913031292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9003002017000365523092) (lf 11812134960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438291503) (lf 1153011673150554124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14765260957) (lf 3309953) (lf 14765260957) (lf 14765260957)) (node (lf 16711622825) (lf 8264979100320919928860) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 1112503468981616688) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 8191291195521168441358) (lf 2039929) (lf 2039929))) (node (node (lf 55528357437477) (lf 878296496611885096) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 136350717116456) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305041) (lf 120956211920916) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099734106302) (lf 7674737335355692335136) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3195179) (lf 13355901063) (lf 13355901063)) (node (lf 3288703013) (lf 1135014321366990912) (lf 3288703013) (lf 3288703013)) (node (lf 5302181903) (lf 123158724870216) (lf 5302181903) (lf 5302181903)) (node (lf 66527500509225) (lf 140753058660456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546503) (lf 3440993) (lf 10671546503) (lf 10671546503)) (node (lf 93091568007182266614972436) (lf 6862900449926877265948) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 16577790056) (lf 14430150857) (lf 14430150857)) (node (lf 958547) (lf 999907975236206604) (lf 958547) (lf 958547))) (node (node (lf 122606218043535) (lf 1135014318682636312) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140539) (lf 9150485866255372320796) (lf 8389140539) (lf 8389140539)) (node (lf 1135028616763703452) (lf 1112516665268830288) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523849851) (lf 7231862348601457147924) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517145063557) (lf 878304193461829676) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 9371810775139363586092) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 15972810778) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238421270592) (lf 8117450188125295378468) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 2214715405) (lf 3309885) (lf 2214715405) (lf 2214715405)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 136354743648356) (lf 14698586323) (lf 14698586323)) (node (lf 1117020816129196200) (lf 882786895388639244) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12416458905) (lf 3309933) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 9150341751067296202780) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 114361222430732) (lf 15101141145) (lf 15101141145)) (node (lf 1859763) (lf 1062977062656868364) (lf 1859763) (lf 1859763))) (node (node (lf 2214830105) (lf 954848892238331932) (lf 2214830105) (lf 2214830105)) (node (lf 8388976669) (lf 125354795368476) (lf 8388976669) (lf 8388976669)) (node (lf 140202833862815) (lf 11006148620) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889607261) (lf 792721498568917018) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6912598055) (lf 1116999921649516590) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 109962840309806) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132963) (lf 114360215797796) (lf 130307766132963) (lf 130307766132963)) (node (lf 1157564758855778496) (lf 8781587024572645507120) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 8781650087062056714310) (lf 1138823)) (node (lf 128104984289447) (lf 900822189384204346) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512069) (lf 8265006138411358617658) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 127556503011396) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801187861) (lf 3293515) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 1144037459983581280) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785941) (lf 16577101844) (lf 121510330785941) (lf 121510330785941)) (node (lf 1639378441399517228) (lf 936836688792256524) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 18143888187405) (lf 3473785) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705081) (lf 9150368772665060474908) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 135805256138778) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 7674638246268285353998) (lf 16980549813) (lf 16980549813))) (node (node (lf 1008911880453079196) (lf 878307491057238046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325179) (lf 123155906297886) (lf 17114325179) (lf 17114325179)) (node (lf 12987084341976450695200) (lf 122055320911886) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2089087) (lf 1044956066809085978) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3293467) (lf 9445795937305731367006) (lf 4630683653)) (node (lf 1342130966965354530) (lf 900827140743299136) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 123158187999296) (lf 1794243) (lf 1794243)) (node (lf 9076870068535266164902) (lf 140751448047696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995944616) (lf 1135043458626453624) (lf 105564995944616) (lf 105564995944616)) (node (lf 12618104422856248672278) (lf 13289021510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13503584176538181550126) (lf 990888681219162124) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18144022454287) (lf 900803497686532120) (lf 18144022454287) (lf 18144022454287)) (node (lf 483355) (lf 9297996768450533867548) (lf 483355) (lf 483355)) (node (lf 12839492372788973043740) (lf 1112503470323793988) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872496543863466164280) (lf 9445669792535699652622) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274378863047984037892) (lf 864783496760524840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 6862999537914772619308) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890896033) (lf 130851816718356) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105473) (lf 8707800039481580060704) (lf 2105473) (lf 2105473)))) (node (node (node (lf 3020136461) (lf 3326251) (lf 3020136461) (lf 3020136461)) (node (lf 7315267629) (lf 954873085252239432) (lf 7315267629) (lf 7315267629)) (node (lf 1712209) (lf 126457259802696) (lf 1712209) (lf 1712209)) (node (lf 128108608659657) (lf 78067070517260) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1253401) (lf 3539301) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 8412426952121298173980) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950551) (lf 15973376110) (lf 16711950551) (lf 16711950551)) (node (lf 2023669) (lf 990906273405468684) (lf 2023669) (lf 2023669))) (node (node (lf 999903581619609750) (lf 756690508633669660) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 3959791645) (lf 116558702215196) (lf 3959791645) (lf 3959791645)) (node (lf 69825498701911) (lf 1153057308252569680) (lf 69825498701911) (lf 69825498701911)) (node (lf 8255135803) (lf 8117360107336654782484) (lf 8255135803) (lf 8255135803))) (node (node (lf 125906229502117) (lf 11543863340) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266882) (lf 9150485875051465343020) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 57731139264549) (lf 107762877497376) (lf 57731139264549) (lf 57731139264549)) (node (lf 141304359002305) (lf 8560226089090658467876) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 5436088335) (lf 3522881) (lf 5436088335) (lf 5436088335)) (node (lf 7449468943) (lf 14228217940) (lf 7449468943) (lf 7449468943)) (node (lf 8043744303020015894674) (lf 136354877866086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 893035) (lf 1044916484389896204) (lf 893035) (lf 893035))) (node (node (lf 10404224882845128286226) (lf 3244399) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466535) (lf 6862963500321660567580) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 127555362160652) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389599349) (lf 7674512145478718750734) (lf 8389599349) (lf 8389599349))) (node (node (lf 6509830169) (lf 1008913529384468508) (lf 6509830169) (lf 6509830169)) (node (lf 11658900736126092673052) (lf 126454307012636) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1144037465621479638) (lf 13959299084) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8658067549) (lf 999887084514967578) (lf 8658067549) (lf 8658067549))) (node (node (lf 15503532199) (lf 900827139937992756) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 8264979113515059462196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681061) (lf 129753378816036) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 8560226106682844512324) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p41293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe417a82f3088a0174513834f0eda15fc2c385af02b5441617a82f309c6137c8828a63143e1f2c1a7876d14e9441e19c8333148a24ec271809d147a44163278dbaa0eb0bc483a882aa0f741ec82e482f905e247443e51038e261d4a880ce1921ff389c20b8e38a1fb0e643b089e5a1521ee24e9cded010a36224c8c99113ca0d7c51c429793a60a5a87dc6f3061d20c6190821701ce21444848830a1f30cfc6e650f78ec21bea854c44500ba00ac014801f002e1604854818b02b543d6873816d1aea43ce03d8d90a1e305246e150ef80ba36346dc81491b5143b639883a30f721eec3798285061d43ae6e6811b1c6943a600b802b07da29e45498a0514c60f740dc8df2a1cf01746f18d9b00ee35fa872c71b21bd438e7048e07082a381286fc7610f2d39ce7a281271ce1201e4038e73022239ea403c11b021a3d4a331cda91b5604346b8433d867a0fe62178468867b0fe419e8643088e27cc40389cd15621b2c36681f30e5e1d443a286630cba18b431782bd1546005c01583ed14da273414e805d00520e6486390cb21be06cc0f583c50596059418782e301860854077809710a6253407090e1901220ca86fd0df0372213450750df9bee10546f94807900e2ac286ec57d02c5435e16687310eda1bea403c80707f1276e86b89db082a01746cc827f1c61276e02e8d9704fe388a4e9c9d3036e06d450449d393b606e44e9484d85960b82172c2cb05c9201e4e681f3053a190c015801f002e213453690dd09f213ac26f894d07d6102c545832121ae431c063821710a2201c418808501cd43765368a9508c2435e02e8e3d04fe366a426c64309ea198c27d84ef09c62a54555894d14fe2a2c395832108de031c10b884d10a2203440388b1106212fc2ca80e687f30cf44e683f913e61ad415190d6a1b700a400b827103d143664a189550fa224ea86bc05d1b2a09fc709485780ba215c86c808721ad436602e8d9521a301ec6bc433da1a21ad419e83f8a1af02046b750cd80f6367a85cc3f71c2d0fe64e68ab107f229b402e802b003e005c234885708c22a5427584df07d6102c863807b010e365242bc05d1b361ff66bf80791c110fe632184f50cc619a427d84e3152a2aac551894d15161cac0fa8321018e05fc82280e711c224b4415433da1a22ac44e6829d0d6a190c19e8a6d0cc619a427d8aab1546253439581f50642411410b88e1125a213219ec7450ea20a74321801f08260cf432e8aab081a433219ec4130e8a1d4414282890ce61b1c316862906790fd63e58a4e867b2ae4209801700560fb413b8447067a119454a87cb149e0abc4ef86ad21710cf65518413002e00ac1f6872f088e111402e8027003e13e427584df14fe2a2c23f83dd1c2e35ec65d8d9707f20fd418786fb01ba04f4035881d0ffa215c86b87750d561dcc710833d04aa19fc11e50d79b922ad43b3833f145d435612a867f0d3d4346222805d0056005c86b841321aa1ccc103829b072a0e8c1d08ab1149e2ae44d6865d21a20fb45518a9509d6137c53f8a8b0b0e0f742b48e1ca1af017414a84470052005c4e68ab114da1cbc27a8669152a2a8c8688a4f055e277c0f486ad036e0a5a86ac05d052a0a74321801f082610345588aab0ea21d1486650d3925a22c2868c7d10f962ad455c83a3219f1d843db50cd939a07d4209805d0056005c23490cd07d629fc86390cb07ee2a2c26f84e7152a2534230832102fe331410b8851100e20c40748097013a0b8c50750cd89b213ac5458a9507ee118471350b980ba431c86590b904aa38ea85cc05d00f6105485c50cb9c4e432603d8d98a18f35fc6bd84151af90a5e6bb82551bfd0a5614a8303052d43162dd80f30266068a414c8290145430e0d6820a905322243cec90310510b7e16582de8f331e743708798a1830b343b3834ca17f0b341a346218e3a1e6a30dc7330406175c31d43cb8c361b8c31043c787960bd41e35071887a01848388896a17b0bd4181822e990b311c64287c5190d42ee09984b10aa542e679682551cc542de3f283990f7142d619a8230a1670eec1da830ea163131c20548ed9116196c401c80311d942be4798887922a221a856c32f0462218618183c285030a041788861123a21ba206c3d5081942ae1978335034108ce0ff863e845b08b417b8232a15303340658581088a00ca853c05d00e1429610385d10c75428e19a9058a143249442a509f8bca1a7284ec3270789426e29e9099902a425e48188c2a12b0f3c2f783e2a1270f3c2f7804107c52176401885ca1231a2c224508f80820f3c1f181c1211b222c424c8d11091422e28f86faa1131a2c3565087924e215a833d06710ad4216342827b0475420e020820f0bd606fa840c337045141fe19883c8a0fb12fc83dc6dd116641e6494890c911f249444750778cfe1a7283ac92d10d541ce42a9071924a203a837c62517b5416e1d2876120b541b613586ac9037249440d506b924a20da834c83920cf249c40e506591ee234440b5063837e41864098847922a211a82fc5e70d39236646d88d8a0bb11bc25f505b8e6215dc3ee87b8a0b31ccc0ff830ea0af1db41a550558392076c01950538e621b1c828c2070c81413e63f8649176d41363238c60a09707fc31d504989a603442825047844e087c18750458b9a189a821c1c503a600ca39cc7270e71) (q (ReplayFast.packedGroup 6 0x111c3578a2f136606540c78985135a03ec02f8d7293672a7c4d989ad02da37943bd8dea936726cc0b68d7504aa37aa739c09b100d2a7e02e857702b928161669056934f02644034387929a27340c0832307322a7c4a38731052e1c9c0138017140a0b2c19383c5032a16bc0c787b9145e27cc37082c503e60e1c17180b909aa2b0483a89a69583031c06289a4953f0174157829105ee0f0a502c947145e2ad41ae8a0e934f0c8c0b280e6852f2a540c087c71572060454c8a05052e1d844a389a70f2e04e4517871f130a29661ad8a0e948f027c29980fb1e9528a643e891b923a246a502caa90301269e01380170ec21e5c38e871f0179250e38d8796852f06042228027002e39cc2a98297026602f45608327078a0e641c6ca950f8e2ae214bc1810e6e39cc2808735088a15442a98297026a250c0c38a950f8e0e344ef428180ce0a021c6d0c1071a09c43c88f5b1eb90e36393829d07660abc4a689cd145e2ae44f989ad064a0b143b087b703e60e3403380c50d6a0a024a1d0e915522a7c43181a0852f060473984450aa604d422285510aa60a5c3cf87c721d229e44a18187134e160c877809d140a24e638f8f5a852f11142a890c1127228a414b8353148d0a5e2228551153e1d841d382969473039c50cd0e1124124e686087d3052e1b843b08a5914723d6c1ac8a18852f0a5c3c88939149d0b9e16582e69273090401480171eb607944a689cd1eb6430486e8a0f06b224e45114297a1821e5438f871b048200a400b81e5052e26f41ac89b8852f090414b4e738302129c2528e72a1d31f1c3e48a46928f0b344a350dd836a283a86cc7610f2939ce7398a949fb3085c39f8fd790a2242448f4e73888a1f345548f5b1ce604242aa90c1141e0d6c5174f5d8052005c13686a903d53d6e165832705c539ce4c2854f15692b0654a8aa98fa6293a534ca6912312a6655a87cd15292a4e04290f29357129c05f4161872e056a0aec15d060a05824aac955025a045c7414807900e26aa533c73121f92196533886494e3185c377879290c70e944314a67900a20b407249b19532111419383c507320e5c56085831362158c0b88a63867e3dfa525c71f0f2d27f638f90de90ff202c43f49e580f636d2403c8071ce526ae4038f4a92ab3a847a981131ef925266e98d85021a37a24a3c393068d24fe6e98d850236390a472c54b0f2d06060c08ab090c7017406c90dc867b025c0714181867a060418a8a0e8eef2424472434f8e5e1c5454482f70ea50c563978719065a1d4a0c0c34f09721cbc4e6833d005600a4013801f002e0b4c4aa87530e2a1c5c1f881eb030213e427a80bd081626ac18a89471292299a18ac1b91fae24e449f4181867a1cbc4aa87530e2e29fc19e89cd069e1cbc4aa87530dfa1c54389871700520b4c00b81eb0eee060401583f10dc22a8c222855109721cbc0dc8fd7062a13ec53887c314ea0e644f2431583720c541698027002e02f44a682c30e5a031c04e82d71eb6218c2c6880d21d11dde22285510056005c1f8831505a60b0c396802714f22a4c54e846f03723f5c53184fb017a250c04e82d71eb63d747ab88630eee17744854181949606041b48a9c8303292c015801707e20c543e889fd155206e40c090d909f629c47ebc65507ba3f620c0c2c3018e02740c082d7151e038a52ac9291059292e22285510056005c1f882d3004e29045238a4b14aa06e42988fd707ba28f427d80bd21b202747ad490b901a242c36e50e9916241727f1d0d3105525561a7895509de13d419c8333139a0c547f1894d05ea0c5453f80c70e5a11bc388809d01ca20ac416880d100a22c4457905d09220d442c690bf14513f8e3968a41148e24ec2378711013a031c072882b105a203440288b1115e41742c68490951f29a44164a7d85ee0bd43db86ef0c7525561a784b90e5e273419e802b003e102c5368a7d003e00ac20582f712a92a262e8863c92ab0b4c0148017155618f42e881eb12aa2a8a53ec64f07ee38b2534c92910c9297617c82f500ba056c2d78162942b1db43dc4a09901a21ac1784949813a44221a7c33d0e5e25241a78752940724b447049fd95061f445204949939a0cf422287150e261c5c38c89491402280c5048a1509c6137c4fe8a050aa219542988e42929300a438c80170e2a07ac38b8713139a0cf422280271516138c26f84e70aa202f48748949135729f452e8955837219546fe4949929206e44a38aa9013a14c46db49499272251c4aa893f0a6219547f14939813a36b21a7c34f09b22a2a1a7c939069e29fa49cc32d141d0d3e199834f148a0d444d5434f8666293c00b801f0672138c26f833d139a24e4544809d004e0cb405e82f905ee0bd4397805d00560d3c377863d2162058c53487d112921d8455a4a69a1de269a4a4c7d10f962a3c3b38ac4927324e40138017065a0ce405e82f905ea0174534816312912a3e3e5835114710d3e17a82f3069e0d445174a898672253249cc027002e0cb419c80bd06660bd4179910706a224e44d5c2f505e6289c1a7876d0ece2a443e28a8e929325244d5809d21dd29a60138017065a0ce405e802b220a2524544809d09c6131c1f58a69221336ec6d884171b6544160138017065a0ce405e833305ea0bcc8838351221224e626f910512724364885c767069d441604e9104a213) (ReplayFast.packedGroup 6 0x2ae2434c7270e06417439f8fd91161202e1cc83c485030a0454a438985020e2454a48078e3e0b921c4c18107122aa2402ccd5061d0e260b38191130a059c402828103020e24533838c8713251c0b3818b0322201407989390502111426d84e50aa6119c403838910ad201e4e489c51372265452389bc87130ecc402816703220a0422284db0aa61e6427283890e6a03cc49c80ef01ee060439b893b100e1aa433c893e900f1e642238029002e0ae40f286ad0e361e5c37786f30c3a0c3c1038676900b0a0454c8180871300ac00b84db09ca0faa0b6c16d100d0a060b381810502064c1c481348db70e7c50243898326017436d815d09c213dc2768097015e0e24381870514010e261c4801700560fac393880b138a27044e3899508de032443488051166246482e84c10e7e105c6e481411bbd21a645784910a4a04da405c38914fe04dc2928727151611bc24888af100a246449d873e8db7064c2d18136897b202c434438986460c644dc4281930a23840b3828101e605ba140c8e102ce138427b84ed0302009c00b86db0712264405f84bd12e211a4140496b8e621d843da4281802e00ac1f5801f081601742e5852502d20a0453090e721e62552140c01700560fac39380c913421cc43b087b90f6a0e041cf83a30d6a25ac40689c1143e28f414089e892d71c9c4e28a41144627b4140c32305560b140f98280901b0324393805d0e0611bc24888ad101a22c4260896b13323de420a8f7a9343032439389a30e0611bc24888ad115e203440288b1123241742b489d114ea0c8c7394971827a1c7c22285a321be161a25ec167030213b427b84e1002e00ac1f589710b5626844d68577134612f452287c91521268e54287c9148126864ca89bf0aee1f244e844bd8ab6007c015840b135a15dc25e8a750f9228f225ec32308de1c0c39386570e7e245c48c880d100a22c445784bd092610548638dcd021a378a4b8c05d12e12646393805d13210e26470816709c213dc27681810e4e01741c48991900e14942d1815d13220c8c1c389a313421c0c32b873f123224a44d2846f115e12424c8c05d100e168c0ae838713290e260b383310db613842228947078a0e641cb85870712271c4de89d1132a03ec2b48dd08713009c00b816709da02fc16583310e3e0b841e28395072e0e641838303078e251c01584f707d6138400f840b03020e242db844714da1b344ed89f287130c8c22387990f2e09ac37789910d9a190453f89f3135a28bc5458aab0e061adc0648569058a0e2236dc8e102ce13b42228027002e155c40380bf14fe06047ae818102ce201c4e684e109ee269c36d870306461c9c5628a75152214dc32b846f0e7e124448c8a5d925222ba4d3c18102ce03b407a82cb139a13dc3988399061e0f24381829d03e224ec4d948e182ce23844c249998192052482e496b9e16105478449559d3a3a6c20a8e9e91c313b400b802b09ee0fac270801f08160174435816d0b6e168c0ae88e10216044c7308e9d1d363a8c74f814912a92386435805d02da168c0ae85b709da005c01584f707d6138400f840b11c23a0c7478e5f1d123a2c743814512ab10544d048e190d6047c6e1486b8b76198c416cd81022e35ca331c12d0226373a0b6c09702da25520b7c6631b5235c42dd811b1b6d059e0b781671571202650c80e482cf06040b386db8f822ad20b3c16712990e1e0b486da852f15340ca813682cf06041928387052e009c00b8809105a3d140b38097016e02e4072832709aa0f141cb8ac082cf0a5c1c38181064a20244168f4500ba24e40b380e501860314331816112b5059e14b838703020c94404882d1e8a059c52e8833872e0f120b6c11f0216048c7464167864a059c4ad80c502da039a0b3c099133203140b380e6905b05940ca818f01d2039c04b80c51272256c04c8998901306041928387052e1c9c0138017105a20cc4028809115e248443584810e061cfc47085af032a063c05c8939128e269c04d809d12d5269e8778da9067e266a470c481004e005c7a280b912721c0c4e688e1141e24ec292809d09ba12442378a8a91c3120447089a7130921ae1c3829710d62a7c77e8f458a9a04da77ec027002e02e44bb8939140202643314a9f90d627340c0816f052e2ae426a84e9153d39ce32b873e953f20cc40489211056203445883250e4e017449d8a8b0e7e031c36b84bf0ab615a44b8c15d135921ae4e68297070e063c0b7818114fe20cc40489211056203445883250e4e13a426a8ac112761cfc36b8ab9151621ac4d6493b8cae29b2435c569097d0e1e527816f03021f2455c416f852e009c00b8731070e1d8443585bb0b4615342a58a9f216e02e44d6816f12e2290449d81671ce505be0138017017225344c28a7f02de39ce04d86da90d7060414b838710d616ac2d7857720ad289e38e879691c32804739896a90d71d8439887b907020e7c1d283a3135a27344a680c5064a250c3938a2f13e62a8c16281f30ca61c0483a46db80ba3bf47aa81491e890e26393864d03ea1cfc48b880d10d622c447082f10c4e1b6c25f8a270712269283ac2f10e7e21ac7ecc92d122d0e1e14b8fd9070e16ec2db8a9f20af26b44a6805d21e93f660c08f5d956a1f3c52749b386461c9c7ec49099fae085a428c90910a10e1e1c389df073228144a68387052e))) (q (ReplayFast.packedGroup 6 0x398655c825f086a39cc34f8f6511de249441b844b155204f47ae843301063a2c0878e609ebb3a7c7bd81191eb93d9622a844b1f8139ce55c845508ae114c22587751ce63cdc79e85191ec939ce3ba8ab908a6112c71b845508960a747398e3c9f833f0477351179dc2020c7dd4fc181063f0288ac53b1daf22fc45248f191e2249c4524e7380ba2aa40ac8ed6957338bc7398ab90f0638a2889c30507812ae655c85b708d62ae276dc3d30aa212bc24e8edaa223104c2334827922a209a46bc91b11ad443e41b901f924a220a45ac91d1169405619c830ea01f1d2c3f749d18a3227427b2caa90f5615442bf80d902b60e5c26c87f29db72b142244ed78a32169c3d585510afe1cd423a84d9094a1fcc1e082f3158a11241ec8ed58df642fc3b94ac58d261a4437d4ab99ce62ae45628087202a1e0c8074e9d80ba01ca562cedb0f063b5255cce731d3a2b1455c4ed3907a040a562cac50eea10cc28c85a90aaa154408481330902407c7698f651f2600dc0468ed700c1407e0438d7c9daf203c4098925122a20dc413810506ba029255cce27089a2ae274eced7010e022474e501783d60b64187501194aa405c22c901094ab113c226901e915f2954457510d84e22f4a884c519155243642c151078b6611aa739ce731b3201e46be51058266154a881c5bf08cd3cc676980791e6143f63d98582a1eb1eac36650ef8e261e6a874c44921cf0f6437d50a9924e42a286ed06b11dd42a6478869ea0eb0cc41e04efd8b1a14f2739ce731dfa35f282bc4b101713bf608c8dca9ce72b1421a84331dfa04f482b8edb1ce63a2282bcdcb086a3d7434f8e2e9ebb10cc47788f7124a234441b88170202000c0304efd958a3bf47ae8e889dfb017477e80729fb30e8c1494fb785b202f27aec05d00e609dc21a8e2f0d3e23bc47b892511a23d5642a881700c2001411d4f4594ea068277ecac51df93c2685088ee9dfb09dc21a8e2f0d3e23bc492833f10aa08f276bcfb701063b4a739c69f11de249441b8e61867e040a2d8c5b108d5397e4818874958b097c12e8eda903321ec40c4ac18946154a55cc0871dad22fe49388be956b1d2c3fb4ab191ea425c29e4aab8a32160a554c5190f56169c2c14a9f84be1a7a54cc7350e62161a54ac7350e6215fa548c2ff0dee18ea53ec7310e9e29f2545c62d0d9523b647683e28e8f1d1c37d483d920620f216dc2db03d52a163a587f894ff288c4624a75876e0ef41874a6785a20b3c0194a61a0ca1a7a52cc62d08421032527c4a70a01291e0a98580948b011425883ea948305340a8830e947b07d48224a33806e0184832869c9447234447b4a1f808e0fba50ac4430b01283e398839f14291ee639887b8940b1d9c3ca4a01866e08c24f9c2cb015e0cac1714347859a0d1a4f6c0f3034527a62dd855493bf01744edc2f905ea058a4e8c5a90aa92286450843c939b22144524347873a0d1a4e4c3990785271e2e4846a938b256c033896693830a4410386c8937f12042a8492b9fb224aa4dec92711e126e622290a9073215fa4d8c92d125526b639783370ea5269e2888149020126960ca83c6910b249c44249a3911e23ba4c8c10112ab41ac407494d903221ec446486b9126245440f480d83a209b2403c3a105210e1e6bd82e180f6365a0c0c11b1e8d05be0ff863c82d706040b38991149e05ac275871d0a9621aa0b5c16703022644527805d0056009c00b8a7f02de14942dd85b70b4615340ae8985135a05ac1708097017213e427b84e115620fac536880d15150b8602e815d135a29fc015801f002e0e1c04d809f129a283c19a84f709c2201c1f5840b14da07644aa8aa302260f747bc416f82de04e40b781670302111c0138017026e064c05e879905960ca438f82e103a20764356416f82ce06044c88a4f004e005c4c2816f02da02e405f84f90e3e21ae55887c921be2ae20b7c98513420604435816e9343009c00b80f3017126460138017052e26144d090c1145e268c4c88197017224e452c49918f320cbc2238027002e0f140b682fd017e1c7c4c849a3865e16ec1e283c7072a0acc4f9823513bd26862a5871d052e261422390c10f2e1e6451786f313222962470c39511c12646197899105c2074435649998b5e0f124cac3c5060a03e24c8c71b065e0b2c0ec82e092a33d4473b810d1e8d239638e88e4927f17dc37d493b8e5e0cdc88148e183f60ac4148480b8e5e19ac3a943f58e5e440a1c6c4c70b010e2624b86fa850303cc05b418182ce060416583290e3e0b840ec81d105c6430422384450d5a1e643ca84a70ec2154c1c680af02660a0449d8a3313622542140c3150cda11941c44181a182059c223844500ba00ac01480270302238439783370e261d4c336846505022a545078a2f07ea24fc4054281866e1c4c39787530cca1d843ca828108fe130c3dc896b12e30e8c365493f85660e2413648e182ce24ec1978ab1071a0e641e182b311c124ee54a8aa9156123868608a0f145e202e1ac89de83031c740c0854f0f2e1e643748761101622c61c68ab09017059c223833709de1d4c33584650d5a0e2413682b3152a0fd61fa8ab88713088c42b42818e620cdc3a986650cd6176435686fb05fa0bfc3db86cb055a0a420c0d0c1141e28bc1ad898482cf06040b38aa90501059e0c082810f8e0e240b383311016) (q (ReplayFast.packedGroup 6 0x459e02283f0a2cb180430a86faa2c712241f2465d8e2a19742e88618a2c31eac3fa514f8086453a8afc9050d75456e835850b22b60402178c2f1125d4576835850b020a456e0078800a2b3142c8abc08d0209453631283fea2170ffc35d905d920a2252826c04509620fc2824c28b214d41162108a449ef714444894f6581d603c41874a7d8bf618a42ec4a5585163a7251ec05500e9264628d851d0c021bea49bc62f041524d612082be925b18b4206492980aa2962493c05500dd249611182be91db0f3c476491d8dd23d9248ac7352091244e01b89909223170c235490f8ea229f2486c72b1479240e39590448c4f1cac31343e1879e0f821f2c3cf07c90f7e1e783de87c70f3c1f144bf8e5a12fa46dc72d20b91cf6393873c8e831c9c3a0473b8e4e1cea39fc7270e7d130639684c08f4b1ca43d247a38e521e8a200c3d108010fee1e883fa87ff0f441ff42d78c8a4132161c2c305ad0ff61e883fc91030b34885487b9ef6112c52a4835910220d2178c91d05e121e643d887890bf21ec42f484b90f6212a420c87b1081208e43d8822912f249c44b4845924e211244dc8db113523ee494890c91bb24a446e4843925a210a468c8d1126d21de468887691d7240c49a47ff922a1ffa464c91511d5224e48a88929003249440047fb924a1fea45dc92511f522e649288c88dbb244c36e489f92221b7244ec90f0db9145e45d8516913722e428b443d913a10f244cc89b0879225e44c843c90df227c21e4801912e10f2178c86f05e1004e40080128fff1ffc00947fb8ff6004a0b7c73302dd433e39890ce90170cdc4054a1f87a6287a1a7c65d069d2a263998a88a16f1cc485b50a58e664292119c733046510461ea841088130f54204407580ba01d23dac7310f690d36166834c8f7b1cc43de47b78e621eda23fc3d708fd1d4e39787528f771cc43dd409585a20252171c2cb05c518f6399863ca0a31ccc82846418e66190231cc7330c71412e399904a8c771ccc31d463f8e6618fa207c3d5081d102e1ea840a8bb30f642ec43e987a60fa21f8c3d307e10fbe1e983ee87db0f4c1f641b1859e06c2037c05d00dd134e39a84d295230f4c8a646ed8dda2a42522c3d3148905ae3df816a82cf1efc0b351558d7a15bc8a9c901119b240c4664991822602344c88060a2a318dc105514f861e03c416c80b6a29b011c257861507e1452e2dd8ac0a0231474808514987aa107c522407180ba16ec86280f30772066c5208053050601c28a3c283061d24164688904a28b17e430486faa2870f4c25183f0a28319fc12a8a32a27f1e8435e4a478a3216a4523513d85161b2a89dc2770d7544e602181e8a26f0ecc14482bca26b19f435e513387c644c6857869c87d70f4c251804707d516f62de846aa0f31e0c29e486d85e21b7483c886c83df089418741e783de006c0f3512f80ba014c1468070a25b0c9c19880b6a023146c37d4f7ba022114c22a902c9ebb3dec0928f5c9ef73a7c08c8f7aa257217441f487185e2220443850ef8fea43bc3fb51298e96141241cc9271071449e01680bca147141433c90a30cdd449633c86770ba21902891c67109c619ca3a1c7430ff144861e983ea9023249c408511f83aa08b288bc3d7089139ce1e9804707d92ae65248a5b0f8e294a461c8c312062222558c07315622ae488b8e7308a6393288ec76b0f71446e3c1869e9ce7407c4e38799053a09c473951198b9240fe217846ca03f16fc2354855a03e2152739c25f1ce62fc281bc5db03d53df605e81389dd716242354ab19efa445c55c8453156240dc09281291dd540de7e281311d452ac67be911700e62ae4229829d1bce0eac558903708d6170c1e38799207e1dfc6244ab180e62ae422991171efa097c2358589156239027cbc7ad051e1b327bec0730b6e3e5a1cec0831b050d2e166839d06953a867508125021e04a47464ea19d4204c408e8e829d433a8408c8f7ca22f01cc2d58f96956310d4219878315613e5e23580729ecb1bbc349863d0da13d562cd853c9ce71df43c18e4886930b341a448e381063622039cab908ae112c0398d9a90eb0eb41bd4837923a238a039c8371572114c225807302a638da039cab9106e39cc229844b00e621d447bd0eb1dbe0474745487590ea3b8408c8f9690eb042414e85a90a322aa487e819f03360cc41e14073906e2ae42258e73048a017422984351eca35fc71b8e3b10ea38d43c1869f11de23dc039892511a209dc7aa487580ba10d45548e3f0efa1a7c47a88f71206234443a881706fe01841698035006e01bc6da802102660a027b2c8371572112c7398453074e0eb47b28e371c7e16d40d0819f201f03cc09c4f65875a114c2258e37155238fa739c455089638f2558cab10d3d39862d6900e921b243436e483795723d947308ab9106e112c739810f02523e52739c3ab04be112c21a91170d3e23d448188751ce5445e22587831c69443601181e8906f097c7308ab9089610d47dc87830d3e23bc492883710aa2ae42258e611f72443408e8f7aa21b2ae42258f7b086a10cc19f8fc1820a003411f4e619572114c2258e370b4639827aec10f1d15398655c8e611eb93efe83588729ecb112c71d4f5d8896378c7ae825f07560a741e3910c9cc32ae42258e611f7e3d760418ee49ce743e41bd4e6195723984229844b222d) (ReplayFast.packedGroup 6 0x14ea99ac67f047d4cce2db846690cb21941614a67840e18ea100c03314ce080418753318ec61d942245275808a49d2997c38f0f454cb63228902a65735bc6ca80871b354ca600a802303d94c9e147932582a23a72991c27b04794c86284886ea63f1c1439f531d87260d2298dc19507894c660b1931780aa429a98ac7570f45210e38f89f28297027407140e780f6039c0a5884310554c4e3a585c70a014c4634586aea61f1d843dc4efd8a123bf2986c51908914c2e80887890aa14b0e02392c291330f4444c53098b16118a983c7ab0d9d4c163d08c72a6070e943de53018b2e118a962c5b925894bfe3ba8550a5fb200429f867b0eea1aba97dc5530ab2141c3ba92f9900223bc34f52f7942a15fc1d287b6a5eb054c0d04071826601c2978c5bb25e14bce22186aca5e30efc3a5878f0ff14bbe2218552a5db014485952eb8b4e4662974c497094a484a8b6c4b522d94b9e07b80ef061d4b9621e92e3a12e14e28eec60723b94b863978670a4231acc356876324214b7e302904ca5bb088c96dc26b057d4b6612681a700c21ffc40952d782a601ba96ac4430d554b4e023860d07e14b4613b8e9ca59f0efc0d152cd8d1e1a34257849d0df54b2e1df82bea5932004451484b909623e244cd14d0cfa2262963c7ab0b094b163c78550a587184c8a152bf8c2609ac95f52c1834e06fa8fbc68b051644bc8fb86aca57f0fc48d786aca57b3b5c2a052bb8b5e160295cc15314a94ade0a985828a4f149c23152b58b4e155284ac04110aa4252899c3cf22654ace34586cca5271c8c94952b181220c3a957d15f10dd4ab68d98104a55712ac2169120a50b0104942528d8cfe2284420885f2519423684681bea553092493451ff88aa47fa8d3d1a707c54a9e8a392a582ae01ba946d28d02014a8e290851f24f14a8633f8249253f1a7494eca2310dd4a6e2908448a53301042f783e4a52f19fc40048999126226294ac4cb08154a4e0ef884ca52319fc44b5275895649d211dc67f049208ea947c67f04754a36006823aa51712248e588c323514a263bd859b0a814a1e18c873aa50b475c8469082a2671794899528390aa0f8a940c427125949fe1ea8427216149f6046924aa4f70e9c15e51cb807e472a8c9c27f232549e62fe860f0df549de2519275883e4482939c60d03d549c622c86baa4df168c2a8526d90320182874c789242643a2935c71b0c3149a633f909ea4cf1164400514780de451c853526586560b8a931d21500c149861cd8348a4bf0a34147830ea4bb203c447881710ba45340059084a4b701d492cc15702b20c3a8a3c3a1228d495e09e806ea353163c8d4525584ee429a929c5190aa1494689083ed0bf246b2927c7510cf149360e78032a4970504924c5110201491e2dc85509f6f03d47db52458d0a08ea921c05100a60c3a8a6c455229949069098448a47f11bc25f849114ba22ca91ed04d0c022a4480883d3094e01742d184490aa21d8c8b28093245d48ee02292398956448291bc02303d548d607a80ed061d22de43888b6a4670f54848523180b20c3a917c4c308fd48b633e869c89671e442598556a45747bc37d52298c2641b2913c613209948960fd829290db163429c434590ba004a1a1c343068a21b2911c62d0ce54886318840ea43f0524489521d894e02ea90dc5c10aa9486622a862507f5485e35482bea42b25341f152138d1e484634686faa41f02dc05c920d8e4a2132905c6af08921dd4283853ea413023408989a6a40f07940f4861105c548163ba8538a40709348bac685034e45d2900d0110df61a3c22451eb80ba1a2c30391eaa3ff1a1444b51fd8bb60f8a8fdc897119547e61e98448a34711548d151f795121b2a8fac4c508fd47ce3458a8aa3e313148f7c09308fd47b601681e8a273184c73940c1a2720b8a05dc0c1003202ea8f5ca7d23bd47a602a8927214e0a0c52083b923cf03dc0d151db8c2217fc8ed51e58f121bea1f3c5fd0c1e0f9c808855723c71a9422451e194aa0a2c8978151029a290482383b90579477e35591178f221e2480891170df547761358223008607a401680b8a3b740442aa85530f120e228ecc39b110141b6345906ca3af105c8e651d58d7623f447f9087112642148e9c00b07fd47463c586faa39f1e3c35551cd8bd60f8a8e5c48907c14726194872505c5471e3a585c70ff14716023861307e1470e21683eca383171c8dfc7f90fee1db63b087bc873f0e7c3b687bc927f180c49f51bd8ba218ea8ddc7db0f2d46e6520806f1d3a0144143830ea36f01bc028830ea36b12ac1f851b3907a10f28d8c5db0d5946be347868d235b126425486faa357142c08251a98a1214ea8d1c5eb082e468a8d0d1a107c5469e4478882a34b132c06e51a387c618948d0c883111e0ffa8cfc3b3035a0a6a8cec6070d59466e30286aca31f463c8ca51998f5615fa8cbca23002544a62e39128a32b023408b81008ee31dc41a540d381a6035c019519380d6419c11d47218e4212da8c8c77b0d45463e8879162a31b069c11d518b8c5a10228c4c77b0d3d461e26d840aa30b131c2045183a2fe08ea8c0c8bd0a7545fe42f88a0a2fb109c206517b88861b228bcc273057d29f60d78a7ca2ef171c281517584fe08ea8b9c509114145c60d68032a2df142c081516d89421bea8b5c3bf057945a6096803700c1)))) (q (q (ReplayFast.packedGroup 6 0x23bc350547f8a1215b2a3cd47900ee50fc653547d8b8a4eb28d5c11b235551ee3918616a1630f54858547980f6330a8d5c2c9058a46aa4b8c9710d9151de2d48552a8eb147493c54738a3249ba945c44f23ae27342314d5f82464a2a687cd5f1a0e01ec687547187420a4aa37c60703d151b64238858a8d711649575469814e00ca2a1c5430891519e26384272315519602a9280a8c7142429e546180aa49fa873c3d721cd517e2118468a4af012492b527d821649f220ec41d08d1517602a8494a8b710aca2cc60d1ce5515e1e8850908a620028dac0452369515630293c4a8a7142429f508da11a0f8aa28c4c709fd513e2148468a89b1424933544b88324532a24c18b27314ab619f868525594f362c5935f117a4f328b8c3d500b245c2a23c4c90b011b16362844881d3158407440b38e4a02cc9324193815e064a39dc3230e75511635a87a2a887129c17149c1888e01744e08294a88303640b1543f8b8a11aaa1ec4f3016d28a63828a28a8770c9ca1cc71f109950de0578134a32f19fc0d391970d393e567ca81131ecd4eae38293aaa86b0cfc6b9543387461eeaa18c7570f4950be1cd86cc945328a49d5542da14241ac11e823908760034082482f905e0382830d0610381415e00b802720ad50ae3ae87a485cb0ca439181d905c950a6212892ca84f0cb41715425865a1c644265423888e508613586ae953b09dc15e4a798e4a02d47ad498d931a2a7429b8a7895070e6c85f4193826a064c5418138a83f09540304a83815e111419582e310861c942a8498d931a14cc29a8a82931b25dc298898ca83b0ccc3f189c8a2a71afc8a9856aa0d305244d3906926e94c8e285833f27d244ac991541b875a1dfc3eb541984ba3b3aa0bc1a72109505602a8032a827132c31b830ea823142c19f93e9001a4f2a9abc3d526ad4fbe1d693eea6471a14991540f827a3a72a06c055124e102c09e84b90ad9502e19582de9f6b02247da53e180aa22ac9f0890508761ae2a04c4c7274d501e025914ca80b0cfc342915ca807113ca00c59727ff1dfc9808ed70a794ff61459316a7f7098c03052c9a592118a9fcc71913e54fde1288ecea21b005488653f58046186c20649078d76217c48353f38ba218e29f8c0df0b1206829f7c77f06f510de21b800f08724fa419f93ed907e4fae42e823ea7d30cfc08e8104a7cf0ca416f53e580aa24b29d4c68527514f8e30885ff0df5455603790a7027a09dc8aa53e19156228c48288b90ade15ac09e84b900ea104413b86230d7d4f7e0c48926a7bb1e0c33e8a60a7b7113c8e593d9939a4c029ebc68b261a447422453d58cfe094c19f843d10de20f442e810527a7003499a44678b56119a9e8c50b022204029e7c1290b1e4f362849078a79741ac8508103047204f496853c991e21a729e3c03b07c14f1621684a307d14f0e143828325ce29040d053c18b6e4eb29dfc7750d354ef62d28466a7770f849dcc8c30a714ede03781a100a2014c53a53b5a5ce06829d9c5c308d94ec630386b2a75f107489053ad8846119a46dc153124d12561ea841f2161123e28c92c485d7125436b848e82970c5c0a540e98192236a070c0e905d603829d5c3190e79488602c9220a2ef1d2c8bb523180ae48c29d4c7a10d712f2619f8bc8a74f14642bf4915922a13f29d2c02d003602f2893c043224e07b29d1c21327433f5c39f539f872e057c17c83c4a73b0f54224539b80aa102a91fc569019248fa9ccc33107894e5e39f88dd123148de00a9236932b0cc44ca4a6994d20b0a9cac043017a4e4e01681eaa68b115c9a24f438a961c743c94f178aee3c561d287ba9e233d0c7888f150bca3c5a7a1d3930bd617bc7a153939e5a179c7955391a2ca4e3e02383f0a71b0dac1b8835f17f92efe5df8bc115fa0d445804bc1977e0d541ad8bc0a71709ac98849ab85960b444d55389811a00dc082895592aa01825dfcaff177e0d9c5e44bd597ce11845ee47438f1a1d0a5e7c25104963aca5e3d38917aa2f1c1a88bcea7134e245e4835d17814e261ab8369177d34366da89131b99032e06780cb0065339e6868ce7010233e2686c079010e34329c3c1330962011405f538599aa106c65d5383a6e638629c0c83d11514dfe2f2841b07c54df64a680609cc73b1c0408e62a6f7205c030532b8bee40427fac7350e5e140279dc04b1af93c9606a80329dcb4cac3fed0d10ff939b67928ec31cda02047724f259e763fd403d8f249e77021c03c8f3aa6f340443c684a50ab14dde2529010a6eb012c22b806aa6e7106c20c8e16a1a30204868537180f23ca29b1c03f07c14d869b19360a50f1c14943536f8c9a2dfa9b6c44326d71ccc39886c8a6d3015c2065367808602da63ccc2716aa03ec5ce4c1598f230b41ae8c14a6cb197c54452b1808602ec05c82cb25614d8e9b18bb70caa31da9b1c6570ca22eca9b0cbaf18ba194c630440389a6100c282535f8cfa113c400535d8bb60fba9adc13d097215c29acc2610d3d4d5e02a90b0a6ab046c2858100a6a722148e553518a12113444b534f80960ffa9a6d0970a814d2e34282550d7a01849a4c819120d4d1e19a822e94c32984030534580960ff29a1c5c508d94d0612a8f7aa2b34564052835d0a7d4cfe3c1853ea32b142c8ca533d918614fa99dc33f1142217c11e5339901e018299bc3e11186) (q (ReplayFast.packedGroup 6 0x24320d4c03f2afa36142268c8f191a324464983cf264e44bca3290a700de34a46be82771ae604f4188867f0492144404691ab087a08ec8c19291110620f42f685e1001606a44489363020e0ff424284bb068555f69bf957b9116288c95451fd8b76323c6498153148e1464a2385830972131c6be844b25ae528400a80230092014c1d183fd061e4b9c44890ab0342221419391fcaaf302cc171871f0ab155de1ca83c2aaeb50e405d5573872a0a4a857c3e3215e1a82ab8c67d289924363ba85588eef1ddc486507da0fa0ff2ab7c67d08aa2002ab6c67d08aa225a83ec487090641f2ab5c50b04be1e0ca805545aa8a35faab4c3990f75559e43c837eaaaf126caab4ccb99961b3aab2c11d2821558e13b951ea74b4e940f25561834e557e16a908ea69b472c24481230edf4d34444434d8ede0d32937d26f0d3d557631b8410aab7043c19f8c94aab3188caa65557812648baaaac74b0ce12a7e33f8a9eaaa7130c8cc5551894e16e49bc8552aa9f424c2f7950d11155526aa48582a56b146495a554d898e1042aa5c67d0d3d55263cf82770d7949be28c877524dd551e3d88772aa8b35e40448d74a3fb47f40f555438b12118aaa0c90b122d53c628893d4a2bf11548af5095a12a547a8fdc51123f653c28afc6250bca19f41f1913111da222c14f915eaa7f142c9af54f5a9ea118a11dc67f20ee44c44778005214208eaa9ec5ef211954ee1cb83c0aa73144495645a78f56169c3fb55378bde5472a9ac2cb059e07aaa99c4f709e21542a98c83b104e0282a74c62529d154b63d5952caa5f01048e653d190724f42a96c5ad0fed54ae19f8bcaa0f7013483d552987fe0fec35c804d26be1d6c2b2907aaa4f03341875525911e4532a91c62518bd54869f98c5eaa3f19fc127918caa3b19f4898551b8a1604749ea5519889a164c23154e98d0a53a2a8bc02d03c954561478a3caa27105466055119bee543e2f7950d944641daa85c25f223554269548e38a0ef092483b55078cfe4b04a82c84b0d41540e13d86bcaa0319f497c54ff8d3e21e643c88f8a9fb1eac2d68582a9f71d2c2dc80df0a0953e6a2b94f7917a4f3a8c0c5090b1e048c2449180a9eb4d7c4514e618f5639820f7c21d03dd53ce31790c2a9e30504288856ca353048c24491a8a9df16e49bb54ed80aa10343189471924e51c498b54eb84ee4c5aa74c27b0d75539e87f94e58836105471653778aaa4ddc2ac54e3850e3a741cb82baa49b078c92654e183ce24e415f51ed803247b2a6fc22105b2079aa6ec03b02365364a6dd09900c14a9602892a4a9b3142c08d853ca9af110c35751b9808646e40f3932903da086c11094c9059e34a28dcc2cb05b246e418494d580a6451aa69c2871d39534602a8927029a451aa67c7330e6a015420854bf84d6181c11192e103ce0b2ca5f54cd823204ac6d454cb80c225341f054898076046419f948900c15326143815100e9531e28585091ba1443e8e5910f232940e6227844d20715316227844b1c61530e2c585971ca152fea5f8283050e34a4a60c3b9044e0afaa5fd0a71d3a0ae40288151208d52f6225844d1c55035e14594a1264e1a2c36680d705761bcc1df87b8a97736ac6f294b9a39625348b44577882a37820abc5770afa1402076c05102ae132404880ed01b93f3e7e785911f953f362c585971f9952de2ac80bb0f222132a5ac1a7211952ce3998410a48b069c92254b19c824d5c71454ab824e46a2a54c6ab08861542a3cc44f08c5499e22691ab8a22200281dc4131c72105c9ab8e26994314243429266992b14440a081028593164c2ce903a858351e41608c94858f104c99942c18582090416482c5058e00ec1e791ab023232828d5c061102e203c42e87fb0092429c13b823899971e7c2b742c1858252ac80f94a9010e330a160c2c1007632cc6658ca12356046c41e8815295f091c03054ad88264d0aa55d4a90106329aa54c2c11965529e22186b0858351e41608c94a94b131437d54a182a63a7266ec053214d322e00e803103c90b0616080d719ba528415c82bb065e322a9bdc3931101322e16482c700760f3c74e90a70092014c3ff937b1915528614394a1058a09445e654a191025282a51c723109952861a4876f0d5d46de37086ef0c3934a652091b699170b046948c8b148133761608cdd01af0a2c345913d20921b3415c82bb1d3a035c1d2832f20b149560249254a93f1cd406c830ea5c31ccc970537b90b2521266ec03b19ba4deca424833864e20caa4ec2b905760cbc117513f88b244faa4dc41707c5526612894978f422fcaa4ac6250f42320a9bdc251024a21749bd54058e361872846c04121194f7608e9404a75309a49ee4865862e219296cc03925b149462169250a31f00fc8c75323848a4c8a9c6c45927512f069c68bc0a43f144490f538982264e22990c44d2641524e2279300a34701048d153e98a164fa24c6c109131910de0088436a6370c9c98d51d78082475a8cec26b2339458e01f9162a8930e5ca24534f88ae4d3aa15c38b28554aae02292aaa63f0c6498f522f8a3e48ba486c649121944c689883e2a92305641d1807494fb1a4453e480b8e2a202aa47c8fd0d795236342823e818303040f354858d0a5212a45c4172299522640b868527d5521e2128468a90b0b141638251047d520e1ca8298a903) (ReplayFast.packedGroup 6 0x12941c44f55824e1dec7aa472b807615442aa84810212532a394c7290e561ae2ad9c74b0cf156c63d787f6a4a716949295549939a51e290ac0610bb648520d2c1a52911542608990fd2671526e7b48f991ef640a233ac6230ce9518e221847f15894a362c79462a2fb0cfca1643fb8cfa427a080c3fb0202382216dc03b0bca526a080c3fb02020f3c16d95b511b64c5c71d8e3704ee09846e68511251a19f422c90fd112e23bc47e917ca51b098401d928d11f220649b1c11900c14cfe3a585c70fed49c6284933ea2fb427c02a8e3922fa518431192711c6d4d66048815ea51b38f4a329508a1d7188c8be42db87f6040401d83cf2b66098416d95b51c4e38f433e928d11de203c9ac80610eea04249b18db521d654462dd84a70ab14d8e0898dcca51b115433e88bb2ade141c9468e3721fa3732946c1530b5e5524a50515d8266156216dd5b307f656e416d9327225e332466292e71a5237dc71383cf2a22222c33f90932532104c87f84810ea214142dd85af1c6a38dc284845310dd067607985bb026615640ce943b01750b6eadc95b307f6040401d83cf05b64c9c8978cc5199234a416c82f91c4e010c130867f251a0084686914f1c6a04240308ab11b9a203c19f915ca51b03cc96b806f214e38dc09e827708a63734288928d0212046c05d84a71c693d163a8833a9a1b03cc253936285b756e408095b304c20fec993912f199233146da8d2925ce0be4ae08d0d00da3d1471f867f05f2389c6628cc904c200ecad8841321fe1d4416d8e35196f04b43bd8a6085b700542dd82db196d3436a508d0d1d3956c6130803b079e52e48998e351c7256f4ad88dccab834b5c0378d0d9c6e04f468695bf8a223732adeccc51992005416d8dcd2b6e38daaddc511271156e608083fb2b693ede0218fb6ab6f114c8d555b58106378aad9c3fb1c7556c60899338996f141465b8502ab5f0f640d78032ab5b0b2c05e4fdf8bde17947ef52c78b5a4b1a287c6830a1e2002ad5c65316ed568e103863e8eb3043492543fb879e0fec209841b082a568c7038e111c1e015420690b128ca188c7068e130cfa1d62ad4c905196554b633e946a996f11d42694cb3889e566246ac74b2a5914ae2c88c5687f70404ad18e1107f609a42958e130cfa015401d83cf2266383ca30917d1c1a188c3acd31704ee51ac6e3452ba8ca56bc70743fbab460404ad48e111c0e56c470783fb1c2609a433e844b00760f3c89885ed0bc214ac9e3888b110622344438a232ade2064453869f0a0e018423187750a6a04242c485551c1514ae33e844b196e32cc0b295ab00c2298440788112ade2294238852b0eb2118c48588d50efa371c87e859e87f709a401d95ad278e424c1f184811be2176c1fd55ad911a2064ad643fba64e32e465a912f1a520be40f7875125ce112c01d95ab00c2203c408888f114a118c2c4850109720ff41fd80490c464b5caaa8e0d0b223852ad8d5a302023844ad7c03b26fe223440c82692b5b0184ad5c1191b8d56a6ad181012b4f02146ee55a5864e0c3a846c5eb2119568e0438100ab4312e427e559f8ea2140a8c7c50b231d51ae288946aa8e301542069317040e51c287ec4592355291e2d4851921f904060808d7e89871d4433b42db80a6014401185af02a629f452385190986160c87e87b1061e07bc37d860b05b556763638670ab3719f495755998cfa1aea53fca7f0d45565e8e588c32b21565609e8926ab2712e409e947eab23142c24481170a753d162e38f44ab1f0b6405d5393a29e0b649c9490d889a2432ac6c4bb1942228aac5d2911121562639a87310b09561e28892a0ab0b097c3c186a2ab0709ec34281a7230555f613d954f8d0a4abaa76c33f184d52d62f5824329690406080841b2a9e104cabe94ed1b095606288957f912e23f2abec3db218d553e20983db218e4f946c2530980aa4c22a80c93903d504060808d78a923189432d5363826602e255ac7ab15694c2626381530b5e161420886c700e94c1619f8afe8abb4b5c6c141019b0e0404aa78d768203361caa283cf020236042ae8d71260a01546be844b261247f46c1530980a6008c021954501e6323c64981530b5e52840d083951a520b64855827103c94c1696b8d83089a47f6284890d89764a44452455d991e324c8e58883110e223c45384bb1b06054c2d792d7254a236ca50804900a635f4225846307fa165c25c8d8b0b0a29d41d193b48977113498441019b0e323c6499545079e16ec080813301e6010c2538d730ab202e405d877504be008404882dd0976360c22685112a0236242ae88a508c616446c590c5225e29d22aec3cf252112ee0a985192212160c0ce949103531f7c86741019b0e323c6499545079e35c401f91fd1b0611340d4804900a601546be8d730a22023425d92e7264e362433e935f2ada10f44518891107a118c1fe8561022a040225dc1a900a60144aa28d71007e47f46c185bb191e324c25d8a41061e068499383b7073236246c58591260912eeaa28d71007e47f40d48d83089a361c1e78d730976220c33f91aa897700fc6c3937f07c636142ed8225047709c488641a9aa8a361c6b8803f23fa360c22685bb079e06a46c4867d214e09dc11d848107c2222c4418887120a4d7c45386bd06871574231423b80de09dc09e8d730a22092494695010212))) (q (ReplayFast.packedGroup 6 0x19f41e7858d0a12513497288ef07ba58324aac02d01e64d9a034c1c3007601a413489550bca0f8c445888d144620640308f0300f63db480f95e1007627b2781c5e52c0604ac781495584d201a44aa95df203e49eaaefd61312aa3c1a93dcdbb2972390a783c07b1c71201666b88048b6748c4268841080d325540e1803b079e09a478385b30bca0f8c03d888b1106223442e881900c2042493d81312a0e1dd41b1867f047a01a440085071c7e583c724527b807616cc4f6c5e52bbd16ce72b877d00f6585401d8e39203e58147218061101e205483590971dfa392c2d980f313da374c159927aac2b1a5c01d83cf0cfe5854084813300c2203c7218dd30a1656e40348800ac2b38e480f87992c0a2c3a783c269038600ecb0985e507c6222c4468a2310320184b0181191e0d584e4aa8da0ac2304cca88560f8b7e1552b06c67d0d35582e51196029edb04acb018f6cac1304ac7b456078e621b3ab02c1311c85580e3be86a28a73142429c55ff8bde17946fe55f7827a03fa00dc02d003602fa4aac2552bde2552af0c12b02623dca4aac955038657dc4aa95ff2bc155d60798133094e55d4a8855e180f657846fb55ffabde57fa911c4252445580633f95eb1b6957fe4aa81c32bee088c4aa803b00f657f63be95fbabe63732afccdb5297238d2afbc07b1c7d57d633e95eaabe7046493d55f18b6611b254ec5ef2126222c424885d2a3e2a7496055ef885e4d0aaf6c67f2261255612a8954abd71df40958a60a4f7018440b88772b720cfc13b927b06f557a698786ccabcf109c911495592aa19fc01d95e5abaa363aaf1c07b1bed57862f7803b2bbf19fcaeec77d215d576e13982b8abb304ac03055d58efa0464530518d914a26f4aa549558386369a49ac72f0e621fda3a1c88d021249b20e1c74303860efc4aa918d08264464aea8e350cfe09a42e385e5213e00ec47988f9110e20648b18061126a36d2aeac269082644642e384171c4e17941df803b2bb238f433e909f11e623e4443881907ca01842408109218a1564aea8db4abb3171c2099119199233141df803b0cfe575caea90c51b69575e3fc87f50e9e1eb4a09d2310816504c20655d58eea1a8447c9299825649b28c6c1c30e8625542f2929904d24632ae2d5c50345463688c85c900760f8c4468819077e018408481a32a0e1dd48c6529983861d0c4aa92992ba709a42f295c98076558a94cc26912aa179401d83e3111a20641df80611c6a04242e081a325321dd4a835299a5321562ae3d2312161255612a95c92b8e38e4a5c8dbb0b920efc01d80f3034627b4084895493db068c0d08109027a27b46e955c98826446471c55c79c7216f472155c5819a067aab1d5cf07c5541e33f90aea53313cc3fc518d89f61fe24f6c33f22dd24d608489ec8e8701ec3a1481b883636823a1c1c304aa1d0c4458a2324d236823a1c03b26fe3682297c79f0fe9070e3a189352a0e09a42e3918d0a5e104c88c8e3d0cfa37dc2f783bf0d2e00ec1ed881b253212043a58ab50a0a1fe410680f30eea36d435082d511e6211c0e1452fa31a14bc88c95c51bed206e445885d240514be8c683bf00760f3cab185ef2126222c441888d1446206c40c80610212571c0d1819f0a5e04f4066937504ee48b415e8cdf19c219b482383a50fed571e2e485b50b8238f471b95711c6914be01d9093111a206403088830bde0f3cae284251c6219f422e90af10021dd4283852f0e5638a2ae2d093111621749018e3ca31b09a41df869707b646342099119199233142e3874b156a1fdc10f87ad208e4b9c28180d90341570e31695c926d2571c823518d8076570c88c918d1bed570e01d918d2ac710bc6fb518d8bde424c445884910ba19fc8c692c104ee54f6106916aaa0f24d44e38d9a926b01ec49a4ab58b8e1d2cae287f8926b24d42098743077e1a5c01d83db1b2617bc13385c70e961fe43ba95c5041a541a49ac07b126a08343a18d9304ce29f60d3953c926b1d0c1df807b1b26424c44582bd10ba558a3a1c93508262ad42e0846d077e1d0c111803b2b8601ec6648cc514fa38f433e82690e961fdc3fc86790ec21dd42ed85fb0df61a8424b88f90a0a20640798061150b04ac6da4a7d882617041df8743044629f43a58a850fee19dc3c387ad0c5e1bec97384970a0957362ed86a0ab87366c64d8c970e86104c20a8d990e961fdc3fc86790ec217ec37d8497098a13f255acab5126944662e4846c956b104c34b95cc926b088c1df8935156a170481f91192b85574644086db0fe9446611183bf00760af413b807b20e356e46e64ab584460efc49a95c3223200ec1e78ab500f638d471e867d08ba373408d850b20e12ad61df803b079e01ec71a867f0b8e2ad471b845b0a123734450811b24d9573e098937cab87088c1df89352b9e17041df803b0e961fe43ba95c31b4a19f453090c502563632ae1c3bf0e961fe43ba82230076570aae7c223077e24d401d95cf1b3a36949d4c1312751573e11183bf0076171c3a58a850eea570e33f90af0bb6570c8b555c5ab8a1c6c33c55cd877e171c3a587f90fee1d8411186790c161e6aae5c60b0e3e079aae4c62d125a19dc9b480590e9a0c3cae3c2890f5a1b3aae2c6790cee174430f55c3ab3a1fdaae0c5ef0d4156f63a58676ab730cfc08c942d26712a761068a9c8713) (q (ReplayFast.packedGroup 6 0x12441e78e510e52376266bc30d04d2335c1df82bb0d2e09ca375c151029a290482c86df0dd61cbc30f866e99af124401d95371c05215633e9132861b09a418682770cfa00ec89995b91ba50c36af7830d044601a4143826910aa0efc7cd8cd71aba345a68cc5c71269345e13b803b1a2e56e468c4d17807609dc68b8d1c99af09dc3a58cd69f370efc111803b25ae054c2da8015033e1d0c08492152a69215613b849110a93dae65081312671345eadc8d169e9b56e46514d5d8e9a470266bc03b089e54742ed86710c4632cc47e8905137a22acaa584630eea16243fc4855807656e46ec430d8d2e09cc13b826910aa01a42488cd705f20c041868e031a3b0efc2e393c299af01a41438283196232bca60830e90ab424c42a9244892350fc248450d88461032248cd1d0826143424887bf00d200ec81d8e3721fe249c98b8055081a054414590a50f7635742f28fdf19ae40c26aecc7b0f4238f268ec4910a1a09a401d8d1d1aa31794af64d1d9f3219fcaea4cd79aaa355c46d931729a240a413b82210f4211649c9934a8a1b1244034850d0a5b105420d841307b60f3c9c28e2d0e864c5c02a840d0cfe392c13b828b0c46374ca358e548a1b095468e852d092201a401d8cdf1caa1d0c899937f1c9e10d4286452d892201a401d83cf0cfa113c899852d19aa335c721874300e2392c6dd95091ba53476034828b29424c5ca5e849100760f3c33f91331a37392c6e987298a2204649ea450d939a3f92248d5ef00d214342488e3d198a33248f044918a1a1244034803b0e525194134867f2baa375a394c4151c62544c65f91e08a1b12443df803b0a1a09a4b09450d8cfa01a4134850d0e5223bcaf2450d80d2105413484130a1a504ca58490d998a1d0ea5082870b5e054cac492d700a63f72394c415079e22ec87e913f04ee4c5c6e5450d8cfa01a401d85bb292e105496b946129424a940299513197e0a1c18792e71ed512460348d5d044609a424887290ef652e4286858d29ba1d0c7cd828b14aa41248979327057a05340c380211a3235447a447438a120f3c486450d80d2357411182690a1a12443a182690e5252e43bd80691aba088c28684910b2e5374727828b14aa41248979327057a05340c380211a3a346c8a78f4c8e5312441348d5d044601a401d872921521df433f90af0bb657cc9708f9b2092478400a95349aa3345c8a747439aa240b2394c0691aba088c134803b0cfe44c42ed95068a1b00ec0a985af29424bd49da82af0bb6067c3a183e2892300ec9d4803b04d254742f085ed0cfa0f3caee84590efa57acaa588ef11e6428445d850f1002221c394850d07c21244456948512154e8e19193a2abcb1df4aa555dd80d23574111803b04d254742ed867d2a0f4ed4720949799a63344038960aa76b4b5c0a985af29424bd400a80532b120a1c157953527694bd696b81530b5e528400a802300a6562414381e505963f769738d291ed70ee497a4d5d807635743bd82691ed617bca834f6b80d2357413495fd2c1238026aec7bf00d200ec1348d5d1aa619ec7b585ef2bb93dae6ae960900d135767ee82692bca525c034803b10f63804849888d110e206445380611c9e3f948128d5b1aba01c47b581131f35579603481532942295413b90951c013f76a4b806900760f3c35a867d2bca21ec134951d0bde37ec7ee8fe5114643f46e24fdd9fba34ac69680711eb254247c455e580d200ec96b81530b5e52840299589050e09a4a8e85ef2bca0ee46578d28abcb068465792e6a92f01a4a328269292e19fcaf2452d8ef600ec1e7867d2a96298447788f31002221c29683e0ac2b17bc85755fd8ef600ec33e951d2a9617bc5308a23023622aca498f88a92f57f4a4b50a9889a3f94452877d0cfe42a2b05d5eb1b71354e14594a1264e4dacb0586cc9aa30a2ca508d531aa24782b05d1e10de61ee2b04ccb1195e4782afec03b2a3a17bc33e87bf00d20f3c46d8927262e37ec0a88277055e11643d087bb227e312c47e8905137a4a44455954b0a221f442318f88abcb00ec89885ef1c01525e01d951d0bde1efc03488db124e05443dd94971bf53f962c88462929b17bc2f28fe4838745a44a6916280d3070ca568068a82700ec9d4513788b620024f6c45913d9206e3bd954a8387070c89b8e3f226e579412a8069082600ec40d90ff0cfe33246628e39282649a447c881900c257ac0988db5218a38d2a09c3b30772504a9c9c2f505ee0be46aa8d570212582402193929037206c89b82550076088cafe51798c5a4a048c595e70cee13143058751158a586a89bc0692c2e01a4209881b082a579411190c90c5a4a048c586770e6a1d4403d8c97226e48c240dc81b038638fc40d91791fbe095401d877d0d4623e440c8061025604c4b0c8db51c6a0ee486251799036070c71f8255103658548bc960b102d586e4b89230a2f3206c12a803b00c245e41139618a2f31a5c8bc83b92c3304ac0988db52aea38d240dd61900f6206c034561980f601a420a95e504aa0f3c6c98d990bde519c6cf867f0d3a23bc9338d8eabcb579471e95e504aa070c01d9612ac2f01ec40d56158bde37daaf2d60f0cfa09540e1807b2bc9584e33e8e3f2baa3732b07c07b1b49579601d95e51b4d581603d8d92ac071c8c93255df887a3db684b853e9e0705542c049ed8ef6) (ReplayFast.packedGroup 6 0x4776253813301e616ec86291dd077252da2d2c5a508d54ed61568670a72709dcadc537d8886155a7a0c44f1e814d2e03292531ca54c0e03b9214a4a74c0c92991c0a6731dfc2a051c180ca4704857530380ee42ba97ad5ef24d309346ed525380ca4856af78deaa3d30934af151c180f638ea8a7c24d1b2542be0328da2a153316415c82bf072a42cc9cc5071911e188c02483fea06f0c3c53e82bd20630e643664a7d850a29f2696c2d12b593466399872f0ced316616582cf03c929f6144830e80cb00ec62c8d2d18b229f401d806504d234640928061101e40c47cd8e42a06341aca088dd29fbf01441cb8d529a330fe453e4c59807631642f283e31116288c12a926898b301a453e83f91bd103f6240925280cb01a407e82551a323f7c62c85db00c9405e6ce94b91b19316601d83e3111a01dc40c8d9d024e0182032c06504aa34647ef822314fa01dc34b803b1b3a049c3c18061085e56cc40a8da70f32425c2cd8efd18b216ac6cf4fdf9fba29f268cc25500ca088c53e80690076364468c8061102e203c4098a23111e221c1f185db085e19ccad98fdf1bde57946f64fdf8c4618b49a78de09fbb10bc9994d1980d204646e140fd9bd201dc6d04065807603f403285e507c6223440c8fdd04ce34627eec03b00ca17941f1888d103203f453e825500c2049c68dcf9b1bf1019607e803b04d2019468d909280cb29f4032826901fa00ec6fe867f1fba4c5c6fa8fdf00c2203c7cd8df928ae35746fd4fdf821a37127eec67f14fa019401d8277051638047ee8061102e204c5118905110e0f842408d691c06552c89f87750ef637ec9298df89fbb049407e47fba08e0ae207eca7d00d200ec6ed82672126223440c80611f3604c46f2406580763f7c33f80650bde424c0d390af1116223442e8819266a0d8c03040659fba3f7c034803b079e36446ed90931116220c446885d103201840d3951f266a01943fd80fd1b853f7e03482671bb63f7603b8d929f3716dc2354d53a5c2354a7aac0432a6a008c02890169ad310bc9d94d5d885e119a6a9cd2b03d535462848f549a570b2cad24a7d80d200ec53e8d2b1bc638e4696c5e507c6223440c82691a3134ae53e825500d200ec6a88d1d810a37a268cc12500c129f62968d191d3a29f40348de304d200ec09e8dcd021a018440b880f10ba41ac66b4d1994fa09a468c4d1b824a4df268cc277007641c268bc4f70ab129f6042852d04aa01a468b8d19041a088c53e8dda9a330a2c0348ca9195a00ec68c8ce10cfe412474e82bd004601441cb830f064e44c400a90369a330a2c34b95da9a2f01a46f68d170a5a00ec68c82552a3a176c2f78ddb0446378422583cf1d3a32a46568d1b1bde1d2c15e8671077634746f387291b85347692c8209214d346e33e95d51b85345e034803b1a2d3466042852d00d200ec98b8d1784ee0954adc8dc299c3014ca794cd7867e4cd400680fe899313248cc490d8efa0ebc1bf452d921a14b255ac0851bdd2a7603d8da6921b01a4549452d80d212466cd830d80ee378a034c0690a5a4c5c186841309222434a7290ff22321fca486d5ef00d214b498b830d09221a5c37583bf057a088c1df827305751bae71f84151c6514b63758069050e0a2c141830d082612449a1852c8fe7395c20b8e328a5b104c34b852d207643fca67892700aa4e6c206814d098a1bb431d830f25ce1b8c37783b90f7a38fc2e3874f23d2100c3f9854f0f351bae034828705160a0c18684130d2e1bac1118a9d077e44644928241156a335c2e3874b121a46fa66bc03b082a335c65f95131a39335e13b94cf1e9a534255ac05d05f20bec3a6912511b6249c02a8d16953b57bc034830d092219fc14582771c7e104c1e784151c66397446d8055081a3944311946b1bb11bae0348277061a104c01d8ab5041a2a7488c82690dd633846968d2b19ad33862f7951f28da4b02375c2ad044e0a0c209869707b633843758cd7124e544a670c69707b61b9c37b8caf0c3e17bc5f54cd7844e347254ec25515392ad618684130d2e0f6c1348a9d077e2ad254ec2770922380c33f85ef2a3e4284477869c929b1b84173430da87e0c321e5c22104e50c3666b8069061a29540a6828b264e44bc1e583bf22d609a44a682210cfe00ec8998804929b00ec33f8a9d007644cc6fe43cb99ae01a4186828b14aa44bc248803b04aa0f2c33f894d057a08848998d68929b44cc7ee43cb80d212441868cd705164c5c1ed84310d2e0f2c4a68c5c99af01a41868269051644bc52a803b19ae0efc8b58223044e346454e8cae99af01a4186828b29424c9c2488d530d261ee4367873319c64782186c03b04d20c3466b867f2266395266bc30d0922338466b822322d6397268ccd19148133861868269092201a41438cd71cba0efc7cd8d5d19c2337c034830d0922347472e4d1787aa1d348df818d0676072c0ee81df05b200cc33880950c561bc423e86950891335e1868269092200ec72e83bf153a3802186c269092201a434b803b10aa0c34a508d171a36429c74e805302a23f7466b8fdf044235a42e48935203e34a4379930321dd3f7e03484911d3a429c02982bd1fbb0efc1dc8d699ad235ac5204d1b9a2e01a418694a1262e09a443d8069294200ec42a83cf1a35345eaf78069061a528498b887b19ae088c8b580692942))))) (q (q (q (ReplayFast.packedGroup 6 0x123493e88471b5635d46f2812d07e61ad409d82d5121a453c6f4527d908e021493e5477a8f222941e891ff25ef142c6b9527d9b0235c409183f30d6a04ec16a890d1b0a453e3128b7f165a18fc17b82de921b18144868b2c9a3b0064917448dac1217a4423848d1ae235d4251850f1b0a106435a805d1a3a22944518839111e486425c914f1b0614642d1947323f24b143c492f6a29f49f46b94d1da8f254642ce8d83091e362a486d42505ce0b7c19486710dc60bdc320448d8a4a58242f48847010a128c2878de90832329c6558dab229e1232423c847121a361c6c083d104ca1e0caa588ef2a7e35ca486c8ad007202149d48de4908f34746ba8d711b0e1154132812105aa128c423890d114a26f491685db0bce4f146c2490daa32118c6c1818328e61dd4ab3954a908f128c16a812104ca00f4209841907d236142ed922d11e623d441388471cbe0704486800d1b1653eca3b4d1da29e22b401c826700c2205c511922d0bb6179c9e28d1c915b02146f545e99afe378c6da811f0bbf098c9fd881710ba585a287c42d0c0a0fa2246c2d504c600e422a83d127f6203c409888f104e453490c800b0012013483080a50bbe17a4237848d115a434c485850f097d585e87c9404ac27142c6e6560b8bb628cab04ce191bbe57f60428d7a90b3023419f87ff10b25012afdc24b2bd957e670c8d7f2be7098c0d394891b9957b619f9404abc749b447c55dd857a014c85955d58bde0104127951c90f3243443c86a2ab9f09dc92242138646084aad6c2532bc9569665088bd2519564638f82e6a3a719f422a86bb11fa23fc843889323a64a3aab1c3d104ce179cab788ef245954de425869ca793093c9e455358bb64b029e4c67f0bce4f24231551382324fee01c93faa9bb41ac44794dd2495541e90c855f0d71304e16a8c12a9c322acaa148d39082234a8add15b11795376004914c8687113c40b880f1022241440088a506861ae2483c685120e4912a5dc1c10caa06f2a48c00b2299523620c949093ab27540dc89dca383179c8e05477807a048416a80a0a80b069ca4653ed8a22045419f81a70d0a092c9f69156a7e30b540e0506182560b548308060a727093c960428780ba0a1c100534b91fa23fc442889307c600048a64cd784a6335a97ec08d255933ae020953699d333ac674830ea5eb0f6422086af280a1ab295ac78f026a4ad2941c04125064912779c44f089a3bca7b8c12b1ee14a662dd8c72a4f70efc2e081a29e9704640988f4aa4a7528ca1c86b2a3d3129c96251c184ce19f451942c98b320b22810c59b204143ee37490faa29f04940958daaa15f127c04980b8975f318462f864d175d405e03095b9067e205c407806710ba41ac07fc0ff0206003411fc43b047d3e86033916e8eef42bc12882c100ca47043bb8fa11b7a52e480f8e449f43019401d83cf203e39140988061101e204c40a888f110e425c1f0848101e637542858fa11c5e115c9a794071002188c72c867b27261b2a7d0c42328a2446472694851cb53e0e08c81311f413c1e08c81251f051ddea728da28d4f14641c644358442086c18742c1886a0b043bb927b0d4e1ddc9a582c1086a090402f8dbb00ee0f3c7838e431bd2472c244910711062224725909708b6142497e489d8b5611aa051d1cb1112425c3ce8489221e0234ac8813d27e2028a3bbc6a705825374a5b46a7858236821a0c26b29c10b0621a925305820d0403b86a71fba57bca5d46a7a4a60b0421a834100ee0904a7092f48683453c7ee90168583494c21a803b23d2541ca898db5253257e403b8de3198e36d4160803b0256018440b880f102616ec424885d10ee223c44383e307c21c34240848529521dd4a9a826b0d4e578c90185e305aa069c71e837d037a51dc1a08e27113a1ddc9a75535a112538471e91752bc5544e6cd9507807601ec6c695072533176c1f192991119541e03d90171b1a2a4c01d812b00c2205c40985bb10ee221c1f0848129521dd43c8950704d6364c16a837d067e363aa83cd8d29c2364c17382d5178953ce3c785c1295147a692984350482453ca7091e8a29f09048a794e18446181ca7093b0a9cb01dc6f54f7182623dc22e7c07b00ee3ef221ac4350b9e5394a1f94b6a9cb10d478385cea9bb16ec2358f06a96f01dc6f451dda0a219c221ac3f90869432e9018dd6886b173c18691dd2696173c128803b086a38d486585db2ac5432e71a803b21961acc1358df70262018440b885d240638f4a58c68b0d5551deaf382ad1515432e71a947701e6120401d87752962432c0988061101e223c9a284b9262638fc64c8e370b5e13fc280866d2bf552c60798427282644a471b8c991c7d51de01d95cf07c1504e2139450a457530c72085911c9147762e791dd061b01ec18651dda3ba4d2a259c4b30aae1e24915443580f6173a219c433086a3f029e1c1a72911173e2e78da0a0fb146409994768b9f09442e78fdd085e35749d98d9d1b3e32646d345cfa786173c6cd4c9980761a2609894db2909173e128934b28260b0401d83cf193236740988061101e204c835888f110e0f8c1f094b7296236642258d8f0a1620042e7868927d20024047907ca96f109c9a594131b3a03cc24094511b3e52c6128803b026201844089497914a12eaa42c77f1df951462d79450a82747749e1ca931b35) (q (ReplayFast.packedGroup 6 0x38da0d2c0a1034a33ac44f8bdb2bfa227c1f98431010a35dc6c291d7008218942f5928b1116220c2c48803111e196490c84a70e6e56825edc0a119d60694042804307e610c435a8d7b1b0a18945ed824125fe317a5edcd850c4a0fcc35a88551b0e09ac97f8bda90ab21541fd80012a4a23ba675c1a507e6450c02e86b507e602840d28ceb21fe47b4042932b849635da8f6c1a5010a017435a83f30142069467590ff08aa35dc8f68d8b0b3a118c45290872bda35ca8f6c0a1191e06946758c9325d247a4891c603265543fe021822304d6467430392e12762316422084430d1a07a48f695cb240206b424f847f0c82448a675cceb010a361a675c3f321fe450c675940500ca099c6f95405849e35da675c0851af633ac6bb53f1882a01928a1c085218d43fe042867d08aa0f446498c8f1ae6043c19f91011b064a941118043094e43fc953914305b2545c7db50ffa54a00840298fb724b2534c18741a581420fcc35a8d7f0ebe386402181a521fe10c471c93bf80ca189471d889b84d6226c97fc23327e6186c0f441a58086088c97f8e3b04d6181c0f48251034a373297fc03b00ca104c253867d04460f44092826900c2205c4078a232ade57942838e3f0b7256cc95ec5db25fe1a82874c05d21d14ad602284ab085a0fba948c6132369496e05091dd885a29128e9c2230c1a56ca8d9c77f0a7923ae47588a8a31b4a948c650e98a32168c54a90e8a31b010ca6f81e9221a47b40d6828724b543a628c84a72aae51cc3c890e8a287088c8a390a705b203d43a882af0675440628891b3192941ee9a89496924b00f40d393f091db16643c1918d08c5227e20a84191c3d21660d388588ebf57e46fb41bd87e64402050c1bd014235fa178c32b2af102860de80a107e60bc46f1875f1c3210c487f8065103638ea44dc25117b5206e13587d984a22f723afcdb5023e1d7c71a92c3090a149c71d475f8bba1d7c71d47a58a4e39ca3afc037023e507c2f0c3d1101e584cab745dd808e331466492be890b011c8a142f1837a02841f986b505e2378c6da811f090a38ec245c48b0a4f176c8a0448b80ca104c01d82232b6638fc1349600890b088c13586072762079c356871f12720b8c34682b7065a4772238c26903850bc605081bd1c320d0471d827d1bc636d408f8037283e205c51182550c1a088c71a881b1c7e10b4ad941bd88aa0fcc0de83db082a121429384311aea35c46468c911b0a00fc31284711b0e19f42f2937f11da222c441888714462414401888f114e583435c86bb0cb2522ca8c87c1071e1d5c3d281f3064601341784471882a36142f08d810c4a324464683f30d6a11c4a3c95210ebd11c63428625007e105422a83d1114a22ac451888523fe241444783e107c611c435c948b2432122c2ee875b0aca41ea3afcc8f192616749748d8a8bc31664aa491ca8a4f12140de8415014211541118c931aea35c4647803f0682361c29385db2a3a0f8c1208887114e118ca8c859d1b06362c952892505720a0c8594527807e32446468223082a11541e8875f114a22ac45189bd110a4a4448283e107c611c424585e10a4e188caaa95ad1b151d7e6478c9308aa118ca8c859d1b06362c95295550c46094c8e982772bba429a293c88f0cfa11541e89528890b06f41ed80a107e612142188085082a01941f986b51bd637a431285271bd2189420a83f30d6a5482293c26b04a22f6c119863f0c72186c17b86e3018112160de84150142021403283411bd506f605081bd0a4e1d7c6bd8d711b0a10642428d87083235c43ec94792a3216242cc8d831b02146409a8ac08fb319f4312845507a2229445588a31072241444786b924321e7c25c956d0a0e15946c1857f0b0e168c09e8d81232a35ca242cc8f192609ac30991c50902128c8d78d810d62048c2cc84848ebf149c0de80a11af6011c306875f08260fb23afcd7b0682361c6b8860d008e088c216827d07de56cc6c084811b16048c2cc94930ef64af2293c1bd1ae91236548804707e2176c300869b20224bfa0dec0850142377c6d5848d1bd606f46f485271bca2a4420c8ca9195a1154251938f0bb6180480882690cfa28cc9168109144653842a94527883219f422a83d104d204b401b916914c2203c4088801114a149a0dec67d1b560954111803704fa379465b8def0e9606f2246c047195232b495f4485a8f21dd495e427d8c1a4f120dec60d085a19e2050d3bf091a0f6cafc848d29f652a40de827d082a01046c38d711b0a17bc67590932346189494588ed036a2224004817b02fe1e74050427d882a01046c2928b0b3a16642c98d8b1b024ad46c141bda95253ec2468415037a57546c341bd8496190c20a804108aa0f4414e8d71191a3244ab08d8b0b3a4f6c23188a511562114843888511a24914a0283e107c6069c8ff827d0ebe122c24285e3113e0b541d7833f113606f43d089b30fb155866478d711926559c97485db2ac1559e6b88d810b32565c6b954a9a9f635d2974c5b90f1e52a497486aaa9f702142469475a4d24f0c6e1448d891a4efe6fb8ddb010a35da93ec5db277d453e28791af233523c6a4988f11035243625185b90f1e4b14a5488798a3651d2423c78f0d6517a609082d504ca1df443c40d1a02216e43a585510a0a13f43c380d10df603e491782f5066246fa246d6090bd2) (ReplayFast.packedGroup 6 0x1b2a2f0cb4906ba2cc22c9c03b04a20184a44880f001a41ac9f4452784a23daa0ded2110f221aca08fc603240103d6111826b0c0e4ec40f386790f22509a007c00f0a4e013e000838e801f149c0278055001e047c2c984951b0a35ec1e7841b01ea36042cc8d73037a51e207acc8f00aa533c35a84c70b46129c20893a7254e03d448785008b270214293411f801e149c02786b5010a047c33e8d7b1b0636141e7841b2a32228c87e8d72801f0154293844f009e19f42c98421148a103431180851b0235cc2858927262e04f413b8cb3255e23f400793d08b27015493f8527010a360c2c9844f0cfa35ec1e78d83084e4e6c25c91fb1ae5149e0008e27009e149c6bf411f808a01541ea805d0956107c1f7811f0819149e02a85e10a4e125470c452780aa49fc29345e19c6e178430591491c69182e13481250cfa4f3c45e88c7289a206400380608bc338dc13481250cfa386401d8061101e17846e645e991de22f434e853b0bb612041f745e1a0d643f4007924a8acb51344074527a076019208fd3f5237a4294019830326b228f2068c2692bc9013e000811f071e013c02a849501a111ce210945881a3047c027847300aa107c2068623089e02146c1859301a236042849317281a09dcad488ce81a3107c9cd84cb00aa1034a6786970d6a128c1f583e91aee176c2e880d1237a186417b871501f214142dc852681a3176c64786b501a2149e2f48d8a823f36d42b2804f000235fc7138055092a00047138211102a425c71c811f238237dc71b85dd1c6a52ac240841f0a4e287a2eec04724ed145e28b85548aef175431d4565809e00046da8d7f1c4e01541088815212e159471a93cf092a38da2b2cdb50002389c08f842128b237dc1338db50cfa582c9e2451789aa155a25fc7230df5034621693c5094617e4304912100320342245d0270b1e40ba050c74d0675013e00080a1009e57f42458d711b76106c032448b871e00fc227867d00aa02146c2841b26fe222c4438905114e4c5ca8c82771b06556435d404f8142000402795fc88e702146b8404f809e0e3e0428d7c809f113c33e8055010a013c98b8277071e22ac48290eb0d750e3ea8c94611b05013e6478055299e0f3c227867d0d6a104c9cd840d0972188ca308d830b26249c98b813d04ee1aec47e890126a2421c4668d812a3e15c46bb87a1009e362a050c0a11b6a35fc70c8e39023e17948a040a1814219f46da8d7f1c3237dc08f82670bde28ca050cd7f01423862108c11f006e507a050cdb5023e122a027c055081a18ac318939b28c2132c2628223216656cc3a585b90c161fdc8df87a90df500062bb81a50bba37a43128d7501420fcc35a80011bb649a40278de5026246d49f9813716fd013e6f18de90832329c6548cab195a115429284b1209a176c0278deb0bfa183c87490111bce4b146f78fe5114a228c408888f27f6486408484b90965013e20c862508aa19f4ab1922d11de23cc47c888f1176232440c914d243232cc35c948d2a26013c02684730aca0e3c3ad82110a2d00066f18de90832189425f8de500024a446f5400188aa09a49d487830002552c4d183fe897f378c6f484190c4a329c655845507a2413496185db1bd619f42f088ef11e6223c45d935f1192453490c8cb30d7211cc2b2948d0cb2013c026838f097e0c8c45b4577834a378c2ee8d7501420fcc6ef84310aee37ac01d8de9083218941f986b50ebe376c94591d70bd616244458883111a200c44788190cb248649fd8737097213f409884a71bc91d7e021889a8bbb028495581a51aea377c2ee94751bb517760d28d751bbe00ec2ee8deb195232b405083d107e61ad402e804304d643fc111860703d209446f280311ed646346f345dd834a35d46f180a107e615dc6ef92b50c1a376c01c93a923ba37922bbc57700c906f6a9f88a2834b02840d281bd096b104c91d41bd834a02840de84b5010a17722f0d04d0bb609a491645dd99d636142ee85e11b0e4b0c99545e19b0a094c2eed04d0bb618946478c930bba361c2fe860f21d240446c191e90b26362c2f088ab28f11786482938c8bbb189422a867d245a23bc44788bb229a495435d44b5810a11548ee804507a201746498c8f1b0216642ee8d870c0a0fc424084a1096a1a1490986ab0eea4b942efc50723f1177622a91dd11da36020dec1a5014235fc0de8e390ebe38d409385e11c7617742ef45e184d21784093845500c20004b0988988ebf38e46618cc5198e149482685db0ebe37dc01c88711c7643a471b812504c6018440794dd1b9921c601c862508aa0f4433e82670d3a23bc47988f9111e22ecab788c91032453490c86b90d76196432d8061009e0134239838f0eb61594191810d0a2f21c428b475fa09a176c3098e3b024a09a433e869d11de23e44478819229a000403041bd9afe069405081bd1c6a049c3af85df8bbe37da3afc60d256906f692d81a597b6069444f81bc834b06943af808519d736042cc94768ebf0fcc5ed843101421ad46bf875f1c3238e402193be97b70fcc5ed90c7010a0fcc5ed90c7034a386401d82511c6a049c03088191c6a11541e886852c2622825edc1a517b602140d28bdb1b0216646c0947717b523b612988ec97b702841e88d7f1992331471a875f1c32019401d8043044638ec135860703d209447b58031231a))) (q (ReplayFast.packedGroup 6 0xacc355914701e6056c4ae8a2d13ba0d7c4c0495d87a6190c7888ea112ba019c4b455db9766081c22086ab2bb5413e32989ce97672ecc8278c768a6f0cac16583d5246207f229ac5370a6a29eab05c20903f93f5ea738e1e9a0b1ddc70f4d039b0a173e2e78da096d3084c37f8b688ebf408c776901b0ebe401232ac6490caa317a5b4cfd70e712d966768d03001e341256ec2690f062c3a56dcadb15ba2d942b48b7295bb158c2b08b6895b72b7456d855f15cd5826029806eac03014c1418074a6e300dc9d44e63ac02398c0439370ac033ae47f3807b1e3557f60298074a833097ca0c55f98f0604bc2448b62abdb2c1c58785311609577619580f8a8d34934a5141fd816251a20fcc1fd03f1575625c88d2ab6f1a4c2244efd8ef63bf2910c59125910e3626390b1071a055491055b58846119a83ec4a720f956b6345912f0516182c9b28e9d0d9a416c3555221a44248c4acfd2e72b3d56a61df88d4ab4f07445f141f983f200ca3b4c7690f69568633f93eaab2f0f3c650429983f60a621fdc03b2bc60fea848c05d2121028e08b80a2ab0737e4721820f1c1555e62e193aca0cf4dd48338238a3271a148c9442b885611a2ab7d4571105417613f905c9f0f0cfc7c84c41867e3e1a608cc1106a2310237ac6f50dde148aab3cf6d11e9558e2098468aac30104b0a5413a16e11aa9c9c6e10dde187a920c35118692ece9208bb30c8a2ed2920c6530c9a31d283bc65320ed3c3618182f5045e0af21becf0d1efe298c033942d10e60df2332c66502dd175e84b885a8363080c2eb81b0a0ef06e46fe484ba726212c83b4f0387a64a8c92044ad898e03cc2d79557084e49fca0991850a0612b431587510df648c42908f02aab31a2c8fc55498d9a1b24103863caa773f04450547f862a1412a21c3970785234e8ca88d328fd4d7e2148466a5371294a394c0387a64a6c9284bfd851e01d25f2d16f225608e25f1c32928712e4e196944292fb0b2c194830e8edb0e8c3b6437192fa0d641b98371167d25f64be8b2506ee300a4bec36106be2cba4bdc37306c22ff24adc97b12b615844be4b9197222f8c5c9856917d12e465f28b910abe2e525f2c5610ac62f929acc35306da0d946014c85a6be32149ac8c4aaa530f4c2fe9200a3cf171c8f3535f8f3e4d7a3adc0470eb5215620b8854834b05940d252f587a64bd2670c21d19c154961e895b6aa43021cada551d810e569a0cec4a703393f360c3953a8b3316647e655118f523312a68d4cf29a147fe1e891fea82f090ca0b54978bfe525a8a1c7112285291e0aa8a46aa1709ac9d84d59998e35628aac45922a9039e06280e687cf0f4c1f3515388b2454a9f0c45927c1226622a8898a9f71da42244f179e2e50cc74e54e188520faaa6ec4170eed466620f80f3095651422c3c4e10b0d21ae435934ea2f7188c25c87ab22f64662a5ad12f264e34a28f3c3bd23cd4d5e1e8956e8bef108c9ab411f8bee047aa54c3e3118614f2a4bc1af291b18cc87454898d264942a3bc4272b851fee82480510516538c3fd51f7a09201548fb52eda09244bc97654758bb64f12467ca59002a233aa30c4890a81505636489712239504620993b2a80b220c447948aa473011491c53f5808a4eba9f4c42508c94f4626a8408814700fc051509b825a426c8b453bf82624fea82ed40720ba4e9e312867d08aa1aea9c2c395074206829bfd35919094d7e642935f26b31f249ac535f8f8231229acc7cf19114cae158832f2aed42ae4ed90aaa47310a491c528b88524d0a2bbc0590aed1b0e36182070aed486e3c7921aa4e7528c3555269a18a04cc675943b2a2148162409204a4b70a2c8b55255896241f2925c01500b246f41f6521d8cfa542a8fdc49523db005493b51618b6a45828f4c2030bae18f28dfc2432b0546360cb9399078e0e5415c5143862e02741614fd184ba098c7e850ff860e0bf49084bc197122e143e38b6c977f2efc5e090ff164a0d4c59350ff86ca0d6459850eba1d62caa067c0cd019e01ba875c35906e22cda874c68d0bb140ee26c84ef081540be1e9930ca04f429c1d0806e8ae715cc2244b9d8f1e4c4223dcc57173a158c63240d588f6035404a4fc19082217c7e04fa187261dca7b5c8ef000a428499a4659808e088c32c4f4d80f6325a663cc8f00f6325c6478087196a331c65d8c8f00761ea47b58caf049a069c7a68ca302320cfca898277101e5284668851127953dae6478cd9198e1ea422f82cb196609ac9c28f6b0862236c487892719a2010c09e8ca3193a09447bd4f6b81ae1bb466f82f306020bf417f88051a9a548c65f4d4d80aa1032675c13301e64872663cc8f198e1ea416582d1010e01ec66c8cb5192e32749c38045199a0944098875b195e4fec4078ca320d65042663cc8f00f6325c12880370f52328c7a6833f04ee4e24a50851119a1330e8358fa128590a0616582d1050132ce13582230c0e079a655c4270c5a19da653c20f29692f6e16782cb008607aa4d1c44f1a99243e02e82cf05a20f54a0a48ed8d164c32467c60508420fb2464c63d0da1231e30286aa91770b3416588b79422227e1a88a3091371aa430f487186d20d5c600480386ba4cd23d4cca9010a323a1a2c34526691d7e20a87768eb709ac16782cb0c2607b232cc2cf059649ca30cc92f116a1302305c28b0d16) (q (ReplayFast.packedGroup 6 0xb2c1be8251096610d469582b92c02077c50f8d04896735ac6b08d671aae23c46b2437d98f23a42143c32b109a173c259828708f6139c27c837c88f7088c33c867703be3f1a1bec9470656213405989f325de15641118d1926660b8c29280b1012e0b4c16584fd0e9651249cc879506060e641ca86ef0a3a42a481b857f1d3a09040ef86730c820df456c8b511eba05ec549847b1d452d4662a8c4f1736314c62d870d247d2b6656c8f5d15262fe4614833f1d052b662308f5c86fb1dd41d38adb06fe397c47a837d16da11845f58ee120560344816437d95b22d440ba837c9f0f4e6c681428793e6173c195933305c6291405380b102b63e1c7eb83d51a06533c98b8055050d3e1e4a48b54827f3e447d98f2b1f0e04fa7e3cc7f057112ce19582e30b9e029c4f9884d01660b2c13584b30d664bcc3c785532732138423f90fe896717fc7e39399060e40448ed84e109653f1eaa8878f0b723ec639787310fdd3dfe30386788b9f173c9b79399072a0cac42695b31efe19e40ef82b896d33ec41b08b3d16222da45764fb195d22bec5868b6983e62da256ec79915ba2e1c768c77f0efa401a56ec7992012403456e8ed09eff27cc2e7939906560b8c1cc839526de30bca2480a70162213405984e709f22b6c2c28f7f04d60ae27bfc799072a0e6418382cb1efe518c3664f81969a2d642988b509eff44847208f811efe3ec47e585931d453e06728877f0b362dc20d8c1b11f0204747e355b3a732251c4f9815b185e2cec19f8dd29f3f3e04752833f1f3d4dbe9cc8947065627cc426815b01660acc0ec8223271e30bc8028b7716aa494e1ee8b5e8b9f0cac426815b05960ed42e7822324a610d22e7c3b50656056c2e78d1924a70c2c40245cf859642cc2e78b13850633722e7c32b05c6029c4f981611d42213405882cb216645c40ad80b324a6077c1578a1f2b664ecc7eb8b1315b2173c0338e6aa4a745c40d682b903d231fc102946907a625d423495bd1fad42f619f813f827e2b5a802cecd1f0e3e7e1288afe96ff3e4408e9004836304a40878f9e82b702cc19582cb0c8606c40ad872f0e320c5427d84f905c627cc1da83bf21661fa42ac8435217a3a845aa898715ea27743278b7ea17b3a844c24b0396b22ccc1b08b0298fb0b8c49c87230d652ebe63e8baf0c96195c5da4f4b970a4dbc57a4407841218f420384fc954f1cc41cc8d2a92bb064407c415b82b625740d88aa70572077c5d981cb03ba2a8c9b08f4b154a0c0c85e4f4b8e6606c432182cb1a5642cc1cb83b3080a2654619c0a72b5e07f41ea863c880b10145f6ce9d00b52a9e553895d128e0abc63f8bb30e4627cc619864d18622fb41af8b7e98672bd45d5835f17512a9e4ae8aa718fe2ecc39189f3186531fe1ca8733040e34aa619caa7055e251c5f78b8506be30ca63ecbaf18fe193c5db4aa792ba3d2c55382b8985f0ecc7504aa792ba056c0d8864306560b2c0e581df15462a9c5bc936117661ccc61789dd03fa101431e863f0d2240da617c15b128e30bc49c836318f93d2e1958191185b02bc07c4beba75a38fa4aec94703620cac5f580f9015e0764159815b12b92fae0d881d90566056c4a3819112bb2fac616835f16ed056e0d8832b12ba086c0ad83b312fa194636f823381e60b8a0adc95d0566251c15881b10436176c059832b01f202bc9c78233262e194427b84e50846494c4be873102b63d2a929c423262e0e5c1cc8f4b8b0a3d2c5708adb16da2cec0ba8a629e973d745498d7517f305ec0b48b9e8ca32fe43288bdd184e0d7c5aa4bf997de30cc11a8bf897031b3422191f5158908ce19582b10c860b2c73882d720b208cc0b783990d221b3216bc2d71702317a738c4f7131b11ac218495d9ce225742ed81b11e96072c1578bb30e66413c4c681fd13ba1014695805b072e3a72827d04f156526364c695dc9e9726340d88f4b008657727a5c1b10bb607a40d6898d1e964e6418390a89d273a4c0878ea69e97176c16590b30e662eca738c5db26c120b67a5882d1ce2047473d4f4b82563d2a85ec1b10656072c0ee8bb30e6634ac10489dd138a00ca788caed15f20d8457449c585c61b9404a498d8362176c5d983b30e6634ac10382b903ba4d84059938f032e2574321832b08d603cc78882e30dca1b8c31c809522e125762ed81b10c8602cc1958017005211140c9895d03d24e3c135936117661ccc4e282e312721b842ab8ea1032e0ecc1df846b131a34ac78887b7116257847774f118c6e10c24e2c7330326111c22281b10c8602cc19582cb05ba03cc75085530aae1fac9cc879506061bbc81b863a83630caca5194252c262ecc059943b0362502c05784450aae0caca5191671546017432182b10566494c78890bd01e60174750815b138942f632190bcac2702cca1d81b1281602bc22285570656528c5518447109a1b8ca1286430596582c15890592062412ab05c0af12ba576e0798ea092bb2624329895e836325740d84c7598ba31d463bc64b18ed2e063288c7e83630cac321822f28160cac42686e3284a528c3218bb30c7a0f549b08405036207f24aec32b109a1b7ca0580af014e02c4a1d94252946251c05982cb12ba07e44ee8bb296832e043248af696132cdc59e87c7168128b65bd8b3906c22c224eec2032c1525761818025087e11042ab95db0562) (ReplayFast.packedGroup 6 0x80c29b863880b7072c09f943b284a064c27b87ef09ca0cac42686df059642cc1da86e1294603e42e7805b02b60a7405990472aaa18bc3de89b913ba11044c0898b0dfa258435581b704e625920e5c0f9027e50942e7805b0326512427b84e501e64e641cc8bc115b6161472841c7970e1f045c441618f9a2e1a09fc1b30b9e016c0c9815b053a02cc33984f708d604fc1ea83d30dfa088c218413f8396512407c80f3014e05840c984f708d6017409f84e501660cac165853503fa51a40e381ad22ce42cc9708430839704fc07c80f30326139427b86730e6e06cc05385cf00b6104c0ad829d128e02cc16582050dfa077421782870bc607f40e581ad04262a9c56d858504a23a3c67e833f21662c2477a4287855e31fc338924d00ba258c12882ea83bb03e409f80b3053a056c02d85cf036619cc4a38193082603cc10286fd09ca13dc1438395055e03e405380b10b9e016c0ad832b03ba0e54185820112b626e4725428781660a740ad805b0b9e06cc33989470326104c07c80f3027e081437e84e509ee1cdc2f181fd039606b41098aa715b616141288ef0840b0ac415981d9044601d48b38f9f040a401209fc0f901e6173c02d81930826056c4a380b3027e0acc0ec822322ce3e7c8028e7100aa0584102c2c1050d04fe0128023003e03e4079819309ca13dc3398737016202cc1029167221a04fca24839702c214d4029846b1aa610c209fc0f90166459c07985cf00b6064c209815b128e1cb45538053041219c409f82c1050e3a92396c2af004a007c27284f715b6161472584270ce227745f6420581f203cc0c984e509ee02c42e7805b06564a4c396820521522a9c4a4806d02c12526ac48adb19a51cb6195929305711bf64b089790dfa1c0c63f93a303ea260a109cae9160a084c57d46fd92d2258410989788ce7173c02d819309f62e12313c8370c4d03e62e7805b02b60a744a3832b0596502c171893903661b7c37e871901f20ecc973843503e219cc39688f197162c341b08b3c8e5b4e8c788467383660a741578b8515ea12cc58e45e392ee26244af821312cd173e0c894368a6b0b2ca6780550b9e104202dc05b02b625240cb847b81e60bc608482f1105906c609281191ef1016e33981930656178c39194a30cd2181c3068535060e1ba4398847b00b61e6c3f7939903621cb40348f828e5b04c46a041b186160c1c67d811d19d1016e19586730bc6528c39182e30a6a11ec374830b014e183430381b10212064c20980b30ab24bbc3ca936b077e17ec926842f084e016c5b28f0700ca049469145fb887e154a29ac32b0ce6178c39182e3294617ec0e785350362042405982cb0e5a404415c83951a5608140fe90e70aa6155c3c3918c8ebf3c1c749472d865619cc2f187232bb60b8a339c109032602cc19582cb04462f8c42684f70dbe156461790468bc7064c2f184fb0ce1178e7e385358212178c0cb853501e60bc229ac5350bc73a842f18109032602cc68b45e382120caca1c81cb08f609ac0ef89390e3e0acc0d8815b01660b2c4a48ea125c2154c977843f0eca40443ca85d90b9f2774859447b89ee064a0d8c19309ee111405981090b9d064e0d88193130a06c40c9844502b602cc195847b088a173e2a98ea10a6b03cc416447b832e3a844a48557287213e423d44b383e64e8a109c1f304260c8c38193a089232a4c248437d80023782175cd6f1afe01fc6ba42879cd642f474841dd954e34ac39a95891ac634041288b908363056c4a380b3050e1bf438f87190e460774a058097015e06c42928559032e0df45c28b5516be2ddc5c383dd05d6297448c87390f7e1f049cc83991711101e5828b3506c22d8a1bec559032e252433c82b306fa0ddc1b18bcc86fb2fc41af8c3483630774a0580f306fa0774a0580af01620a1c39187190e3e056c4a380b30596101c1da90a303620a1c391871901660b2c4a3815b0dbe1c7c0ee940b016202bc1be8407076a428c859846d07de2d547eb8537040611b45aa8fd71a9a340a203d399080e0acc33c9399073230bc5e08e56880f0fbc359840686fb0a1c39180b303ba502c05883ef015e1c6438f86df128e0b2c1be86790566411c35983b5080f30bc56e8a2d24a62c0a1bec1dd02b60a1c39180b3281602c41f78e1f03ba056c6fe82870e46502c38c871f0dfa065c059894702b602bc75084e1032e0df49cc87bf0fca4ecc2038b4f16b62d5c5a98b4d16662d64396846f0eae1ce42f182c52a81101e7c394e686fb0e641da8e57170e0df49298b7686fb2d6c3e08b5683bb0a1c19582dd0ce60a1c16e86e5012a0b2c19580b3128e056c14386df0e3e1c6439182dd11e211ec07c818b076634acb008435077e257450f86e106fa101c0ee82af0d6612cc5e08ad9200912ce5bf8d8500d23dc20eec1ad08da0ae40ee826b22e200cc259875f12ea14d4539440788da1edc14282b903ba09ac2e7437d85960cac4a382870dbe1c8c16e871f0e322574059815b11e211ec07c818b076634ac21a83bf08da1b8c00a8205080e443413585cf06f92b667ba90412bf240f2478c32b12ba0bc4339c19701f10a1e19582e301e60a1a2e7c2cb0e622a9c21a91712c0212cc15c81df143e34143af8e91023a3e021bec47b0d9e0df42598d2b1ad6358468f811d178112ce10d917105723f5c0ef83ee86fb)))) (q (q (ReplayFast.packedGroup 6 0xb960808ee4853f021c6c5413f827e34840438d26850f3f5ca739382847702247634233828e382a109c18b00dd07e6a8e95211c11075e6f280771b39056e69f808719e9051e6f280831b0104fe04180851a6d03a6222843f006502ce6768cf1011233e2058c30b29a9029e73d8f67010e3d7a02dc32b0166251c02d80b106060f040cb818b032203a40fd81ff2bfa051c079940b05c60b9410e81d10e32056c51680a718fa57b44ad813f080e23c429886451705029e02d832b01620c0c1e081970316064407481fb2bfa051c07982e5281607440eb815b01661564053823303f21ac410941f9888e11040fc423392c625940fc421384a23afc12f8d8682b702cc2ac8650828f02c4195805b0606056c1e040e981d2016c19580b106060f04079805b065602c418183c1032e0bc2074c32b00b602c418183c1032202cc5af832b00b602c418183c10322065c1098775028e03a41e187bf031605943848b6d04662e142988739124223642d0846115c22d542b084e516cd08ce3ba87090f7e05942988b850e72235c2cf4213828e03a4195805b01620c0c1e081910316065c1e1894701662e1c3ef8b5f170a2cec5708b6d17121c0c2b1892a828f0cac02d80b10606051c1e040e98656016c0588303078203a40a3c719046503a6074832b00b602c418183c10322062c0cb80b3028631fcafe814702b703cc49c41478ebe156414f815b15e903a6195805b01620c0c1e08723046502c602d894701660cac1658aa7050e084c183847b014e173c074864301621c64a1283150fd213ec0a3929313062c2a0a3c643046208ec0a385d5035e0304355827084772ddc32a8af4816303a402d823b0161056e3298b7b16362b7c5ae853100ce056a14fcb6117162c7c4ae8af70a62056e1518f208287050c5a08b788287050c578864515e5050e326865316e902c607485cf014e11ec1098307050e02cc19580b10e46050ca5140b188f6173c07493611e96190c1098397050e016c19580b105c61b8c31e8a3d09ee4eb477240b181622a9c02d84f70fde25d2058c0b3050e084c183847b014e173c074871f065650e449c805b028608ec9b08f4b0c860e5c55382cb02b603cc0a383c7035e1e3c058960b154502c60588405186508ee32190b482b702cc1438213060e11ec05385cf01d21c7c19594391272016c0a180b10c862a9c1658f4b21b6051c11d95ae828f18ec5c0863c8287190c55382cb03b23d2c54485d1170218ea074c05b01d2050c2e7847b04260e5c1438aa7028e056c14f42c59aea5484a8e8faa853f3a74772415b88da13946b4815a828f016c07489751271050e0cb80f98fd60f1a074c5cf08f6084c1cb8aa7128e02cc195829f2526050c0a380e916722b7c5be8b5d16f22dac2b18709125503a60a381430b9e11ec1098397154e251c059838101d22c24162896701f22dba1c0c7010e1a2d82074c05b154e050c0a380e90fde0f1a074c0b3128e016c553821307020e5c23d85cf053e050c143832b252603a41db80f31c2a502c0e882a315e90b165c7895f16e224ac5c5414782860cac2e7847b04260e5c553805b0e320b8c259897481d32c5456a8b1116462c8458d8b190e1a158c3e19431125624bc58f88b501d2139c58b414386560a7c94985cf08f6084c1cb8381050e2a9c02d89470166065c1e387bf0fda2e1c0a18b1515aa2c8c58f8b1b0e1a2034575873b122e26c4a18856909c22c5a0a1c32b25262ddc1c08b870e0e2e1459d8ae11712050c4068af482870b1439381f306461cec48b89b1141250c498a8143028e09ec7bb429f8b9e11ec143805b128e0a7c2ed896912ee1acc4c48b0b0d3209447614989967e08d45874977928e0a1c23d85cf12d20a844bb492b8f8e24aa4c1cb8706c22cea4bbc47b0b9e2c2a4bac0f3078d0a7e2e7847b128e0cac516872305c603cc19594a303b211ec2e78213072e2a9c02d83c7053e1fb4259c74b09ce056e2c2815a853f016c1e381b30166251c23d85cf080e0a1c3848969053e2e2c57c84b3161d0a7e3df8b6916160d8414f8aec92d32c44590836115f51c263818709171512ce14f84b292cf1f343e18b8c92bf2dc45728563171d04fe59b813f16e125765718067163d256e1288ef704be3b024a4c94912b601f40408fbc92b73ce40448f0e92933eb4791807f1fe524ae39c892b28551d7e5b78b6b0ca62bba37ec46b1dc90b5e16b8c7488f711ec02d8197078e1fac1438aa701660cac0848ea126fa1b3437e91cf0e5b4a4c357447b82120a1c553805b016611ec1e38ea10ab24bbc3c786cd0dfb09c43af82530e5a252437e8e85024a3dda4a4ce95024a3e12396c253021e046474c8ea90dfb09ec5de4673888a154a328c6511c16360403c8d9c8ca304c40978d708bc7373c08c8d808a6f36740408e348a6b04c408e8e8484270cac02d8212850f016c195839504270f043288d2a840b01bc14841cb84a256e20c9c18b072e057a0adcadb1c95029e19580a7138904fe1b08b0681f31f045b9405b865604fc42686df0596072c85983b50dc203e405994a322ce50eca12819309ee13943f7805b02b61ef40ee94130861077602c955c82b703e4195813f109a1b7c37181cb076a0b2c859805b287650940c984f70fde1eac27289b902b602cca51916703ba14dc4c641dd804611ac208843082b7) (q (ReplayFast.packedGroup 6 0x124e32f93f288df1c0c39f40e588de0394457849295c70ac45714b5582ea019c7854b53889e53d25a8c32f05660f0a5a7c19120e92d369188410968319fc9644a39804e005c05b4a1994721cfa4c0d24300e925864b0896d03722602085c951162a3a6c0858e8681c74c7c50c80e2967b0c9c1e140eb81d6016a59dc733040e0c3a59cc6c9040e1b3259bc6130d592cd661d8c6306ae309a591d1e90c7a0f6401948d5861e10d4861820303c913263d588d50b5a43d436783b50776110c31784c9061d1b5634586c8832703340c945f58f1e09ac97486af29ae18449098497258917ce2f986d50be92c861ae8afc963f1a2c9b590e72022424258cc445212101c60388dcd163e407c58c495d83f625724c8d04d21762a444c84b1f824a370a58ec0831b8d2c6e28e93310aad01c603880851b8501c60388b198262373a45ac0f3095622d2038cca519462c546d4807b010e363c0388dc6962f31bc63887cf187d2c5604b94cc96231cd4399840890f321e4a534b0da28a4f12585c51b0a3a45141f484af16150e362dd851907192c2e22190110c561764011840c9613404424e8ac523f10cae1958c2c960b34b480890af23ca155a222c51b088a047a581d2a32ab12bee193832f03d52be633f824f0d392bde3c2878b21cd21b6284877b10d9240e38f82e28f3b023428584892396220c444906b0f3a425c8ac473d86060bd411846d98d5e1ab43ba85db29511b5e0fb86b712051b4e057940a8c331b6448b873d0da61b5c30c87a28db326c486987a30db21302579c50908b24b92578d49723e21bea577c41b22652bb624483cf0a7622f44608801110e19ec8d8916295d7142489b4a7f8ef629fc77e4ae9958a1c6c76d4ae58fc61eda571c32f03f608a2570c1f91af12b7e2408a8e95bb3424a678d2495b7147c2244ad988f24f8a56ad02705252aae2149138954f107c89c4aa3a04e057a549c0590c6e1032547d11508c5241e312827b120d2976232862d27a128b628491910ef6163497188f4941319fc129911a93bb1b3c36685d50c79271620b8064937311ac234828b262e56b24d1c03b0236142c99b498d8516338411190491d3a0af400a80231fbd262e85380510572538c21a498995ea0aac5a2498394324eaa4bbc7db261d259e199875292c70e6488e495d8742549a0a5d143151e052a490c5210afd23c63ef83c291af1c64a1340db81b63c92072c0c701c92016063846f013a13047f180e48ebf1da44b586ae8e4f190c35a87bf0f4225ac6328c830c96193c64389ad17751c26228844f1cdd0b4616886f7859e32ea376c3bf22c1177e355826b0c391436342845511410b3e3848cc7198a0fe43848cc7198a517c3848cc7198a32d437b82cf191e00ec2ed82f305fe0c0417e880519b20f3c31e8cbf082e1c9c1f185c50b5616dc441896319a233343058ca119bd0b3e17982ff06020bf44028709198e331466c8cb5059e0b2c2ef822f04d64ca483681ed0d661bb40218775193a143465f84170e4e16242e285b719524d3466647278e12331c2358cc48bbf1c246638cc505e60bfc18082fd100a1bdca2f863d1766177c27a846a8e1332d439388f111ae1c242098c8f266609543af48f191ae323c66a8cb500ca104c20b8963197e32d44788d4d05161bb246bc8d71969203633e845d11411d7e209803b1952333409380612766357440a8ce319a2425c6a847098e12331232cc2530cb11c2665a88d70f5119660d385ef0cfe424cab0908f11160d74ad045df8dce0bcc4ae42d1a89e1d7c17f82fd05e60c044028cb5198a331c647865905a2099c49042d1996a323c4068cc50cb2259c6638ca305a2205c42e89050bbe32fc02a93170842412420682770e1219fc311844f0d750b463d482cb05a2018408d8977270e33322efc44b07a2331c34b87a900ba1bdc379880f13064ae434a867f0bbe20024c1c80f07a2331c33f926719a125de6518113193922d621691288ebf323c3af88b512c5259e01c8cae92c7325c03b8ca8916b4a2c406cc8f1e9a33123afc643196a1bdc37986e705fe0bf417989630ebe0a2c4b3904925724c5c00a863d0c161b3c3dc83bf24b60aec11781d507da4e3c3cd84ef09d21fe23afccb50ebe513c3d486430dda356c000880c8ebf1d7c34b8cc7198a10a445a475f916a190c3af89630852104c6ac8cc5199a25dc4c18cdf197e19f41e88899259201242c592d719a1260e22589a292ef142c65148b58c861d7c2348cc50c861bb445a8c5f197e189466f49758c4a241a4b1c6f70c860bfc65a896712c618f416582d1270e513c64782cd197e33146518c9d198e25d466f8625067e30c24bad2b914aa33444b4c13d2681259ea27951092c7015420f90490dda35324afc42908d925769d9875292b7063c03749478d2e24ae6638cc49243095467748f1a62e32fa46cc5a902a62aaa46bc069191d22d620c8cbe8ebf1bb43af480d9a961d7e20f8d4c8e4f0194647470d8096512a384c90f262e011c13b951f1a5d19562f3884a8ca3549440745cf884635322d0ccb5198a021c647459f8c1e3c0a2bcc579223915a636587b6827f382c6bc812d1b5d02ce09f80b28ac32e1457a865716a905865b68161170912ce3b990e688f70f4c357861e880b07d410b438187321ee2175c49105d50bc63b5908a822f3a1c76481171ced) (ReplayFast.packedGroup 6 0x2d940218db716ca184c70d85db006a0a9c20983e3111a20640958b768a572d943038e430086181c6dd8b690c26181c3ba85db0a56387c0968489177a1424725452b8a5611ac4a34b698ede1e145b28043003a005c30986070d4a1dd42ed8cff1dda340473f8ecd27c612240978bbd0a122b6c7784b678096522a5abc44d1fc92b667b985911edd251e30982a7128e181c2188015098e2e1c20846638e663b9498b8927040e29040c7833a8303198c0c08f608edf2d9456c456189ba1042295c2a716ca005430986070bb62d9c5c385ab2a9a10c2153c1db00862d94153876f0a56158456cc01d002e1c6c99887968ac316d43f3813b02da1582295c76f00862d5c2958b69082e327456c8db296d3010c3098db08a5711a42958b650c261dd42ed8e371afe38645f68e348f5f1ebc6794b5796ae11a42958bc896af14ac3b782a716ca076c3098469128e2d5c5b48e3496af076c00a86a916ae0ae45c1d0a71dc92da65d784eb18a2122470c4aed96722a24364452b8ede0a9c02181db006a00542ff86130c0e1aa438d85db15da14ac5c14b578bfe181c533820716d22a22295c5890eea14ac03d80871b2e2d5c702452b88360f8c4448887212e229ca3c852b1b7204b4a30452b889a14ac03d80871b7e36bc8248d8c97072bb43b782a70b12010c01a86130eea360c6b88d7b0a12122420d93ba96af0ae414582bf14ce1fac4b38bae95db2d946c0876f054e16245b281db006a184c2ed8e411c36113420d83e3110e229c0428fe528f23794724807b010e391c6ce925b1c151dbe153858916ca010c30986070d521dd42ed876f15da2e2c7218e1f1b76392c226852a95db1dbc00a860716ad1dbe1538043003a005c30986070d4a1dd42ed8aed17f21dbc67f8d0117051dbe2c484671ed23ffc09684890ede458a5fccaed054e2d9430385ab20452bb6153858916ca010c30986070eea176c5768b8a95b3005c00a86a515b24e725c5ceed1cfe3b34778850909124ee48b14aed88d22fe2295c509025a2bb2153c607054e14ac5c54bf9a0463da47ff902917db04b4244850917792e2e2368e388a570a9c5b28043002a184c30386a90a562d5e6c2808500f637a496b8da08a572f547218d851c3e36ec725805f0a12162c2268aec854f010c0ed80350c261a9435487750d2e2e2c6638bed054e2d5c5b4937317aa2fe46bd8e1d010a01ec043852b1bbe365c702925b1c492fe65fc8d711b061224284858b27752fe602f807b010e2fe4284858b0db12fe67068d9f05160ae25cdc7330e5e2eba5b4c0170d4a4e749b68b6896af11943528b870d910a9e5f68b8b08be076c00a86130c0e1aa438d8b9b050e106c8588e1d0b162f9c5ab8bb1171a0a9c15f8e0497372e2c22f81e303b617fc30386a90e362f545cd93f3175e2e3461d836518192e6e5cd8a67262e0ae47724bed97162d940f181db0bfe184c30386a90e362fb45fc8d811c36106c5cd807b14ce4c5c6ce4b9b975e2e345cd4bf9a6e64fcc71495231c8d2fb634b8b8b198e11942ff86070d4a1b243998b69167218f25f5c07b1b392da600b86a516d24e743b293e297172e2c5b2846d1c692e2e5c5846d1793010c6da4b8b96ca010c00e80170c261a9438d8b8b096e11dc2244bbda67a458a5c5c46d17152e6e6068bdd06ca30ea5c5c0150c26181c3ba85db171612248b18889212e31442448287216235fc71b812d28a52e3e00a84c508152e363f489669717184c70c4b878e66007400b86a517071124998851f27c52b6656c840a970314849f14b7f871248ba5beccc71aa909e67f582791e5d2de623f93e296cb2d9400e80170d4a4ccc2248543128e151c2ff871b15b2404427ec72f09f92dde128806096e73c8c1608f2a96cb1c6c35486a50c0e184c00b801d16ca00542ff84490a8611ac56c9011296610c25b7cbef17e61f1c5f34b658f1e0b3417982fd05a20a7412283c319c6328c1d68bc888cb078c30986a50d52176c5b2846496cf1ebc65d4b65859a010c5b98697198e0bf43b0801d002e1ee4867857311da1ebc2358d3c8f5f010c1678c8f193a1ebc666446588ca078c02181db003a005c00a85ff0d4a1aa438d8b6516ce11245b7911d12c625c418183a507462ff49b282b708463b925bac0791c092dbe3c787df16e92d9e0218b788f5f091c0e1446596de1f7434b846512561ebc3b0873103c6076c2ff86070d4a1aa438d8b6696df1ebc3b0873103c6076c2ff86070d4a1aa438d87b905fa2d9e5b793e28f5f007400b85ff0d4a1c6c34b85730f5e1ecc3d5846512562d9a3d7c6a5003a005c3b087310f5e433c17e8adb27c51ebe3d787df0f1e1a9400e80170ae657445bb4b7b857e3b925bbc1e300861aa45bb4b6f80862dbc5bcc96b073e2dce3c787df16ed2dbe0218b6916de2dcc3c787ad0fbe22045bbc139177d2dd609c86db177d2dce3b0801516ce0e041d283a317fa0adc7724b6f803a005c23284490fba44745b5c3030c7a25c25b4c017002a102c23c923296cf4c3c00e801716cb1cc4178844895b31cd43b28ad896c72c0c1f64b618c3646f40f54b5f8c7a18fc2ea8b5d8f661b32417c31d105e0ec25add42501792d6630e826b0c2d2d5e5d8865718dd22861e788a092bb11548854335866a2572457c7610e261f6c3ca48098a9e289a237c7670f350c96192880908dd))) (q (ReplayFast.packedGroup 6 0xbdc19b87490c7a439c5ad86c90ec2177a5adc3d907a60f5c645861d24212a6622083f50ea61c54355499985e61b9c3a9496192c2188c22086c90db644f43658ab3146219344e782ad11c227841a98a5092c30dec14e82d108824dac19583d907a60f54556816f0c7a413c17b830316722a9445b938b06fe21dc8db8999216d22de22083d90056445c87247f38c4a2ab21bdc32b088210fc1e9837b05f60c1c397873126d6352455e8ab30f421f1c3e48d43152e294454c818f07890dee1e9837b1af50f361958aa5079a29443f98ab30f922af43b086db149622da3f9d4250e26284487387af8ece227a1e6c2b32876273c0dc8a1086f70dec220919d07a637ca1bdc3f906f61ebc13183cd07b200941ea84912092429c82889e10d524ed21e6c37b053a0b441ec844100561ebc88b8263233a509438990e70ece1fcc508889f079a1aa44b047af86f60fe4220919d06561abc3d78b5b17f2309c21f84eb026a155a613c43f026a15525adc32b17f210fc00e802f094e2d6c27c855097f30bac3e68877956e2acc3e78a508f9b009415790a68f5f0f4c0d88137130d0dfe1bf8a9686f71104195837b0d56176c131803907a6007401781a720c236c468683d31c361dfc55b437f956e1f34559437b87f20a7416883d9088200ac88b919d2182098c01c861f00c2205484b881710ee261c3ba832b07a60074017813906fe284444f837b067e3e347c787af090203cc05e437f8eea0cac1698a4b284a0dfc3b08b8b957a1f245594b79940e1f2c50d4973957a1f1455b496187a604dc4b7897318820acc4b047f387a606c230fc3d3026204647c743cd826e2592195c3d31c4a187c72d83cd1b162e2c1e68ab5065611a471f432b853a0b3c3f9844106561ab430385db0d5e362c1ec802b08263394701911704c62de23f9cd8b079a1fcc5c5cb8b1c291fce128829d059e0f543f9861f065611041ec802b19ca396c35686af0bb6445c5bcd5c91c91187e1ea861f1b162fe45bc8c0d8fe601925fccb791b16187c1ea806507f21baa5f6c839210e335a07fc33f01fd161e21f85870b052e2e0418dee86570f4c30f832b1c49187e1e68e150c3e37ba195cb8b08d20f340128bed214e01bc13b82af14a22fe4755817d02f2253c4c380cf068e0cac45b4bf9804a41242098241007601945fc812500c2397472d881704d621749228e0297f30f346f74bed971611a42098bed04820f341ec83d31b160b043bb864304d62fe46c88fa9034e475c2f5908d11062a944478b59269e1c543268ab297f300ec092807700c23c64409888723ad2fb61ea8e32977b07fc3204b8b879a38fc55acab51b152e1e39282e694d727ec1ae8a1c8e731ccc183830b0e620a44368461f853a0f341e383ab14a10f361e98e251b160f345c3943f0c3e395c1ea83d90c720f4c2188a6b1c66189472e461f97161ce470a802520922a721e6c3cd0c861ce470a8b870582362a1e6c3cd004a429c13b87391c2a01bc0a68b8705a2187c5de8bed1ada42546984bed804a429c14183d907aa41243209027228e411c3a88670977b0094853828307b20f5482486410062007411192e103d619c419691468c3f0f345c5873905a238541ec83d307aa2ef430f8bed1a0e353c9f88d6c97db00940378223214e0a0c0a69027228e0ee4a6081df17934b9c7a24bbd804a429c141806f029a409c36f87230e2a451c82383b925ce0cea1e6c7391c2a009482483d525ae01bc0a68b8705a211048ce83cd1c0601045de85db17920f8c74b8edd1dea3bec44186852a492f26020826307c6223440c8061162a37025dec025214e0a0c1ec83d52092190422086ad055a4b843388751228d0f3639c8e150882467470187391c2a00948538277209201041e68efb1f4e098cadc43cd8e72385401290a704ee50fc82483d525ae21ec037814d17160b441e68bbd1d2e341c77a81a70d0a451c28894c10482460a5dec01d005e098c68683cd0d0a49149e1885d1f464c847d2476f887e1dba5c5d43f1c7d1ce639c8d8a970f50fc1e983d50dd6389239cd43f010e38fa381c7030e711e7608a879c96f30f4c7124b6580c22cfe84c853e8f3b00fc3ce4b0580ba1484adb48c9a64e44bca50911d0dea23222f0c5e106a20da459f49e982564fea4c4c4a3083e0fa24a3c52b236d1ebe2cb93388edf1e244f446a58aa202d42aa452b8c0e3612232c0f3094e04cc58242a78bb61aa43098b65054e104c29587af0ede1e14232804303b600643ba86a5057e251c2c485c702da04ec4c48eb91cea3afc9a68e98928f1fdc4a3893509de138c5bc46a58ede007400b86a50fd611244a3c5db0d521a943098b65054e104c29581e30086007401a80170a0e11ac4a3882d027243045c383e3110622248359097171639ec746833f22ad2e2e36c920b091239e42c58e7c970f3b1c7658ec90b162da68758b068a5714ac3b7878516ca078c02181db003a005c00a86130d4a1aa45b48b8708922e2c853806f204e1dc45de813b177e1fac1e0846b05f2251c0af4bbd8ee24b5c0a68523030204e437c8bbf0fd20ef459d8f4a9717181c5c3852b0ede2d9402181db002a17fc35490a723ee4b2c15f8a6702da04ec3f48f4a970f2da43b781db0c261aa46cb807900ee38149658dde96ef01dc6f34b698bb600d4153841307c6223440c8b770262) (q (ReplayFast.packedGroup 6 0xd4451587cb147524de55b884d12330da450848dd8f8e296a426c0e314a1193e071860390ee0caa071c64f01c616ec301864f01c6065410c832b07a61e64768898e8c070f4c30181191af503ee07d860380e23a1a174cab3157a1f0455b40e38656213407186030c3e0ba454b8abd0a9e1f0c55b461f84320cac1e9861e85d3193c4268187087e038c301858303220f4c09988d7152e26bc4a78a8114222af404e85631ec5038e327884d0322061c0b282e90c860864195837f0f3204cc2a78939135e253c5598a811422031418c809d01c5180e327884d030e0864195843f07a622bc3019569156e160476884d90aa1180e327941d053a0b4410c88af06660e644268191030e0ba4195843f07a6214c26c85510c05214e398843f00620094017858101ba43b41879047126d213646e864f04320cac00e802f152e214c05b80bf109a13cc38e87950ec22462429c8dd012e193c0b282e90c860074017832701d6483c0cd894f03660e5c1e1829d0446273c10a885321c2038248ccabd11bf1f1c55948dd887e237410c87990aa61c743ca87671272261c508835b14612376195837f11ae261c55b837514212136195801d005e02dc05f819709e60dfa327c21907a62134327486194620d74508484d878e1f34174876f87f20baa39bc4410e1f0e54818466987a63882324d0a705d5042e08b85bb021513b600e802f016e13b405f45f388d613d423442e98c9219a43e682af0566086419583d907a60f545fc85f30e1e2ab455b86390efa3b441748ecf1e5a407c03d90008e1f11041ec83d50be62ab431c86cd0ec222bc3ca871b030119a610c83d30c9f12f44f0464984320f4c1e383d907aa1fcc31e8aad0656192455b8799203e398c430932b0be6387a324c3d30efa3b447f48ecf203e021c800461f8f32180e7688ab68be719243a48aa50e2a259a174c44107b20f5439b86cb05d20f1225ec25327ed0f26a0c8eb904d23fa21bdcaa50d322ada0c0d04f1549045e0c0811685d30bdc31e42198c9e0f4c10c8e1e84f300944ad421998660dec34b844107a608643558279066619a417482fd18624d0c1e442e988820864355860304f230cc397837b21ce0b0e1998441087e50747d083c284f3110410c86ab0c06181c6198c5306f60f5c16184bd04f20ba449f427986560dfc1e3884d032e09e225ec3d319750ba622083d3060e0c2c9b58d49052609ec4fa42c398660dec17d82f306620c9c873827986560dfc00e802f078e269405b876f18690866617820d06f60f4c13c82190c3e278213ccc3306f611041e982c306665074abb88610d9a09e44fa42c386f630cc3f98c2f041a1aa4970864f0d2e11041ec802b07aa19c4174864125660e54abb8b3d05e60c44198911714222a941e983d703721c3c2f988df11ba12f448c82c3012e254c540871d096d254e04e873f12a50ba6617820d0d524b84619837b08820f641e9801d005600bc1cc8761167a0f0c62882f30662445c51380bd154a28444a78a810372270a10cc031003a51ba10ac21905d208520dbc9d5036a06dc5054c5386f60f4c7024c518062007430381ea97172e2c19545f1a72e17c255fcac30f8a2afa627c3a5219d09e613c827f04f63c6a617cc2f18670dec1958a5107a60eb47024c2f985e0dec220843f07ae273c1978c3307860c1c17e839907261dcc49f86aa9867273c1978c2f06f630cc1e1415b82b634d2619c37b08820f640158025060e0bf41ca8397222e01d461995a718833b9423583c7003a00bc0cb89a5016e30d6416898698671104356860713c20f4c30f4c31998e34f2617c64f17f30f4c70f4861804a429a3f9c2f710c11cde22083d907aa2daa327c6430c9e0dec1ec83d307aa2ab40b7863d139e081c4fa82a31c09193e3278737185e1fca5adc32f078508ae0ea822a8fe7190c3f9864f0e6e1d24311837b154a2acc528832f17f22d6c613c2ff04612fe6195844107a61abc55b81d50f8246dc1158abd060607ec2b447f388824dac3f94b5b8d52278438d90e726561d9c54cc9f5046a28c23a4cc2715651cde3218a9906662942327c64306561cdc397831513322a645fc874916b6192455289cf0d52193c55b8a6f0fa213d454b46498c92273a39bc737185f191455947378e6e2aca5fcc33715311cde1d386430d2e0cac1e983d70e6e1f4c3e48877154a2a5c55e86a90e621d8497a93e305fa331c69e85ab0f712d66398876121cd22de18b88b6938702747ab48b7813a039230fcfd11d72095c75645df8e2a18721e6c43113850dee14e837b0bbe0b441ec844100561fcc30f86ad23be1aac13588b7079a2a943228649156624ec4e743cd8fe60a7416883cd1bf922de1bd85df07b20f5431c8aac8c3f1104195837b0bbe2d6435792f50fe60f5c9f188b70c3d1fce1ea83d90c720f4c69d8d450fe6352230fc37b0656177c5ac92f517f2110435787890c3d2fe6018801d062a251e40581e48c3f0cac1bd85df16b2278422086af0ece4bd41ea83d90c720f4c5598aad157a28c43e487c714a22a5c11a89f5072a0ac464589cf263619344a3861f130d2d661ea83d90c720f4c5ac86a90e2a21dc5fc82b30f9a27d44b08c2d95662ab4613c64d139d2586805827f1e55177e1bd83d30bbe258470f4bf988821abc15788768bbf11049b583d907a60f5418a89991532) (ReplayFast.packedGroup 6 0x82c1fc874b077e190c14e83d907aa264c55986ff136607c40fa86411559264e012904905d524261b4835713f120c60be80c710610c6e55b820b12e60af44e786430f7e0a741ec83d513261fc48298a5115662ab418d86ff0e7607d44844993956e082c3a58972931f244410543cd92220f4c1ea8287079925ee488843092e72adc105891107a60f54143843114dd1d6e46b87f88bbf0f641e985de8e2f1abc30b4707807a1c5a2d9c2690e0d0c0618085b28ccb1d6c33243f787320fda4b6c3d715b523c61cc88f08a1b0f4428642f18e620bc24a9c64718ed0db61b6897a92a30e9c9bf4603806e180a2aac5af0aa9251e01d83e29067061c41946a78b461a9a49bc28d19c123763898b8c83530e640d448af859e34ca105c7750415216649a95d690a7093c8cb484d849621623e8cd1922f11f3e01b95088f871164a9c47938a124f323b9d06b2ac9039e04280e68e2f098c8304707806e57aa379c037196d1a960298f548b670be42d94665808e4afa327cd192249164e08c8592801f0594007461f84a24f0a301c2692be916061e8956c897b0f641ea86648417042c55e821904160e641e2810b157a08641938a1106ba0dfe36d8a3086ef414c55641bb82ee36aa0dbc1b7139626ec0dd89b685d307cc0fa89f0841706c452882e9021610fc10584eb032a155c0ca802f003a065c05c882d11ae264c4b686db06ba25ba105c2e90216082c17e839907260fdc51d871906ba286a105c20b05d20ccc1e1420b82162af404c829d059e0ecc17483330e5e0dfc57287bb0dc2259c2aa904721f60ddc2c08333065610fc018801d004a0f54157827304160d3c25e81ea8b031104018802507aa1abc35582af069e082a2aac43f029e511a1bfc2e908820f542aa82af0d960d3c35582e907aa11042aa82af0d960d3c01882b3066610fc00e827303d61c6417186a506fd1556174833306ef15541bb437f86fe0caa2aac4410d5e0ba4195843f128e1c6425ec2e30d4a0dfe3bf877d1c890dde04c829d059e0ecc1748333021610fca12837f06ee06440c384bd0e2e13644b3858110a655a225ec43f003a00bc25e437782160ba4a12837f0db60dda25ec0bd0aa204e21bfc9e706e6286a174c32b0c060dfc0ca82e9130e1b6c1b18a3086ef0ddc4b2836313ad0dde1bb836112dd08a60e8822889671714772410b86561e7c08582e887ef110421f8307072612ca085c79f0656086425e83f709d60b2c08543f7865612f42758a8101320f5450884df09ea13e45468a6f129e03ec18b834f07ee2ab225ecab70f862a5a1fbc3f71009042e3978441087e007401784f90e32439c3b983932636042a10cca5103632adc19581b1043213ac25e809906cf03ec1b344bd86560f641eb871512e6435c1ab8a3086cf13d4537421986560e9c43b41178132202c07dcaa507ba2a02072ca81013e2842071c93714a1026604c80e507a6038c58a81151d0d038e7a381191ced026604c80fb01ca042400e802f06cd026610c80990f3203ec38c80e5021210fc00e802f11ae2e4c05c84f90aa50266195809912e60264071832b14b6295c3e1811714910d9ea1e80be8133038c04c836714ae03ec072810904320cac1e985551da1026607d80e50212086421f83d3003a1c4c3b08b590f260b2c17e89771356168c688855309e602621b3c4bd06cd02665088099129d155621f855509d6155a25ec36f01c90d9e07284bd06ce285a25ec32b022e06c655b87d1152d045e07d80e50212007401784f909d6042e05c88d681f7213407281b101f60d5451a40fb909a042c32780fb0c3e0b2c38f8b5881f70394084801d005e03ec457410b81ca038c19583d31716294c52d87c114ae042c25e8707022d12f60718b8b021627ec529832b14b61f0452b87cf01ca042400e802f0a9602fc379410b8656038c5c58a5314b61f0452b80fb021506c6072810901c60864195801d005e1b6c3e7884d03621d9c25e8f43017e187c55947cf92a62ae20d8cabf0f9e1f24563410b81c60cac165871f16b2296c3e38a4901ca0f4c08540fb843212f407280e306561e64165871f16b200bc084801d11ba296c50e87c71492152c05c80fb1491063633f929d153d03ee1e980fb03623a6c0878e8681f70f4c0c680fb133d2376165871f16b21f241aa8a3a915f02fc253870781ca042400e802f017e1c74071821906561e4c276876112a6237452446f38656038c07283d30de6296c3e38a490a96290c04f85bb12a11bce1ad86db1439187e19583d307ae1f4c3e4861f0e3a12dc2a58a968c3f08643cc80e502120cac21f83d30aa6187c1d7836706aa3d4450d89f90b52283a30fc61f0db60d544fc809f1449187e543809f143512f638f8a0481cb03944c7431d87b20f4ca3d40e5909a187c4c38219065603942a688af126d039642689a5109a1bcc30f8987043210fc1e9871911ae4fe45c980970d4a137c25e89e103be2adc552894f15022a34383831d01c9269648c8ab6928f00c400e894703d91bce3799425131f1bcc426861f130e038c10c832b10ee0cac2a6871f21b2254a379c0e306561bcc43b86f3109a187c4c3832b0a9a256e54b87d31565254e4a98aa10f922a6a4a9c7d30f962b0a49bcabd0f962a5a379c9370e26261c30f854d109a086419589530de61e524a9c7130e5e439c457876716f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27d41ca90bf146207cc1b1898683e72adc10581f7045206c40db83270782271c21f802514f23f340ca8a8100de15441bf8a96836f07dc0d88441004a06dc1148ab714220d7410b82a3146207cc4fa421783ee273a0f9c3930db60d1c037820516720a520dbc1f7036e273a0f8c45f1dc906de1618ab30c4e06dc4b9864305860f641ea83230e0a0cac55b866d0e76245c48f89b110a2101410b81f303ea193c0f887e506ee0bba0f8c1f1036e25cc16181f703621104176865f0d920e8c174464f87b20f543f888610cbe414c4f544058c4e2adc3f684050c9e1dba430ca4d06d22832327c9730c860c8c16181b70c4e1c1455b866d0e76247c4288217080a1fb448b89b1065607dc3f284f705db0bb40f883d514ee264c327476f89ee1dba202c9730c860b0c0db86270e0a2adc336873b123e214419189410cbe10144a547ed92e60b0c0db86270e0a2adc336832b0ff21fbc3988399129e11ac321873b123e214419181b107a622bc198821703e20c3c0678ee48e0b190c3df820b142e29cc382865f155e07d44d94669832e41fa313c1b107a60f54209846921c517ce70384151c1115a601d9262836f07dc0d884410062007435581eb036d0dce0fb81b106962ebc70742c386e60b0a23dc97b1c110dce0fb81b10452507408587ed08d61d2c1e983d506960dea161c3730e2a1cbc0d883d907a60f5c45786fb058646dc30b81b308f50b0e0d883730e2a1cbc1ec83d707a622bc37d874b0586086223dc5f303620f4c01283d508f610c41438a7313fe3b941ae806f068e288223dc1f7036231446f8437383ee06c42208031003a1aac0f5847b036f09d41b981b71fa911ee0fb8031003a07ac22086ab036208a4a0e810b0fda11ac13781f7006200740f584410d560dcc0db8fe1010e3aca155c441003a00ac012802f07aa2ce459186c88453273c1558a5083ef06c40fb81fb156e08a423d8395004a28441ae8a31068e081229bc16f0c4d11ee11489ab156d0e8e012853684530e8c0fb81fb03620ca4114844107b20dcc0ec872308f50e8e0d88ab70882242435585690cd221840fb820b0fe20e8c357883707ae48943d3892e90c30b2c1668860897f0f641eb82cb097d24be49f911e921324243348ab704160cdc19487f10db62182484c7bd03ee07ec0d8875690c3242453546698cd22b8c0fb475787a624bc736466988821d5c0ea86af0f7a06c473681010cd11d5e55b820b10c220dc22086ab0f7a07dc0d88756906f1cbc39887f08eaf07ec3ab8031003a07b47368329106d218622086ab0f7a07dc0fd81b107a60cbc4309483125f04046a3883690c30cbc22086ab0f7a07dc0fd81b126d6238441bcd5907a60094037810114823fa47da90008f7b263c55b475783a226aa323cab30c4f2ab43228aa483ef2adc3de8abd0f7a11043668919106e15a443082a50d56042c3df81b107a61d5c4fa8aad154a07dc35b86470b9a3fac7fd892f0bca189a430c44102161b343f68abd13ea11ac01290a703622ab435b893c906f1ef408584410d9a24643f88861156e2af43df89f50eae2ab40fb86b70c8e24bc41b8ab3265a2a92430cab70f7a1fbc0d8899705fa0fdc1c9872310c1265e19785c7078119ae7938faf00ee3b122b4c66b0ad125867c58ff71e3e3fc40a48961132d25ee54b846114dd1ef655b820b0f7a1f940d8846b004a2e0a4b0c27f04f63c7a49ec93d1fee3cf403c8ee6927b24f479380871cdd24f6040807b1d8924661ec83d517791ef615287bd156e082c0d889111bba382401290a710ef01fc6ca42a593ea0a9452847bd804a429c55b820b138e06c4772476f93fe0da451f46ff85f21bfa18cc31914d24eaa38bc3d707aa036426946ff861208c2336c70b0dfe284a323c6b7265d177e2ef817d02fe29222efc93d0306251229bcad5052912f6853902724490dfe29885368217082c0858ac686370f54209846929cd06c61ea83d9063606c4321816f156e2ab410584bd156615a4552864706fd15a622083d907a6177c38a81d50e2d12f655b820b07aa0f6418d81b10c8605bc556864b06ff0d2c537437b850e29ba1a5c3d307aa25ea18ec34b135d06c655b831d03620dcc1bd831b0566082c1bf8a5083630c6c1bd822308820c74355802503620acc15890a707f20bac1df820b179e278a0d8c4bd06f60c742b4866f14a21d2c0d8456986360dec220831d0d5619b443b832b0ff224442e38deb1b0e021471d44bd86360dec10f83d9004a0f5425e86410cce21dc82484690656471c175437f86ae1d2c1bf87f086f7110418e86ab1ca60c6c1bd831d156e2a9415689f507aa0f640b784410d96009485383d312c20acc52895ff03a224621bdc31d08821aac729837386f6278218ec31b08820f641e983d5063a1efc0d8820b0216295c56382b305620e64357837302de185c36586e10f6d0dce22083d3044619849c98568863b2adc19584410ede269435789e1063a0dcc508476f865600944cf87bd214e1dba4d5c91914a11ef618d8441055a1abc3de49a592220c6c01281d505660ab42ef87f9214e171c68147bd86360ac41e982230cd6267c9c987f10ff21dbc1d185ad05161ef24cfc3bf238d264e35a931485df0c8417781f313de27dc0bf8a1885070a74168802505d6429c0378283293e04d4527813686372adc4b989cf0636) (q (ReplayFast.packedGroup 6 0x16c540805f02161c7407387df16b20bcc1e140e7804a056c0738213004a056c07390a70216017c04e81690786110400e802f016e066c165814d18fe1b240bb8af706160a4a0bbc05f0786271c1e98101079209c44f040e780be02740b483c3138e039a0b4c01d005e44b20adc05f0dfa0f4c1eb810b0e3a12dc235810b0e3a017c04e844107b200ac2d0815b01320f0c08082fb222d056e2d0843f07b20f4c1eb878724361bec172815a81cf017c77240c58e3a0f4c00e83d7005e19a42a580b7096d029e17d83070781017e08580a70fd611ac1df80c5053a042c05387eb05a20efc3ef809d00b610fc073897f14f6276438e805f036205dc0b4894502fe26a20d8c3d907ae33b41af86fb0ece28aa073c29d0216029c16883bf013a039c4c3417f89b615fc0c940e782f6039c02f89e081cf33b457b8ea704a62782053c0e7065606c405388df152d029e0d880e708d60a7404c82cf0216029c38e8b5907b20f5c39784ef09b21bec490817f151a25ec2af8e3682ff11ac04e897f12f605fa0d8c29d01320b3c08580a70e3a2d6455e417f9afe04646e641758e262d62073c099013a016c085844107a60f5c540854b0e3a12dc27484ed14de50ec18d919d0f31039603782ea819f1d9c18e409d8216027402d81370a9e2a02062c7cd05d502ce18382fd15ee09c2053c05b150102760ca8a97032a11ac0c3805b087e02743cf85831502029c19587c7135e2acc2b184ef12f638da053c02500de11ac1df8ee4813b016c085809d059629e438f8b59150d027608581870322059402d80a70f7e1f7c3f48a1b013a260c56140a78216016c5408abd0ec2202204eca87136a256438e809d018a0c5c19e409d87a60f5c2a784b680b7042c05981bb013a0b2c38f8b5900b6210c0538187087e160c54b846b157a253c4d783210ac60e446c180e71c6d029e012809d0216016c421832703762a5c235894f05d605fc0379027058a20cc3f4828280b7042c04e89390376120400e802f0172016c07580cf036d027600e8481005e027405f81bb0bf602cc0858025130e039454b846b02f614cc0d88e7b1ece029c7a98d131a2a01ec56c83b9254e3c0204ec0b3021607dc0ba81b1142202744a78191026905d60fb81bb004a284454b846b02ea253c0bf809d1b6a36ac0c38d7100de085e03d8d8c83ef042c059809703ee06c61ec83d30f7e1fa45088ab30e220c640d981b5037206c455241f7803a00bc24080bd02eb06441989449078a0e642c38399072a0c0c012806f03760f641ea89f5135e1cdc55e8a9708d605d432081f71f9e2d520ddc10b052e1204085801d005e06ec49c821701720c1402d41bb803a120401780bf04de007401780bf037616ec61a41bb803a00bc05f8987129e03940dd426f82161fac0cb8994836b28440da89e08433450c43388510429085e49c87eb003a00bc98d909d032e02e20d8c71b113506061ec83d7185a060439981a90e3643da0d4c3d907aa0aac31c40b3821611041ec802507aa02cc3df8099139e0cbc0d4873703620a741589049059e1b343659059261e05bc33384690aaa0baa0d8c73716b506a608581a9123208640d889f5042e08640128277214e042c3df844107b200ac13789e12b4e2d44138830705fa445c620426f85423c9c762866b26f6019c02f8235133a061c4b7421982160acc15889e126f62a6210bcabd03ef1adc55641f384a2092c75a41b1872a4892059c0b3139e042c19587eb0fd21f7c220832f036207cc0ff89190cce1cdc36683c1004a0a4403792d703161c5c28141f3865606c408587eb08d612040f98ee5004a01bc96b818b0e2e4c4a0f9c10b06561f7c22086c9036207dc0f9420b95ee09ba0fbc025097907ce085832b0fd606de23582ea8363042c3f5846b004a0efc0d840b382160cac3f5846b004a02cc1df89cf03630ac432440b382160cac3f587e90fbe02cc1de83b7079a0f541ec82ab0c7211ac19583d30362191c0db8c27157a2acc5568aa50e06245c50186d713ea0a640fd8d29020235120dbc10b0d2e06dc5be8af6836f34e46ab80871a0106c608583d907a61c6c30b85a115ee06c46738d0b19e201ec69b41b1804a489485340b387aa0f6408587df055618e43f5846b0fd20f4c1eb81b1185a191c197871b0c2e18743c280b327c60bf41e041b182161fac23580251292409c1e0832f0799042e3de810b043207cc0d881b70ff21d2c1a5847a836f1ef4085821907a60f540db87f10e9613d41bd41b783e606c43de810b0432171c10b8097036e16b42dc81f7106e110401286db052a3844355820b097e0be417b82f50f4e057c1d1806f12c221dc6ee429584321efc705878314ae255c51b817d070620ba10bc10b043216b42dc85c703e606c41e986271c0a37747058e0d1abe36ba0fbc7bd021608640f981b103ee171c57041f7843210fc1e983d50ff21d2c27d84f3050e25ec532924714e6297c2988fee821706dc19381f303620f641eb821702162adc3138a6f06961d2c2e387ef03ee1c8c94990d713c20d8451841f783ee06dc10b81b1064e042c4e381f30c4e29bc1a583d50e96171c3f783d9004a19c48298b82821727240854217836e0c9c0f982cb03ee06c41ec83d5078e0f0418183f70e6e1c8c38c86410ce20dca105c4410e5a1aaa0f9c1f7139e2adc0fb82290546) (ReplayFast.packedGroup 6 0x47e00e811e86430074926431d803a480218dc01d0d890c6600e93d68627007499842ef803a4c32100c01d04010bb600e905485d3007422442cd803a410a019c01d00650b1633f951f1e12417a0bac01d0d624cc40ba415f82be35d46ef93f1010e3772161c5991f9108d6288946b0a1a08d4420915682bf057c6ba805f1bd61ea422f8cad05860bac14582028587117c0bc90f2855709dc0e542a984a252e2152c27f0d0a2572151c24504f61a148ea4299849645d214bc01d2122111413692f282bf0a5c02f8deb003a117c175805d02f223b4145904925663a7402883a502bd0a5e6ef805f0896117c20a8d751bb60a566f58de505d604c40bc93fb0d16412489e9071101d0a4e2f595c8841319fc125820885071424547427984fe25d210ad1310bda23ec4278215175509be7e088a0847753bc9bc87870712154a0dfc2e7284a1b4c25285048023004421c9537037d08ae244853a845343045e54219aa36370a109c5090b1614f2105c4372a350826a828924840709ac4c541f79f8214320fac7332c0d05fe345860b26d618a40bf41bb849624920dbd291068106d692c898082ef05dca8541b18a324baa0d4d08900ba0a2c3058b0315120c2417b830301650606098907882ff0074345805d1632477a0bec6a1100607020bdc6e50a4505e61be8dec82ef1a2c659828b04d6088c36682b70ec21f7c525417583d2079c0d787250df505a6363876c82b707fc3308a88829b1c947ad411786520764a51410b872a0bdc193832f246e081207dc3dd00c9039e00e8203041200ca071cbaf214a4d82067c01d223a53ec3dc40c9a6c22a245d740c5806e5762059c15f1301029e21493b2813b01ec78e4099817e13c405b405b8e6a13f2018c1fb0d9500be17c9112805738dc20a8e2a804b38bc20a8e3a803b016c528810b013a02cc55980c50c8600c404c832b00b600740158025005e0f543e48abd16b20bcc17f82cf16460a7411480a70456191a062c64307b20f54373871b0a6e0602059c09d0c8600c404c80b309ea0c6c537409d80620cac02d810b07b20f4c52880c515661f2455e809d0e362d641688229014e075444d409d80b6294408580b300620cac0628ab30f922af482d89af0ec2027450883130132033c54080fb14de137454680c910d2156c507889e819f00c405988e5021503160188099016613ac1b3810b016613e44a7803109d62a04389872f013a284404c805b07b20f4c1eb880b0452273c16782190df606cc0da86a9272502760188099065602cc02d810b07aa0b2c38f8b5914a22af43e48ab309d613e426f84f5129e2a3453780fb022e0d3c4e78aad03ea08a44184031821602cc3f3803101c61c7c0ba80e7013a053418f87bf02d20e1406283b102b6033a0bac62307b20f4c32187490c8e076430e40c590fa246c04e80c50299039e071809d0216016c07341698166042c3ee8abc81c702cc08587dd157a042c059816900b608a414e84410fba00c431186c901c60a920b4c16902ea2842067c0cf146105d604e8385029a0c7c08587bf1462033c51483b0819f05cc0674169813a0d44508414d8166042c3f38ab2806302cc08587e715660274059810b0fba1efc1ec83d5155a2af40d483850c8605a45089287122e26c40ba8031059a0bfc51886410eba5112018c10b016628443ee8733013a11041ec83d70df61c6c1b289e106a228c40a691d90d9a24640184175813a1ebc0854169821602cc3ee81a90c86027455e83850e660c7c3df805b07b20f5c1ea82cb0e3e1bec3aa876714621d0448b8923136221fc3d1815b0d6a4144152415b87620d540be89871086253a018c031003a07ac399810b00b60f4c15e88af0415039e11495a7014d031618f87bf0e8102ce04e80b3075a0b4406240b38166042c1ec83d706561e343c388bb0df6016c49a832a81cb1d8438991ba81c707ec1d140b380b6294405980e3053a0b44062832b00b605a408590ef0ece28c405980e3053a0b44062832b00b605a408590ef0ece03940c180e70fee0d541a8815b130d0396085829d05a20314195805b0fee292451580e701ca0d4450388d7012e0d544bf8843105e2512072c05b1492042c2ef817912fe210c1a88a0681c7038c0ba846b00b6039480781a081cb00940724175821602cc14e82d116b21c7c062832b00b605a43b08621003a00bc05f819f02da261a071c10b01660a741688b590e3e031419581690ec218840718137003a00bc0c28f7c81c7007401780bf1869031602d810b01c605d4062416980b6042c49a8af6816702cc04e414d80b6042c15291d9146102ce02d80b3065624d4085814d11762bda0adca111086235c4a78097105d0536138805b01660cac49a810b07a6029c4578af7029a1c7c23789e106a628c20a6c9e106ca2842073c385070628ea059c05b016603164ad8a5081671efc02d810b0e26437c07140a78552278204ec05b14a1017e22f82c480b7009402f805b204e1bf402d805f013a009481384b2813b027421f805b07260e641cb82f506060bf4183830500be042c1eb83d5078e1fac0598af708d6160c3ab84d304a6275c4b28b9113b205ec531405b80be027402d810b014e1fac1e383c304f20c9c0b480c51dca25e42df882c814f017c08583d301ce0f041e380a705e62bdc2358ae103f20b14172823a81cf))) (q (ReplayFast.packedGroup 6 0x5fe21c8703053a0b441e883f305d60a2c824912f02fe07d474e92b3004200540248051074a0c3c82382bd064e0cc438b805f010a35dc09b8d73016e004c6b8471785d60a2c14e82d103ea1fec120817f1bc635fc6fb8e35024a00e4382c061101e1dcc6e644398e0a1a2c381829d05a21a9420286b50e321c5c8cd88c704821dd430284391ade363c6c987250abe142c01c916700c2120459f4717853a0b4435287168e331c0c345829d05a21a94202871923364b7c12087259ade363c6c994cd1b1a069c01c806120e608fa38cc7030e0a1a2c14e82d10d4a101438bc64307930f24388cd6f0582365a382c68b0e060a7416886a5080a366a381c70303f307e4aa247039dca16849938297217e09b438287111b8e37c46bc87031c151c460438d771ae6095c19f8bcc8e0b3b943828fd31d7a3e2c7f7870384c61c0a382c2451afe37dc6e68e350e07544c37ec773101d1b9e6d780871ae11b1636292d88dcb09449828dc68daf1f245c446c5a4ae244a11fc33f047e4e22202c40500c61a2c8ce8ee4887f072c6e64405887e01ec02583d1080a35dc6b98d7b00264aac6b84013807a004a202c3f30d8a10fc03f805f00f6012c1e884151aee35cc020824b067e004c6b884051b02142c08e8cc3114622f425d8d832b521b5c6c54405887e0fcc03f926900bd004e0d3833f0496101404680128daf165c8d946c5a1a210fa35bc06305d510fe03186c50d6e3b1c955843e8d6f1adc1288df71c6a37342af86d3867e4fec661880e8d8b35fc35b803b1c6a37dc098826300c2203c0988dcd067e330a35bc06305d649a431ac04b00c60f4421f8dcd023236d431a8df6887f10fc745417782fe05da352d36b23c110fe1e88eb11cf2399c01e808d067e069c125843e8ceb00e401b8f588ce70a2c959833d00ba1a2c05983930d56033c2a383a507e2005403a466d80ba0a2c305912f264e4acc5448393063119ae0a290f08cd3258c3664667a3d60a5a327c33d0a3a0e4c2ff8611163d0f9e2dd8ceb026603cc32784a705963fd4218867307ce459a330c33d048e141c3248dcc8c9f16ecb088ceb01e6129c3c7947e8c930cfc9c44647a2ce0c4c8b64179878a05e2320c58d1dd118e68da868b26d62bb43d8955724f118d604692d88c5f0b047ff40b385164acc345936b067a182c02e8b030afe056c544911d06120bdc92d80b28c53289c8e24627841e35da30ec0930a45185e3b087dd0f2d17ee3ee930e8bdb1b2c4b882908bbf15fc88e417b862605ec3cb45d98bb238e20fec09324f102b60d7804300ba1a94ad781eb03fa02a405683d4865701741898a4b144e1e5c37187130bbe1cf40b786cb0d920a342bc930f216a0cac28045df83d647a45d945d99c12083c6fb45bf86261e5a2d3c0330b0711f404a417580ba1a2c8fc91c508ee011c30986b102ea0c4c37f873d0b0646b22c3c2f305fe08c462c41a98c16035c39981a88b0706bc2ec863512fa07b22bfc303151225c22b9c13301e6011c25890af20ae16ec7fa835f2721158e21691d28abf01c408d85e28aab046c03845538d1e0e22200c4b909b210022a7c77d10e9125e3c39246891f125c24745438bfe1a2c191936b004e14e65bf93e28a6f1ec448e4533a27213a48e241b1948e0efc49a81b11552169c0a7874d14fa527c31793068a6344bc52a83bf0b8e24d492d8221148114a68d687b1124114162c585388a0736046bd95971b05127624e91c489ff4d4c44843cd8d1e0f3227ec6852a0513ee216913889e7039c59144ed8b8e4b3a26dc7d3180d12fe2e084be89a710b428244c9823a35ca1b9c4c90b5a0dca1dac3b52b6112fe302829d05a20efca7991cf126a4b3225ec28b03ea478225bd355027a1612257c05d22420fb425785f9161112ce0989484894b1a2c87a44018cea100223fc605118e48141f4447ba35a143a237c4d322ed112633f824f20bd111608a93d4888302346fd8e01022a1f0a21fc04b080a004e009843b27d510e66678e4723c23672202c115011a069c19f87ff1076455a1fbd38122ad0f6633d82ee87af41f40ce89db2ae90f56ac792b087a704748be43cd8a420ba21e4c4151b2d0f16290869305d10ec637284a512290a5e345817f26d60a5a1d1c94d0f690e4e34591ce8723134c27f438587560ebc70a4383807a21321bfc79125350dce9b68a94852b0c4c0bc42198c5243a20bcd36b21160ba20afc41b2399017e6f08d7500f6364414a805f06e637a420c81791aea057c3d4805d209232b46f58021002a012410c82550cfe128c22583d107e2176c34e88ef1446223c40088ab07fa141c23184b905d2162423f8ae884330a546f5844b07a208646f2437b8cfe0dea14ac45f00be0dcc6f4841902f235d403d815f0896364434592290d2e44f419e912f2092376c544801507e21aac2a3829486fb099c82f437b84aa00e49e4905f11de23e440088190a520182152c04b05490dce0bc805f02be117c1b9860d06ef26341754373995a017c0bc815f0f52117c21682eb0ff644bc14590491d3a005402894890d9a0e94823830f0ea219e4302827282f3017c22f817905d50d9e01c80371e9d007600e8b0486c700748f1435f803a2c6a1a7c01d0a85034e00e80d281b7007406d40cb803a032a0fec01d03f90d2e00e9468867b0074848432b803a15ca191c01d11d9) (q (ReplayFast.packedGroup 6 0x2ce0368e290dfa1984059806d0d4b021c70340b380da02cc71592b9052502ce3458697198e01b40598e2d0d4a0a4e042805e816714242c58697198e01b4321824d0166385c9b98292816701b434580b30d5646d43ba909b1b651bf60368d7c8da70a74772466180da15ee8648d7c89e70cfc5f244ef954601ba1fbc41b194d0f9e3bf8b7086cf01b4040425d8496094475741a9a2c6230c115416d84ba3262050d02320663264814409d95121b3a040c0811e623fb2040c09d1cca020475d409d810e0272036c68b00da0f9c05081f9053a09ac14582d102574dac4c540a187ee04ac03680a107e605b41438de31afe04941288df71c7205fc70c416d81420f9c89783f30c160a741689049002a2a2414592b31d3a1a2c095805d00da47e40d491b507e21aac283857b048212043ba854702da0d9c6bf8db51c6e38d42c7909a86cf3ee474f836716c904ae09583f780da07e2095c06d07e6017c042844b07ce44bc02e80a10d16182c8248d770c462a2431e801500923614371841907fe2244442812b2a5e35ea095cd7723f246d41f886ab1ae2151c173813b024204aa1f3c06d05d504fe131817e82570b54596406d81420fcc095813f0da61cec0368d7f07ce36d43308e0880db0fdc369813f00da050e70c8e3504a237342af803b0df9042e1548e1880db04fc1fb86d302561cec2d0912f264e189c69482f900ba02841f9868b238a011c3099139252247e48448477048214cc973854309de2324085813d02a601b45428139012a13cc166814329351c0e12880c48da70fdc0958ee501420fcc91482870862206a154ce35055236d21fbc13f1afd0f2614483b3057504fe09580a10d2e331c1e4805d0e760fdc0438e0f083204fc32792c30646371c70a8e051c1a00ec5ab88a5102209449b1413f87ee04ac1e4873b010e04fc7028175810e1c0c705413f87ee04ac1e4873b010e382c0508e0f0832189c34b8cc708964a44373813f02ea00dc12080610a86204470a88a526010fde1e48697198e04ac39d805d01420fcc6c286d30832193c191833d0a0e0fdc1f386e687ef362c6b98d83067e04541fb8b568da702841e483f30da60a1c2189327217e53b46b9473b84d6035a369c3c9225e4c9c095805d0d2e331c05083f30d1648a48e280470c2644e494891f90c4e11dc69481750a664b9c27782f90a862324085806d027220b404a84f3059a050c6c2410b821606822a1d12f264e34a409c91e6879304ac05083f31dca48a4135828708621f640958ee5079241b49c5878904d62e7405083f3245210c41438697198e362c2a18d830b221b4a1e4c0a107e604ac772922908620a1c13587d91dca35bc095922901420fcc2188287089635ec6c0873b1ae235cc19f850b023a03cc1e494011b150f261df85c7079206846c183470b16309239dc79d1ae51cde08c871686ef163428483768e2f094480b4535939a2d5a1bbc489007e4cda095c53506ee04ac99380a107e610c4143822d04da1c5c2ec8ba704a2091475e47178e2e021c6bb8d85194e35ea38bc26d217e35e4128952b1b8d1b167f38ebd08723e2a31ac11902fd189e31a8cc88227371c6bc8df10226023412686c48a6b0ddc0959327014209b485f8535045a176431382450dcb43e45d2462784da3af47e98f8b04c61c5a29ac12b264e42fc1bb868b00ba47e4050822d0d2e331c13685070dca189c29a4717867e2e9229acdf11b8e35e47058535034e0cfc12593fb2796203a372c26d045a1b94313c0871b0a189c6b9833f1aee092c5d246e584da32e46e38d7910f204642a486e48cdb021c6f846398c4e361231acc93010e32e21bbc12b225e02841f9860b257219b431e86f5067904ae7728639014204ac1f98431050e37dc71c8d7f1c3209340d385eb02fe423c1ba8bdd18ba1aa4631412b814218e4095926907e60a1c14e83771b2635bc5b9824d1b3a0a4c6cb437787e610c4143807b1aee36146bd83770496069c2f583bf211e2f7462e8c3b0d520da46314377889636146c08d7b1b164f648eb412b814218e4095863506ed04ae05083f30c720a1c14e833100f609446c98d8d16e6365c095817e8da716ec62b43319aee35c46c283311af518e638b863924d235fc1288dcd023237dc6cd86d31c6918e605083f30e2e46d42ed829d05a218e422592692476104c39b807b04a2157c6c98d9d1b3e363ca6393fb0072162c40b81cb27fe212413b8da72a7a4b0239bd2691aee112c1f98d831ade36046b994c70b16092c0d384c9067e05249ff916f20ce362c41c827722d6232c0ad8cca8e2f1c5c31a8d9a8e2f1c5c396c07b0e33094439247179aee35bc1e8804b1ae2004c6b944398076072a202d1b70afe1ee457643c98d160efc2da90f50f56068413b86d5027a188c435937486ef399c7948f391e263bfc128812b06ed0cc62f5833086ef105c0bfc5eb0ad102860bf860701420ddc0fc40a182fe1a2c1e494bf26d6168433384fb080a44bc993843901423814382c0871af502866948415044a0be43818d791ae6091419f811d0ee61e744398d7127de03c416c8d8b14ea0282381c08704a200ec2af8dc70dfb1bf403044399c16021c6c044058d1605fc1e4936b297e168433384fb1c6a38646bf8131297e3824123803b0e090f260bf84050c863b9491483c91b350cc60d3824b2abd) (ReplayFast.packedGroup 6 0x4dac06181390af2010c38884b527fa0afc10d82ed1eca508c05e814b0f0a05ac330414b89364f8a065d1a514f9030e25a80b30196030c14483b30ac24acc36d81668187032c05987110c224ff4135814b016642fc06180cb105a1c4430884b50d164dac14e82d1292e059c1df8747086a4cac268814f25660bc495d4167816609ac5df40c3819602cc388861127fa09ac061814b83b23d6c5bd40cb8166010c38884b50e3e073c135829d05a21a2c9b581d9056e15e416c923100664ff406583bf02ce1982065c0b30e2212d438f826b03b20afa061c0b3096a09ac1e484b50e221c7c41680b302ca1a2c9b5829d05a209ac91481b3217e1a1c5df87470392076c21a932b01864acc987838128461bc4065872106e2101c57e814b15911d1e135873b0e830a9c4a183130052079239dc371161e2c8457f4687816612d49fe868b26d60a7416883bf0e761a1c21a473b84d62dea38fc0b30d164dac13583c90e33010c14e82d10af202dc04c8a931ec91c4683680b28e0f1eac2da87f68dfb13440a792ba8dcb1c7c7ad890304422dea343c3bf0b8e5712339cc7318de1f2461f4661953a362a323c28925661eb44fe463595ea56ac5c24579808600840168091086a079416c830f14fa454206ec04322e20c3c91884cb246a0372261d5e11d0204bc777436d89862f1c1b68c0906b2308a2b0c26b05ea0adc48184f383b21aca176c22124620bb2266c26b0c2207647ad82be856f0a2415b44c3874e4d645e344b5a7fa0baa15bd2b307320ada164d49f2462102a161c2c905851296271841086630eb419f8c208633104c858430180aa15846a642979c0a106c707426d82aa1ecc2c241c1a3ce52d2059c0b31bee0704059806d1c4d070614b8ee504da02cc0e08cf70d1618b44b8936b00ad0a5ea3281c084db0704a328ee528ca0a74168868b0c5a25c436a936b119e190c0598e190582104c496918b2b86007c2bc939c838302cc0e08d7e847354d435541c1838202cc13180391b9a046480b8d9a838302cc13193fd0bb24ff4116833d0166249c3b8826d0dc9044e32386aa816701b40598df50166044c6bb40b381661a5c663806d038235f411c8297219108e603681c11afa1a9403681c11afa02cc12e81a70472104c14384b5094636cc25283e884731a5c6638239219238b43398dcb0c6a385a11cc32300ba43220e0c0b30d2e331c0898239052e35bc772868b0c5a1b244b88319003e104443180290db635cc0e094351b0605244cd42398226324c0598697198e361411c841308360c0211cc2391dca044c05982391af236146538d7b19261a5c663833d0a3a146c26642398226324c0598697198e1a2c11c841309e60c063308d7a8473044c34b8cc701664ff46b784511ae6324c1988d7b034e092c19f83011b06052428884c304ee08e442d885d107a2084336c107001201aa261cd730d2e331c19f8c930d161b2c95986330db628bc345923323be183c80843018d160c8c28c83010986009c30785fd150619b2198c11301664ff41ed82eb07ae0cc2089c68702263b92343c0b327fa094403d82eb0ce349a4392466d84321e24aa3411381661a5c66394cf067a4ff428e851b0226021c2668e04822702cc19e850727fa0f3c0438ae1022649a43734661931249dc30785fd002e2e3c18e44cda4f2262218cc68b26d60ba418c91230725130e19180270d164dac95986cb0f6218cc1bf821886030c8c01480270d164dac35587910f12523410ccb7f0df50706345936b23e618b414486d5060210443d8904714fa133449f867104321d1a059c06d016637d46bb866d1aee4ff4b0240b3838201ec05943f785563722059c4c307ee070405986611b2e49d438c46618072057c44688192a26363a261c3f71dca0fdc0e080b300f61a2c9b58697198e36848f988cf0c5a0a243888413125a4da49189047098512962ed870687ef070401c80b327fa021c98b82770396371a1e9c0871c1d07060e08d80845f12e42b541c18166070411794651b0908be05981c100aa41240fc88db1b06162c22689271ae635e409e83f71af6107c93a939b2baa1b9a0e0c1c11dc9015e9408057045d07f60979484838302cc0e08d830d161a5c6638d6f03fa35ec279845107a6519c6c243d38082057c4418887114e4c046c584a504ee35cc12583d283fb1a2c9b58697198e125420f8015003e2d8a0e0c0b30d2e331c34581fd1af60704279d36b0826106c6c28a8b0c5a24b41449369045f48c48238751195507061758d6f00fe35ec284858b0ab61144345936b0d2e07046c28a8b0c5a09dc14486d5045e1efc98787b90eaa069c02083cf191a3244125877f23064eec3438487090612244858d7101e6109c41580e1159908be6c28cc728ee362a0e0cd7b008211440af85eb11162224443884910ba425c45393011b16069c12592c1038208348b5827704720d741ad821283fb02cc4678d850a12162c6b78697198e0bac0fe841324ea35c41178d8b034e092c01e877f09920b5429e88c5109252ea117cd71077e171c42c82d50f160b9c60741fd849602cc22881fd1b164c0445288bf099252120fec58b0d2e331c1df81a703fa35c416a841f0b8e302cac8885883fb07f413b8d730292047427941fd808a233c345936b0d961b348b586370c661e9c1179347065245b405e81fd07e1)))) (q (q (ReplayFast.packedGroup 6 0x2cc048861102c2259c05487f303be1aa4a4b868b0d2e184c49583d303f248cc0bc866912c609dc1ca8205031e02bc5e088f7245631c4607835d1851058605483110152024405981d503be1a5c49581f90d164dac07981a3033202ec27483710591033634b80a90d164dac49581f903823b9205ac7c118e5024606680a9016a1cf40c590ad0dfe02cc04885a10d1600c41948ee500aa220409c82cd177d033605480b50e7a062c85680910b421a2c0188329027220b41e98166816b02a405a8161015207e42d0868b019a03dc2684161815207e41db84c3076e02a40fc816111ba12847724161876e02a4048818b0d1602d40fc8371031e0f0c19983a1105a0582268d36b06e20c3c26884e503b90ede0488139076d136e59c88070d990ede05481f90d16068c0cc8371076e416c36689c10152062c0fc85af02f648ca1dbc0a90122062c0fc81a3076e235c1d08c851dca4c5c3638300876f1a5c345892b016602a40fc819906e2068c9b5923705ba0b2427a866285930b7431b840b0592137c19d418b81520edc0fc84db031602d226dc0a9076e07e426d81850169136e05484db1dca1a2c3c28091015207e49b588db067a148c37c854289b71a5c05483b703f21a2c9b5892b0b8e1fe4ae283c909ce077226ccc21180e0d7462443b7812204e41db44c3830e02d21dbc4c3015207e4345936b0d2e068c1db83bd1256032c77244d195260b22261c0a90b8e07e21e4c7f50ff21eb480a42cd80ba0f2416644a180ba0c4c345939d0166525c9b584a1261205ea250c6970f1624ac37d85c708f211dc280447596962d243e08b46880f0dc4a8a43d38db650bc85f43c98b060cf21d0c4c30c6a395a1c5cc1909b6303a1c0c6c71909044e345811306d352d477243598336510c0d1431180aa3b9216ec41109ba1032165c3a5019d0a0601d94ca828748ac0a180c2815f385414f80ae82af1cd4a594113a99e1ce2072c0e5182230aa072c0e506d20d7460f40e597fe0d5c60240918d1602a404883710225037606e8b39040a1b3206ec8f10c2e068205bc359184102460548091016b249c77240af9f3a400c21c8ee8812302cc05480a1016e1a2c9b5809105ba0b6405a80af026e062406580dd03ba1404148831525661e9c07292d515e10376a4f94410afa2ce2065d12f1a51024605980a90142032c079809081430bfc1654091815202cc04880a109b2077414040a1819602a405081531dc902ae14886cc814302dc04880ab016602a406e80cb030e062485f868b26d6525c03686b501421bfc018816326320c444ef805504ee0b3435981570fee0e043628e3f048a2dba1c0c38109ae0e8461e8acb1896311c61f8c21018e0e2c3e3861887430adc5e2835117990e065ea82b71876118461f42b786ca0d4c60041578d8e0adc23a8410814302cc021868b26d607ac19d81ad14823b92048c0b30152037405b80cb00861a2c05e9395224e008404880930062090417b833701420a440b18157256502860c38189214e236c13b80a108061402050d0bf0d164dac05480b3292e1b24176930f07421b140508e3f182a0eb41c040a19dc602847ff43a185e230541c088712482306a1c0cc470c8a3112178c3d31b090bb63fc87a723a10b2e179823117b50a065009237207502de34580b706e202a4089d5151dc90376345936b292e471408986ab09420adc4e086cc816f02a405b82cb01660b640658ee50d164dac05980dd01220c3c92f86370d95037602e804322e2290406e40318dfe00c411840b78d1602cc05480b706e20bc205bc0a901661a2c9b580cb07021bfc05b8043292e0a040798a3926ce02ec47b802d012642fc0f682ed02ce1c7418986fa870302cc021895503d50bc617a8303046248dc5fe8ee4816f0bc417a8303016602a405b4371874a0e8436640b7808608c491b81eb005a006c05b8099230d0bc605980a90d2e331c345936b00860bc40f6802d035a02dc7b281f885e3032c0598697198e1a2c02180f326ce02ec010802d012207ac17681a309aa13a420542eda6d62d441de8a750063416401842b78e3a43da0b3c5e1164e2cbc1ab8b24819707e4054c0b304d6059c06580a9056e191c27940cb82ce02cc25a826b01ae133413586e50d6502a60b380b3096a1a2c9b5829d05a209ac2bc80f305b248c4054871103b20bb406582b885db061c15f40a9853a0b44345936b0166059c16c923104d615e405488f70e22261419041cf8c5e3b8a0b3c4b5016609ac1e484b502ce073c09c80b304d6035c176888105e22efc47083bf21ca4aca1a5c82d0e750bb641682ec85e309ac4408741077e2efa176c26b217e1cea0e7c167016612d413580d70d164dac14e82d10d664bcc0f38881027210d45df83bf11c24acc37e930e82cf02cc25a826b01521a2c9b5829d05a2010c2bc87190e2203cc05e8167044210d41769231284640ec0a591a50f0a1d840c488b11c7d059e021829d05a2079415f82b900460ee40c380ca81873b7c3208ee081531a2c9b5829d05a202cc13584b50e22184406181390086059c05480b5039e07644f982d9056e48c41a580e928462bc43c28761062a2ce418791a5099606242804167816612d413583c90166030c09c8043096a1a2c9b5829d05a209ac2bc81670772061c0c89231234a29f446a4167816609ac14e82d10d16) (q (ReplayFast.packedGroup 6 0x289c3b281de81af1a5c036801b039a03a40f7803301661a2c06b906d01ca01741a781c512760584218873d261e052a072c033016641b40ee40d78d2e01b400d81cd01d207bc01980b30d16035c072824103a607140cc808106560cf2072c0d70d2e01b400d81cd01d207bc05981c503aa24ec0b084310e7a2f7c5e8930f0f922f8206bc01b01661a2c135816108620a2406b828b0b9603943668bd91872283c1a98c248513006c0f780b308620584019869700da0734074893b01420a1616b816f04331b8c377879683df08640f7869700da006c0e680e901664714040821d80ba0cf418985470c510866019806d0036086421893611c5908660f7869700da006c0e680e90d160fd438982f9067207140b581dd067a0c4c2188797069e146c2a3839083df4b6c05940338d2e01b400d81cd01661a2c2ff86130c2200cc0bc8161086229b2017c1d5005d052e63281ef0ce500ce00d806d0066052a102c68b067a177c57641ef8f9630ea019c69700da006c0e680e901660584309843103de1aa40198289057507be00d869700da073490b80e8806702cc0ec86a9110200cc01741e18d162bb20e6ccc71a95044e14282b881d31a2c35580b30c2217fc074811300ba1a2c0bc41138166006c0368113262102761818399072a0272089c26b010103a6059931104d61a2c074911f0d5503a607494b081971c3c9b583bd019503a607480b300364c44135811300da1a2c30981e10862020402e864f067a2bb4716876b0a4611f43f18baf01ce0322074c0e9296107069b0819281d302cc988826b03f2006c059861308624c440f081cd022620dc135806d0d162bb43d393e303de11f40e08e2d010203a43f08053019107be00d806d03bf0cf404041c18166044c41b801b0d162bb43d393e3262207840ef81cd04d601b428d847708fa0204074805100a60f2405e81c083cb024c90341dd80360d9a0eac24504a23aea0e8d0191dba01ec79941c5a0323b740438e1482271a2c08986aa838304e40d141999db2406c80e8c991ff9064e178901282c3104c89c8286822701b400d811302971a2c040805d028715fc0678aec82274e2c05940dd92ce0372050ced905823ff2011c31512ce0db200dc0b30d2e006c011892b28ce1a2c31689710daa4dac30391f3292e4c3c2fd89770fbe5674176822503de133c5a6402380361a2c05986072a1618b4a3285ed043a579a00dc01b00460c8c050885681532bec1e38a470785028600d80230646007c0ab80270166525c14e906d27160b4430887890431008e050802303f1028625a8023803602cc0a5839320da008c05082f305fa0f0a050c0b300361a2c0cc949701421e443c491172022050c37d40a1803616ec0a580b320da008c0cc949709864dda011c0b3029641b401182f505fa044a011c0b30296006c83683930d161a5c01182f305fe331c67b80a1133208c43558d55150a064c2a48634804702cc0a59089003641b41c9868b0b7607040e886ff03a6071467580232156058c054816103424c3c88e95328383006c0a5868b03821e4435541c18b7602cc0cc9497202248cc00b802908ca07ac171926513be06820a5c14b03331a2c9b5414b80361a5c495814b01661844a4b90110327215c919414b81661844a4b868b053a4e2c1688789222e40449f181438712009c8fa40e5829603940a190211f7502d663780b518e1062e28f8b8082cf00fc01d8d7082c32a4c588809082970b0c2458fc2828716542c68fb881cb16742cc85911f89037640582be81ab386471b8e3506ee36d2066c315135a079a055c6611c7d02a639e86ff046241640fd86d081330a7c71f409598e631c43e28c3e812348c494a830e80670adc61d402f97a22f0c1a88bca8047017402a85a70679006e054801b0066008c261813a804702a400d80330d161c3c5a78023012202cc02185870062025404c81e5005200ba04ac023262100ce00d81390046006c345936b016602a4021858700660b641b481368067008c05480b30086161c00d8091006604dc772885700aa01bc0c2802e8067008c34583d306d900be05980430d164dac308949706c60a54189861d029602f2011c01b015204dc261868b0166024430983d3003604e409b86a903c2077c0e680a91dca215c02a88db27be0cf401980e50c3a1dac3fa814280371a2c9b580b3012218440549497005e006c2d08857012a3d6c018870f003202ac15388dd06c60a543a0831303ca45c43ef87eb27c6008c366847708f208140c98500815702cc017801b0122184404a8f5b0d160f4c1a540198032545a04ac0a90036215c05985a10d1602443089497012a0b8c0558363052a05ec8f381f88157006c04880952c0602cc46b80a90c263b940fc9317034609dc2e380af07020c0204cc2d90d161c3c1e080eb26d652d49188611262223c426d80dc803702cc00d82d9005e02a402185870d164dac1b481f8803700bc05480b30086161c3458095006207940168023003602648c3936680631cf41978030812b00bc34583d3177d00be34580b3012202a434b81cd03be0784354892b07a6033441688572466059c0178311006500be345936b08fa035404a93e303ba0be4182802f0ed652d405540cd8166525c04886110d161a5c49580a9019a05843f98857246605e40c5866900aa0e54148418b819a) (ReplayFast.packedGroup 6 0x164c6c74117882638dc0698e3c821700ec70c40dba7c617fc21885bb0712476c26281910a01032e209816116221024262831c816f2efc2a68b6f07160adc05b40c394ce2eca05dc5031b1102be31d8157294a104204ecb850dae2d1200cc0192a163b92036c4430a3a146c9f186aa80333b9400c826b0d5e1a3ca6b86b30bfe01b42dd85511a1e0e22036c01b04d601b435980190c22259cab4826b0d661abc34785ff29ae16ec2a88389016a33242c88cd280db3b9400c826b0d5e1a3c35986110bfe535c2dd96110aa20d341c4836d05f60b8a00cc0191dc900c60e38b848033006c00c887b04d61acc2ed8613004e00c4330903520663cfc77490030c4a012c01d8417234100c600c803104d61acc00d861112ce55a413586b30c2610c40b08c6118ca1f04631403181963b94018801b057650cc64280aa80631acc30880dd1dc90066065801b015e01b435980190dd22c440188117263a3394ab4809d032a065c27480bb0695027605a922b199100c617d830707860c2c00d829b0571006635985ff015e006c00c90ad28460ecc01840199dca02bc1dc83b32462508c35986110bfe535c00d95690032078c7ad80eb013a484c76a4019815e0ee41d9923128461acc2ff8613003601b4ab480190572299c5a682dd081a132c20982010086030c3308e1905523ba2061c6b30c2602d49158e190552030a036c31512ce1b8c30886b304d61fcc856863b246e01b2057c0af0e5e1cc46428d0e815f02bc065c26b1dc902ce3dd87b505ea1b843a940af9dca1acc2ff801b28460afc08b803106da0e6c15d406d8822138c206403183920884825843503b6036c5a640298b5a554a00ec28f16b9006e00e80b300361a5c03681cd005205dc0fc868b0062006c34b806d039a00a4065810a80630074345802902161c3c059801b0d2e01b40e681770c0e0f0c1978327066648dc853959d003a1a2c014810b0e1e02cc00d869700da07349b5866702ee0f1c1e183270c0e0cbc91b833309f64acc13b80af00de063c0c38bc10062178a085c0b3003a00a400d869700da0734345936b02ee07e4a5a8225264e35f433384fb126e1d445e48f7f05b2104c08581751c2d044e1a683d281d3097c2a740e38c86038a073c243120d039628e849681af093c16240a185fe0282069c55b0e4d0326213838c8163109c3e840ad88422c2a054c3171009028618480b0810311748c9402b805638a2019c0d302c500c609880a8805700ac3758d7d005f094464c401d8d2e01b400d81cd01661a2c074801d006600bc3ef8081008e184c364929123d200c4a8040818036007434b806d039a03a401787df0d162bb446e803301c900be04080b3003a00cc34b806d00360734074878f036a0284056808100661a5c036801b039a007407480c9005e1c1c0fc402f80360204019869700da073400e80a101d200bc064878f067a064c21882d70dea05ba064c73d0dfe1f6c19b8a0120b207ec367408180da006c34b81cd01d2007434580b3006602849b5878f010202b6948854303f10206036801b005e00cc0408431038102a608e8e8881031a5c036801b039a03a400e87db0e5e1a2c059802f00661e3c0b080811f2e2ce4364888123d218f405688d703d6011c2188139105a2ccc594835116850276049849b064202f2017c68b0036007434b806d039a03a435480b30c2600cc04e81d901423e5c4408161086200ba050c01b00da00cc040409d8d16006c00e80b30d2e01b40e680e9054e1aa430980330f0a10c4716808100ba02843ed8aec806702cc135869700da006c0e680e9003a1e2c34580330fbe0eec04e86c9256647a415880c0813b0074019869700da006c0e680e90fbe0782019c0b304d600a414582ba805301b400d80278af6389a00ec69700da006c0e680e9016600748e2821d00da006c059801d2452020200ec01b0d2e01b40e680e9003a027402e83230225007604e801d016600cc19180170052009c83680a8804f0c8c013869700da006c0e680e90f1202cc34585ff26d614e2050cb9b01922ebc9f182f7035a0794073409d81661a5c036801b039a03a404e805d0256028406b412b80361a5c03681cd01d20274089c2050166035e00e80d711ba1a2c072c431032600c49b040d78d1609ac145812a813b01b400d809d0101028634585ff0c2205e204ec0330d2e01b400d81cd01d2007446e80b302c210c4050809d26c20b5c158821b02de14dc3718796813b1a2c2ff861114da05e2019c06d00360204059826b003a1a5c036801b039a03a434581610862028401981990e1e0ac4af44033803a1a5c036801b039a03a404e930f0066056c15886ce8067006c34b806d039a03a400e80b302c20284218826b11ba044c064401d81ae1a5c036801b039a03a4059803301ca017400e83230c5100ce06b869700da006c0e680e900660c8c02e816b03a100ce0a5806d003610c40408033032506d617d830b046100ce34b806d00360734074803301ae06d41429360836b1c4c00e87968297035c345936b016609ac34b806d003607340a5828b0c160afc0ff8b5f044206d20a5c01b00da074400d80b3006609ac218806d02c202840cc8697039a03a449d80d7029616bc175414b85ae052c36382ba8333079c18a936081af02cc06b92c30166035c8e292290d2e01b400d81cd01d2))) (q (ReplayFast.packedGroup 6 0x25ac614835718e1034e0428d90818f008c00d80c1810a37b2011c0231c6e008c6c180230182006c0438697198e3874727803b1c1a3744669861f039637ec13b82028047052c01187a10f7e006c1d6829d04f6055ca198c4b0fe60a7413d957317f5010622c868504f6034a015c8bf1265008e0118e09004635fc060802300361efc0a587a105a200ac06d94bf018e0102015c7bf00aa00aa06dc431050e31941cf956912d62cd2069d57f227d00aea6894c907721eec62590bf005630dc0578351065a3072063d5f304a21a147ed8f890a220cfc08c81f68117565c45e40419c32008e0a587a10036164401180410b76022a04dc0550b2211643d088ab11464f8448288b90c4644fc208843b045d0106011814b01821efc00d80410f7650cc0a88a3d010e431c28188a316ad022e3df83ad02550106011814b01821e842c88c730082021c2c890c71b02506c47584ba8083116402a830102de429c311846304ee104c35f89270816240409e84b9119a15c2015d3df262e249c5c4818f18960dbc1aa8c8923b230da011c17b01821efc00d81630182008c06d804101a6052c3d0806302ca00ac0458825123616443d08d810a061dfc45e89310a0a1f5c3ea848707521cfa015c59118e609440c9802b16ae319445284f709ea13a426e881115a6321c6348c6b00c2026c063832480571efc20a802a83274f7c2af8b8881b7036c0bdc14b0b221e8406087bf0036058c94c417987ee4c5a06dc14b0182006c3d087bf1c36036c1e88abb1c2e05dea19931681b71424342859108b21e8406d907b26a209dc46588fd262e15ac85c938c82df4f8431183008047008c6bb8023029616440608d7908b252fc6bd8d850d0a0f3c20d92c90a2235ca0b1c7bb28664c92011c01b02de008c0b183cf24d236b42208dc482eb1d7c5f941638036052c0b187a10b2216ec639839f1b8e0cfc614402382de008c0178df88047058c01182411932382a011c14b01821efc00d81750f760e7cab487b512d650cc18181510dc21bbc9d886b306da28f431d80231c1e07642188bae82eb16443d08c731c1612cc0989097171222a49ef85f32925058e0a587a10f7e006c0b1416f8036052c3d087bf1be638140b1c26b02171d7c085415b825a45a484c822a8297052c0ad801b02bf021c6c4415b803638f40ad815f003636240d9801b04a2058c9348dbe82c7069c4f4881710ba08fc6eb415f82b6057c00d8e1282bf164400d8d8900363804128826b0b762f9a0adc01b1c4636240178e4682af2fecab48bf4825731ccab48c3e818303047724117811a1f0a060c1171afe045c060812b1b06006c3df829d05a200646c483d70f4216443df8d710b760b5463983a3181d04ae08b87bf053a0b4400c8d76822f03043df829d05a2006408b812b1bee055c782801b0c3e3cf20abc7bf053a0b4400c814b07ae36d413189e9102e21748ba414b803638f2095ce19022f0304866801b0f7e0a7416880190b22045c3d0812b00f619c2095c2410ebe4a6208bc01b1c02006c6d283d704c636fc90f8dd681d72fcc15f80eb1895034e20d853502bd033601c82630d1103060668d7f019a38dc71a80cd1c321efc14e82d1003203046fb40cd81a635ec6c08d830a120f3c3df829d05a200646bb801b1ade03346c440eb86ca2f8c60e40dba6a2523a069c7bf053a0b4400c807b1b26365c6cf80c11b39033622e81a70d0a09fc12591828183098c64c40bf8f822fc205dc17b05d102de5f787c917a502be33980af0fa61f2c64340af8ce6312c3e38c46813b20b404e401980323b92055c1330b7633ac07982d906b1024e26284088033006c00c896b018202ec05780430266006c060826b0156033404981bd01e642ba049c0430f221e2413580dd21824f8c05b8133215e024c24f80eb017d02de15f81d9016d033666480cb992601ec64d40af8032006c06080bb25861e443c4826b12d602ac06986ad019a111c34690c101b624e40f393292656086c82580cb015e0b5c0e7811717ee3be413f8e6a815f02bc218411780f63694a4c8d9e821709445f940db857e02dc110890281a7006c00c80c101764b0c05587910f1209ac4b582a70bfe037426690c1016e0ee40ad80db021614ac7738ee119f2034a085ce190bb61e4400d8e39150a045c128856881b7006c13580c1054e17fc1dc815b0bb64b0c06d852b1af6106c0b383e3110e229c5ab8d8281b71e443c4801b00f6326c6d28d9f1b42034e06d80d2818309ac303822329824b74ae582b9233e030205dc26b003202ec06ad1c5166e1c743b187968177006406a80ab003625ac0a5937b0176386447b83cf0256042c6e687171e6e3cd42938f3c817748ac05d414b84d6006c4b582bf0576086c13b80f3053647649c285890176052c095cee71dc23a2c19f87a1186d02ee0958ef31af602ec45184630836361205dc12b017503560ab8019003605bc46e80ab02c6386406a81751dce09fc73341759b9a38d42c98e3c82df006400d826b02ae0aec15f893b04ee02ac06ac1631afe058c70c8e391b9a035408d8f9481ab0f3c71b8e351c7a0354a6384590d0a254c957416382de35ec6c08d851ae2058c6c4416f80f636946ce8da11b1a365c0b1c41b27b5055e0ab801882b7186c825920682af1844055816b0b7d052e085843e825701ec6d28d9d1b2e) (q (ReplayFast.packedGroup 6 0x51c203ac1f900ea22d404c4075885a516421681f901423b942d080990c4e1d2c2e380b709464f141d89121225217e400a80f7202208eca5a9247030a064403a876d267d02de04c86270b423b946da80b7085a030c24c80c105f203dc23740c38c4e168477280b7225203dc060d4b51afe389c71a8e3d0a124d5c4079168816f096c1308eb0814338340508e36816b09dc06b40b3883e4c5c4c490a51a9902be21380ef099645da050c0871b05027e3cd86210c2a0fc204ec68d0d1e11ea018c02f0f7e006c01880a112d6027405780951dca1e8406192df0f2215342a586e717124714634809f05ce3072057c01b0f7e02844b58031016d027601880b50f7e00bc05080b300620bc43d0801b12d614cc1168bbb013a321c32686530cae320c63d8c65083e4fca04ec7a10f7e027405783f327e65252059c01b0b2202a43d08031012902860188697198e00bc3df801b0166030446380a1016f164463987a1012902ce0188591016e1e840fc801b015216ec00d80a9005e1efc29980b3045a0354ab48c8917761dfcac140d59dca1efc00d8163190902fe3528d7c816702cc06d8c88816f00c405ac01b012b057c70940318b2200bc3df801b0062025406080b518e61e844e940b5a8aa172a04ac0310b2200bc3df801b016e1e8405485cb0a6602544b587890a9a2e2405a943b183a0d6c08540b580361efc4b5802f189602d40ba86a913120ebc02f40b586d6312a04ac02f0f7e14cc00d80950f7655a405a4095805e1efc2e585330d2e331c64480db190a254404a82af05d64c5c000805f010a055a04ac02f00361acc35780950d1e0bac000825d24ee107ca678b8f24f102de018801b13a502563df80be8063164434b8cc7005e1efc00d80950f4200c40608c73016e035496f87910a9a152c5c491c521820b9c61b835b1839035605b801b0f7e00bc06086050a66143c21692b5014212a42758a270cf2466c17387670566307461b8351189502de05b802e806302543d08591003602a42dd80950f42006c3df8591015200c44b5802f043214cc06a819528762e2460e835b26f630da06ac7a10f7e035464383db00361a5c625831f01ba31ec0758c8314ce412c15e40eb8e02173432285f081bb1e8435480ea81ab24ec46e82bf0d5202ba018c7bf003600c4ab4875f016609ac06a4031991200bc3df853301b632141dc819500620dd460e94a3241a459c16f40db87b60c5427c84eb09be30745698c6918d61c2c45b40a98f7e31ccab4896b023d0276059831509f213ac26f8c1d15a631a40548c6a812b00bc00d809d0129030e01786050f7e006c10c850f085a1354275866f0cf24e6c5de40b7918e0286302850f085a13ac8d787330cdd0276a2a80c7297e07cc06d40958b221efc00d80b7012a25ac05085bb0d52006c3df896b005e1a5c6638219018e02bc72a809d0772063c15994d12c0218fc5d9409d815e006c06182ad20960b5c8da84e907e2005403a81890139030e06182bc815f13ac27a83e881431aa413587bf18da028418a893b181e2ec40dc8e00814331bc05782b328762ec483b8c0e812b164400d80950b76028206ac7bf00360352050c591016e09ac12080a081ab32143dd80b5a8663c32050c01b01b5025634b8cc70f7e0254ab483b9076602d439780a1018d02563df8094816f04ac2dd87bf005e1a5c663801b01ba03540b581f3018e0c4ca7187970dbe1c4c05083b9016d04ae3df802f0036037406a81f317cd035696180d481bb1efc35986130c1e03740f980bf97de02fc0ba4095812a047e0598b1681ff375c288864881b736247238e01026212cc01c94da818f583c6c440a1814234a2060c76912d6231a05bc7bf016e05d203fc25101fd00be0178e37005e360c04280231bce00be017802303f100be017802300fe031c06d80c10255042e98e8c368183006c71e800108b21e842ca8f5d01820904135810b023e3a2c758955b225657ea08fc03b00c2203c45c95bf0add042e09e8141124e3e4a060cf5d003638f422c87a1075e16543df875f0182042c7458511028215bc08f88cb273e20e45a58bd7192a15341b08c4c82171efc3d0801b0215030600d875f0182310c9cf8ba102820944745411f8ebe2e54573854d0d5e2e8c1a68361173100be06d80c700fe38d401783cf02521dfcad2402f803640940178ee681b701fc70c40c7804601fc6f140c18ebe2fa204dc7690f6a1dac174407f804607e409580db00fe030401187bf0036026c06387a100020ebc0a5826b02ae1eec1cf87692ad225ac17a9273023d055e62582af262e35f20a5c023018201fc06d812b0136031c00083af0f7e006c3d0875f189635f49cf89268137006c04d8ea88257008c175411f875e136206dc0c11af5031e00d8d8880ff030401187bf0036172c063807e81b3104ca3840c78b221efc06c80c71b1103662c887bf00be3aa43d0817718e5031e3d08c7302561eec1d28173173d01fe2c887bf01b637b403f8da48183008c063814b02ae07e400d80c1010a026e000806300ba1ea402f8add00aa026c5ab8413083637a49cd8d4d124e4c5c81380d9098a2cec823811f249d026e02a87a1089a164404d4157804605460428dde8137228c04d93e1117209dc3118a3d26b610420a5c0230921031e2c880230f7e006c2e580c701b71e84639812b073e) (ReplayFast.packedGroup 6 0x35ca0d4c3710065036e22f801b1b0e112c06d412b82560602035c45f05a2531403580c703520bac013807b07a2363c6d1953f101e07442c4859708c2162c3308d9f03a6368445a85631b1a364c133916883a70f44285867d087a20f42c088fd1122189444c92190d72002425c879f096d07461e8953f117a228c03d845f05d60744a6c8da10eea1dec4cf8660835301aca6280cb00f6363c33281a91b25064e286824d007249b2035d4c508be36246498d6f1afa35cc28582eb03a6361c2c088910e1a3614035859708c2162c330934f268a360c3a58623097210b40c9821f0ced01ae6b7850b0b0222443868d8511fa0f44406885f104619f422f82eb00962d4c209827f2a3e01ac35e8d77027a05243cf822325a618346c184010b5e16120e9cc931b12531433281bc83a31064a3c41cf84a245a204ecd850c4a1064152405981de01649fe80ef00b20b4404e41c99b0e003c6ba41c19baa142c0e6409d813a107c0cc41bd839235ca07bcd83010a379a04ed4d1124e04f446d809d1b12393c6eb82511ef649d46df409d8772236ca638525089e49d4416813901ee07340de8783013a14f20dec52523ce48aa07bc525262e070498b841f01ee35340d184d5037907362928d871baa157c0e3c68504a20cfc21b953a823f179c10440679cb205e46eb405980ce0b4422f82eb038e01640da813100f6368c6cf82690f06162c284811f0426426c20988c51b1a288c02284ab26ba1a8a0dacd871b061e0c2648213118a288c0e64059836a01620e6ca091b0d071e22f801b018d04be726820b1ba1042e01c82672bc60df2071c66b0215019e16886b508be49d4175806700f6038c02c8d9e81c701ec6c680372752038c6d1406788be0bac35a81c71b0e01640338d8281c701ec6c6845f05d6162c284841f2272364c16a80cd04c6198484d83bf0b8e1dd43ad8c0e813b23145118a0880cf49d46b88d6f08be032c17586b50b16142420f91391aee0b5404e8d8500ce362c1df85c7181e235c9f380e30579019e284858b025e113c3bf81fd27fe1e8446288bd120a234445c87d50ade192c03386be813b453c04e824108fe175c8ba41c9835235da0e3c7830cfa113c35a8d6f1ae6047402c8d830292456c10941c59b4601ec6c341c180aa01749cd84110842299c36186f505d106f628790a507d10246852841080b3016404841b98e664612048c41f092a492c8c240598842125426385af162201640dc81552b3e02420dcc5af092a131c00a801f142a300a0dac1b5083e2c420dac41f152616bc263918504da18cc973852928a106b622f82ea833306649cd40eb8b16249c09e919511a620f425c88a901d64e6a0d4c50b0d0a57ec125885d086e21ba0ccc0550996131c2774197884e2c420bcc253041503be6bd80ef05a237cc0bc82e0832b109c93f84c700b2064a0bcc03902f2388c09893fb102e217413195cf010a4c5c6ef8e1729420f442938e1c82f30b840bc8150832716bc3a59177076a4b9a0bcccbd08be006c9fe91e12572388470b8e1f050e52f41e8837a81e31dd44cf40ef85a235ec22f808500f6377c65e8d9704a205e46d880430326388c0778e2104d652fc70f80f1050e10c470b92ff20dd03be227825101dd064e22f801b27fa4ae471094bd01dd05e6128845f006e45a40bc880f1c2e223c1e8844b0326388c9d48ca11c423874a5f92d71c3e0124a25419380364ae471094c7252d03c6135805529a246e498b83b9044203c416c90a5067612946a64191806e05e20b8c7a122a90446046803f0a1604440d49163231e05c4414418fa52e203ca0f41898b160a0a0c2c783031905ee28881490cd9055e226815682ef41cc8b44175841e19520b9c039109505be228844d1cd105ae096877b22d21bcc40a843b1ed905a69a7917b2689058e95e83f082bf00e412c806082af11447a040a190464dd2039c07301423842095d2971179030e70989291c1d02fe20f9470814301cc70a80a105ca07e4704812b1c0a35e41348dc70296030c05f414b8232144422683d127a9030e2e0841f07d6030a0a0c733081d04ae0fc8d79025638241348e051c1614243c1858b213622d4373412b9c1235e42268ee51c160bc4284858b0302047c45e8413083222e4a0680be823f1e0c09880d4821736440a08d8e81df082c6e440eb882612ea072c67f29f101ce0728073010e0b946bd40e580e60b9470c4099884249dc5c784a30b72039402d8b0c80e701cc04c80dd810e361a06dc3d12a3502de7148dcf07a253c204cc1f9016e0262060d39b2b2628f205bc0730142171c06080b7085a021c6bb825b018709d45ea40b7818208b404386391aee096c05b40c1808e0304061860d2385030e06184a3271e176c22680871afa35cc1e8958681ab12ec76b82128187171c22680c30826021c6be8d8107a247f2061c0871afa0bc46c084190b16315a060c4731dca011c20f92751a9a4e6c265890f299e171c98b820714ea01d43a78a0111ae497c5b040758ff205a43fb40739c7635fc0fc807500e6097c0508cc50ae636d46e690f92b7501ce03a80a100e63b946bf8e3504be030400180371b6a04c420f84ab143e37342ed958511de41acaca9248818335fc09887830cfe2982039ce3504be01cc1058dcc80eb01d412f822d0bb202de13a8ba880eb01d42108ee51252))))) (q (q (q (ReplayFast.packedGroup 6 0x360c6c284a30b7635cca9288ef089207362468d76815b35f47168db3015a074c6fa40ad962a042a052c2d100ce034c3a194c5039a07cc05282d1015a0f4413e81f78cfa09546fd8dc50f9e36b2056c67d0ae632c405641f385a2019ca6280d3039a19f464980ad1ae205040f5c3d11ae6023408a80130f8601242ae41cd9afa06fc13e8df4837f02646e540b3839a06fc05941cd9ba601c408540b39ba202cc72540a584ce00e433e80a500e229843ba877d133e3762052c67d014a06fea92880f2a25029613380390cfa334ca898119015a203c4098a611b724d5c41387750efa023416a85071ca202942e089be81a7117c17580c705a2034c0e292c30af6515404e807b1b2602646c7409d813a35ba069c0c7298a15ec0df81cd00f636840698d930ae636340e9cb15016e45020e6cd6f1b0a106482e41bf819619f405680ea828309f46bb40eb8cfa03ac03d94cd04d2363c6c680c50e4a0cfc2d9880f044650b46d3827722d503ae33e8d6f1ae635c413f833f022a0234129917d20d208f44778d83210e5794aa585a911fa362c3ba86bd077e14ba06fc07b1b45034e03d867d02162c540f08d8c816f176c24240b38232042a056ca45082603aa033c06700b7117c00d8e451c52112c6c0807b010a36746f292b900b5019e72382d11b02019c7228e2900f636740428de50166390c31284190d0a0f4405682511bf24a446db8743018a0d0c72040b3a97e37e4056cdcf0133074ca8940679c5236040428de500f6367422582d10e86016e72085e3016d00d602c805b27fa117c175845f003607ac01a8d6f1b46107c93a83eb04aa1c9201ac1eb00f6117c00d841f24ea49dc251898923f616ec1f58d71002a00d45c78d831ae635dc205840d011a132c32e840305aa045406f9531134d016e168805903d602b4033805b01320174a6781cc8133034c0df405b80b6019e0df9149013206b4059841f24ee005403389890bb6128c5c7801722922c341af8109028239648a08dbe828322b422f800f228236aa04cc41f07d6533404c80b31b1a36946d08da32382364a04cc141013236346d28da30c06369a0f7c269018906fe6498d6f00ba06fc0e68d86837f362422f8697039205046c285dd262e02d46bb40ad88be0b4402c81eb00c602b4175807b00b6361a056c06308be01640f582eb00f602b46c291fb1b06362433e91491ae235cc046841f07d635dc132811520be43744d340ad85a247ec6c18d89229235c4649842108e602b46bb9277094602648a585bb171e15446c581bf161a1d842c887a1182507ae0f781eb27fa36720f7cd8103de391493a8db703d6367404289271bca04f40a98e411b9e3dec1268aa71bf107be7238d8108be49d46db807b1b3a003c6f288db1c82249c4b48dce83d701ec6c041e7abf614448bf41e580ba168c28c902f078a2b0454a869103ca04d42519473209a48f493541e58946494468e8b0c83c7412400a912f097a128c2dd83f1151244f422186930d221544935871b0a621e520f0c57324d1077609e906b2142335a0edc05d0a320dfc35381d9079a0ba49098159091e1eda0ecc5a32811074e83995fa837306e406441d1aa4a23ba075d04d01d617e43048a23202222acaa190ba81d7413409985f90c12404407541cda4ee107c4c48b8f0c1e54a20a0c4211a9a18ac318805d299e02b48fc939b208a11cc02a94d129920ee411386950626145c2dd81bf179103ae258904d24fa155a02dd277083e26242dd8b8f00b5019e39a814080b717f430784a300b64c2c93c405980b2117c075801b1c2235e46e3850b023607c40fc806711b65284703827707a2112c12a867f252e460c40780ef800a0182033c0591af238140758dc70236142c22f801b1c223834226858b00ce381c1e882550cfe4a5c964880f0826018401a85e880cf01647068e0503e2371c03392751b5d03ae02c8d791c26113c0958dc680d7011c9c8916509ae0fb2033c44d01d50166077805900d60b440e9844b00ce036c0a641b7810a361420c9518829b017c042845f003604ba06dc4bd05164ae4897845f0036112c09781b701b614c4a6140db8a4a157c25e92b9298e112c1e8814d03a2036a0a6d2b9298e4c9c25e904900a2117c00d8cdb029a10d492d41b788be006c0d1c273293905362258e5303b2396a097cd7302f2361a033c1d300d6117c033800113a5019e0e9806b05a206dc22583d1029a019c3a194c70a4a157c0e682690f2604ba0a6c1b70e8614942af814d04a2068c7008e4f1bae00e49fd858b019a072c40b880f102a397413b884928ae425c1df867b29b20af43ba820d0471068e22581db03b905361359139238a4a4427884e9027213b40cd81a324560d1c0a68b6883b7112c9fd880f03b6077e9ee8dd083bb04ac6e241db87a200e429341d988324ffa0dbc44b07a236246b9811d0a1606f40bc92ad23fe361c0048891036e512c6c240f18a12521429e80f11b15074e0358d7d03a60a4c0eac45f003638bc95c94bd02f2372a0e9cd7d298a38c40e3cdcb0257046c28581c681b705e46e9406b88be01ac00d857b07a2112c17580db0b12165c230858b0cc204ac03d8d8f1b46367c28586ed0eea4a5c47790d482570f446b78d731b0e360c0b4850b2b15036e22f844b07a2006c06d807b1b1e368c285812a83a310645a040db81b6) (q (ReplayFast.packedGroup 6 0x1641208061101e565c0ef40598b8e054402c81388217117c0178660819700ec20a845f00360f3c0658dd71c6203fe15593168197531c209844f01964c5c6a682770c46553a027c03108be0b4401180d30836006c1ed874301fe36046c490c70e12361402781bc81ff0b44011874317d6117c16880230e86006c063855f00620b4401180d30e86105420d8413089e16bc0858139032203fc2cb8b6c832316bc1df91e7126a067c0aa95c70af505461df92cb09da24d415d8335033d042e22f807b004e02dc6d040d3879e034c0858d8102a2360a0b8c77f01a901661df85c7057e0aec0fd805882a3117c00d958d1b11042e069845f0036157c085814b9c8e39046e790390283144408dc33f04a21a14137410b8076034c22f801b079e042c03d80c70a4e367a085c0d3298e157c01d845f0036042c6eb8e4f03960cfc128844d022f0184137880f046e4f2a085c03b079e042c2938dd08217113c09540d388be006c0858d811b1235cc057811d089e142c06994031b15034e07985af077e06840aa814f01a606f2085c03b0216373c5f582ab2941042e22f801b02161d0c063410b889e01ec3a1812b1b1d03fe0958dd881a709ac1df85b5259624d421a40cb889e071a061c41b016e3612057cd810f3a35c2051c11d0bc501d61608d848047117c0fc803108be0b9422f801b00ea3b94029803107b6028c0118e148147117c00d80751dca014c7068d790f1e371cb0886e7162a023422f801b1c2600c41e787c280a74b5c46c94a100a63f6203ac45f0036384c0188e0b1dca028c706858b0a1201d470a87a1015e104c2f98d4d27364c5c31184b904ee454a057c0c31c1501d622f801b1c26382c0518ee5197200c41ed82d10196104c2f982971a9a4c5c3a580af0b8e18c453a80748197382c22f801b1c26028c70680c39af2371c018803b023612ec06a88a50eea2044442806107c609042ed86b28147117c772844f006235e401d83db11b64b5c0a98e0721c601240518e1529264f6c45288a31b5e221444783e107fa16bc079848109720684280941d0b09028e22f8ee525ae014c01883db11b6438c952815319720b442da8a75276e03cc37380a31b8d02de0cb84ac811f1de43408839117223ec924856d1166023c26040b58f1e211c2dc86af29ae3ec42a885d30aa502ce00d94bf005e4bc477a8efb1d6e1a140f38e96815b0cfc12984328133144499d405981e64e1414d404f84d6088c93f8607221900c601880591c16117c6bc804f03f2026400d80671c2238346e380b300623814056804700b249dc70540ad8062117c0fc804f00b2382c04c8dc700ce383400d8e111af237c405680b38296381a056c03108be026400d8e110d6a013c7029317016a030a04cc0311c0a01647058099015a4b0c70840ad813200c4709845f03f2013c6bc8e051972016470582d10cfa02b470680b31c0e128c2dd848d03a2371a059c03100b2382c70285dd013102b613480ac813300c47098d791be202646e340ad889e117c0fc88d9294249543cf82770dce44d49a480c4814b1d44269406780ba1464a50831b11b1013e01881f0806b47b452c403180b200c470d8cbd08be0b446bd804f010a01ec6ef8d97006a006c52a92b9296a388409e8e1d1b920ee412a8f7b218a36c201ac45f1c2e00d41438e1f00f6365c0428ddf08960f4471186250d0a1d0c70e8dc90a2247fc964889111fa541a01ac07b1b2e02146ef844b07a232f48f08e23006a52fc71087431c3a1ca46e44035806a37ca027c03100b2386c1688d7b070e0544a6883b9218a06446d8403d8b2205c201ac0991b91004e0098dd28063016401a806705a200c422f801b007a017c05680851b0e013c33f83d1014a35cc0f280f7036e499c45140ad807a0e3c02f40a5809e0a2c0fa9049002a10b4257404f835a00f622f801b03c6117c00d81c5009e078401e807b1b1a368433f8255162a042c51980b71b2500f622f804f0af60784065844b07a2006c0e28d6f1b0a35c402580a51b06128c2dd8d730a22023433f9297007a23bc0e640a588be07846b88d850036032c0e285190b5219fc6b9808d007a35dc54884a3229651cc246810922120774477403d807a179c429404f88be006c0e2857b009e01ec0528d9f23ba363433f8255015a363a052c07b0b5249540d88d8d0cc219fc2d9404f87a235bc02591dd1ae605046b8808d007a51d4429403180b200d4033845f01a600c402f804f13a500c601a805900ce034c16880a50062362472c92c30e86380472781e11b7e093407f403180b200d4052806701a6531416881bf03a600c40f0811725861d0c0f580b30d0a0f440f984190c4a0d0c38141f39bfa374c12687ce8167327c342890d0165045e0f083d10e8639347298dbd0d0a10643128343162a375411a80c48063117c168811725861d0c25f81eb0062380c04c8dd883d737ec04c8dd0822f0b443a18e4d03d636f41e88b15022e37520f5c2d103c1074e0df8d87258635dc0f081eb1ae106fe6be8e2f258606fc6fa40b387a236a46dd8dc10a22106491040a580ce034c1688743014a36247188e4f0cfe095405981e11b7d02ce6eb80ad8ca20312052c2d100ce034c3a1867d014a078405681d301660f440f0867d03ee12142ed8269299a1a7451988ef1b5254946dc40b38cfa02ca0e9c67d1926) (ReplayFast.packedGroup 6 0x9ca628d77010a039c6c24085802600c4043808528aa35ea042c013006201c40438d7700b6117c00d802707a253146c091bf00f7004c018808725ed01c602d801300e235f202dc45f00b6004c369803080b7004c01880dd00b6117c00d801300620a7405f4071810e00c202dc01300831c1401840338a120102017c77b031900662dd8133218a129c07992690086268405c819b005a0e5c01940138032117c009829d05c9006622f801b0032009e04a829d002500660138019005e004c043845f0036531414e8ee500a6360c6b98511079e016c6b880cb25f9016eb0892690f1e02aa027d1ff112100be22f805f03f20bac0d2838e804f117c00d8019298a1a5c66383db079e004c14e8089010e07e48638c91191a36046b9879d015e142c08e80f3004e360c2c5817120f603540c48d8b0d021a0c3c084830b8e1b7441a80e1159d009e22f829d03f203cc3138ee50b5e054c96b94a1254a0684b0493b7004200549c28d2b053e02f42cb8ade8033117c009829d003207e2011c10d00e10066009829d08be006c04a8013053a117c00d80191dca014c0438d831ae64c5c13b844f079e091434280988033004c14e83f308be006c0438ee5124e236c6488c8d1b0204f46c18d73298e028c06c858b089e0f3c25d818901aa4b2445288a3090e120c0474013804600c4009801907b60f3c02f808508be0bac6b98d7d218e043c225800113a6006c14590491b0e012474e813d067e19fc5f691011122229407b83ff0c464c1c55a859d08c5006616880310046004c00c845f05d64ff44e9844f262e09dca6783cf004e02146b981c9021e0cfc342910103b603da013cd750872370a012d5972301006600980230062117c01382eb004a3a8400c80f727fa11340a6401988be274c0008018804f004c22f82eb0026008c018845f004e006c0278d811c8a00bc02d404f8062008c0098027009e117c00d808527fa04bc2258d7c809f117c00d8d751bd6017c017c06500aa0c62013cea108be274c0008019004b37940428d808033113c1e78019010a35cc6be850b067e1a14493843d027a3b4a00ccd751bda164c6e140138026013c011803108be0b4400c8d731b060cfc2268511004a35bc0a480271b12006c6c382530cfe2284420885f27a6041a013c511089a1a1413f88a1104621040bd40259b0611346b983db079e117c01284130836431c6c293fd1a9a4c5c0598d890c4609dca968d86804b35cc6c18511089a0cfc1e780251b0e094c33f93d5013a032a012cd830a22113464983db079e117c00d80b31b12361434290fd2592220c2c8952f1b1617d46bb401980d2009c01280df004e009420d809100d2117c00d802f00f6542c3c78018805f024401d8251016e018440b885d005e432c6c7402f8c3e031a012c41b00d200ec22f802f1baa03fc012402f812201a422f801b005e02dca5f807b9caa030c6e940278122117c03d8777004e09ac12885690bb6211c00c407b812201a401d845f00f602dc05a8dd51c9a113428881cb067e094408b40b5812200ec13580d3019237441288061102202d44528b571bb1034e135845f003600ec727825100c215a440885db114a211c5ab8e5c819352fc13580910b76113c01d83db08be072c19f8251023609dc28393170e5610c411440c3889e050472540b78122117c6ff8dfb1b8a006c22685110236380203dc09100d204fc0178dd51ca6187c25e8e58805f006c017807a81230464038407b9caa187c6e9402f80360f6c978802f1cba187c6ec4027858204fcb0240138062008c0098069009e0f3c1688c91191a35cc013833f04a619fc32c8d77012235f422587431ade01ec0258643044602740b380cb1ae203ac9ea808d1b12144c28a8345148e06ac85f8214813b584467590c50eea0b4c1d394ff06f1024603482531ae60cfc0138c9311b6032403dc67f00ea2bbc7b5909e804f0f6c22f84130836431c0dc8d848027013c011803108be0b440098dd51b0e00ec0e582772942368c3bb827f083602da009c5a90a320f6c22f801b20fa1d0c009826b0122031c061807b004e0d0404e40c3882603d4143407b87b6117c160825100f6190c3958d8f08624304a95409184d6117c00d85a90a322a542fa81d90d4e03242638155029e313c21a87b713a21a3c1e681870d62007c04882b480271d0c83e80130e5a35da009c45f00361d0c83e83cf04961c9400980c7018615ec03d804b070635ca009c5a90a322a5422f801b0e8641f406583cf0e4a0324069841b063236ec024801281a701d409f85eb1b1209fc94140cba99a35cc08a8d708187085c6b8408b8cfe4a5ca40405982262f32027c0310046013c04582d100b2030c065806901bd032e0b7812e818700c4011804f05a2022c02c81b50062008c02782d10116016403480c31cb24ff406d81d4818700c401180691c9a11340e0408b9b0201a4722405988be1d0c2d780c30836105402c808b027220b43cc846107ce1982061c7771ade114409740b79cb20094a338e528117022c0348c931afa06546c2408b804a336c0ca8e5280b3106c22f805900d2030c6be4059804a02dc729404f8062117c168802301a6106c00d804f00b236046c48d731b06361408e858b011603c202cc45f0036157c0a5845f0036034c06580c701a6157c065845f0036055c01d83db0216))) (q (ReplayFast.packedGroup 6 0x706488945f07f2030a0d2c1a5016206fe00d81b58b8a053a0d2c0b1003606940d7c5ab029d0696058801b034a06d40d793c1036106d60d280b100360fcc0d5807700f20534488842f018637720d2c0b1003606940d581af829a104c2118e2b1bc2357c71441ab803616dc0a741a58162006c1f9814d029e244421785b7018606d20cfd4670eea1dec73086ea82d709840b54169858e1dda058c1690162067c70e407d80fa38120cfc89d01a502c60b48db10162385c22b83d11c42067c70d85091af600dc0d2419f9f36034a0b4c169033e06ac708419f816205a471780d700c6361ca6e8077242a394a0b4c16900f205a405881bf033e06bc0b480630b4a07046d794dd1aba36ea0e0c0770382382c6ae8e0f082e09a4a5c41c180c653740348d5d1bd1067e0cf8168835f05a403c81690162067c0d781bf9c0e01a40d8c0771bc106be0d781b11b5d06deaf78e0e83630fe470782db111a20640f741af80c601a43bb8413037601a422b803b079e4ccc03b8de71bca14240d2c12d031d067e0d780a282d3021c0588d7d1ae2067c6c185a51b0205a48838d7482d316ac0d2888f2222048c24491cb02d222246c59097251106962d588832222472a0cfcf9b1b0219fc0d841918cfe095437940b18322067c05880f180ee4eb42e28dde816306dc0cf8191016203c46de8e45260637fc72985eb049a070a078c191036e067c05881bf01ea06940788267038606320d2c5db034a57fa0dfc19100d206ec0c88069016206dc03181bf04ce17bc0e181d6837f01dc6ed41b7a782067e06982e501a6035c0c880630a590646a2f8086816302c40c8819f16ea042c03c81b6837b4aa472141b79b5e06dca338e0f0bca4f042388e0a836f36bc0de85c527d206dc9e08e0a837b01dc6ee41b7825a00ec1e7867f04aa507c0e1880f0bca2bac7fc419f81621ff20c8c0b1010e06440cf8e0528fa01f46ef419fa8fa067ca3e8423276619fc0db9487037a01f46d541bd8912108c9d98467049201f46f48de71bde179451641b7879e37746d78e150246122494488bd11822bac4438e0d22c6519c2f28e0e836b35e403e8d74832302c40c88086833f37ac03e8e10832351f49e081911bc902c614e86f7016206d42119343033e06dc0dcc0771bbd06de0db819f037206ee03b8daa837352dca7285e508e106de0da81b7033d02c611180b0836f018c21193331c8a386c03481d6836b067c0d7c0fd0619067e0d7819f1ae235ec6c384230cfe06c42338d8283630f3c5758883117a458c8d485e51aea57bc6c2419f835e035c06980c90cfe06c406a9467098e02d42f291631116288c0cf80ab258e04f48c780b6836312241e780d9053a0b445758883117a458c8e5886d0bca104c05595c3016906be04393c11b01065e37787612a91030e34580c3032d06360c68e0a823f283c93092b281870864aa48b6b261d02fe05f811f018506b622d8178835701e46c34181a13206020d2c425152618b491190810cdd06864628a232311067e3bd869a833701f46d741978d16508420286aa832b2bb43dc815706062a220c8c07d1c15063603c8d8081f30a741d5878302522c0458780f9160d06262128a5c813f0c4c04f4187a0ca48b202fcde100be37a20bdc883278d05de025940482e303f4043416fa43a1e0cab3406b8e6a01aa04fc047013d046620b915e80ff046403f4071882e01c20abc4432829055622a94e882a326e400d414f88d6006a0a6c4690035052e22a82a28293117413c414183d247240f6413f8136525209cc67d04d2446a08ec10d1b55046e49f86ac8023001c008411780f2382a08ac7f70eda1fe2088cdad1bf637fc6fa8e03025a142477e93571179043e03c80a2821b09340bb9202821701e470841078c3e02da07fc0791bb903f606b806901a503de03c8e0e81eb01e46d740f180f237c2075c5e5137a2214b0683df0eea03f2073c07d1af1020612580808063176c0184081834e0202009c01311ed038600985d881bf004c33a40dd802643e206dc013198903660098cc881af004c71d40d5802638da069c0131c3103260098db4818f004c71e40c380263e6205fc0131e9102e60098f88816f004c6e640b5802638e2059c0131c4d02be0098e348157004c71f40a98026378a051c0131c1102760098df6812b004c6cd408f8f4202a2044c07110aa0a849d34087802635fa042c27f23fe1b042b3937480f71794849888b14462be2038c5e52695017e22a8ddb04f2364202ac1af0639010601b81ca807b12240884031853251b40dd4027973e3c546394013802601040098031010e01c46c1801300620a7402a8d81007a022402f8d730a2235f422583d1191e009c0f084450dcd01c601e801300620a7422f8ee50112017c0a994a12c1201546c088d900ce3f6202ac03d1afa112c02a8026807b004c018829d08be3b94013931704ee00f44948d8501ae35dc023807124ee3602038c071004e360c22680558d2e04ba01ec0711b06117c0098031053a35cc2888055004e1a5c6c4867d007a01ca038c0130062022446d8d7480b719fc8c440298a3e00a2013c013006203740098031010e35ec042802725863602013c013006201c4043808500b6117c00d802707a2531403d808f1b0a1894abe408f802600c404384fb1af50216009803100e2021c22f805b0036) (q (ReplayFast.packedGroup 6 0x18ca3e80190a4e38a2020c04f002a36cc211804080bf005402f804f247203c470b404f802a013c03a80851c4248e46de408580ea021491c81b900ea021491c8e1d006e018c04b80191c35025e33e945711de04e2042c075002a017e02f8db080f310a48814075806e025c031804f00f20214160807500ee047204bc075009e5392042c1b100eb00dc027807500f3018c08794dd021501d6027801500ea03d40278075021600dc027807501ee01e4706808526ae22f40cb81171c1a155477e8d691c2902162888dc680eb01a40bb404f809600dc031804f103e224c042948b012e037c14e807481bf01e40db40978362013c40f8893006e012c042948b103a018c160841326662ddc03b8de50a1247fa042c085012e06e2042c097009e207c4498037268657bc20994071c3d013e06f8097006e018c0428e1d00ee377c00c93432bde386c2098e1f0a12013ca034085810a03fe03b943f1bcd021601b80790096117403b943f1bba0fe46f486252346522c20b8ddb112222541358885120a251c2ed86ad0cf6021203ad5ef1c1e52b403a40df802a01dca1f8daa812f005491c805f885201069a181ba806f004c0638077287e37b200fd0b1003e00da00ac04128be01dc020801500c637840098ded01fe025c6f581411bb6099c02f80df1bbe04343bb40df8cfa0f446ae8de701be37942b2916880bf37ac6ed826700bd050603b8015012e37ac02081411bbe10a4a708e731bca176c09691408283005403b80131bda025c6f58de101fe0104031877729ba04766f4810d882611b49d98d5d0b6e37bc6f389ed1bc9025e03b80151bc203fc0098ded0096010404b8063021a376c55583411bbe37a40a08f9b03ad04360208015002637b40258097023a377c8d18de9085e043208ec041002a004c6f680970852043623685b7023a379207fc01501fd03f621493bc81bf16dc4af4041802a0c3201bd185216215dc17740318c7e525200ac03700820054711803104fe1a14af7934328be387c2098e17009618944ae4037a51600c602080d3006e006c06380312272471427d8413083e128c05a80b3015e501c4488811039d00c604e80370082034c00d80c701be128c07e803107d103f6a2a80b50036031c131841f029202ca06fc09d0036031c08680ae806f037c02080fd02d2034c01b80af016e128c33e826903de487c40b80d5144649ba01bc03701fa4ea40b4c0df01ad03f606f8013018d037e02080fd0026037c71140fd81fa010471080df8852037a07ec0fd008257bc06f84230852385c82e8e1e81bf440c06f411184aa02c207ec4132206104c06fc04101be4a2c70d40dfa23205a406f80fd022205deaf78e52822304b433e95ef0b8a395c77e88bd275a515c71640fd802657bc72a40dfa232037c07e80130322397207ec0131cb1037e02080df2516388206fd5f1223201042e280fd006e04b406f8097275a1e940884169abe2446472681911ca103f60c88e24808350fc07e827f00810506a45841709fd043e0bb82da81fb0f6c00a943f018d03ce01c80df84ce179c0c38060801f035c00780c68003031c00080b2817f0324020c041016d02f60c0941e8173021c2c980b680fb505c839815e80ab249c059402d84f64c8c00181ca802f01540a04013802a01f4945801b01ae0054016807d0172466400b8013016e02bc059850b07a2115c9ea40b9816e021c134810f102e217400b8013101e41ac05680ae805b02f400bc08700fa00542dd84a3005a4954a39877504d2043c40b8a23002e03cc06f8737017e02e2079c2690a32011c33f8162802f128ca398775085a4f1489085db002e0f64350402d802a128c03e85bb00c603f402280f3217604cc6868d2d20ae3fd4221802d132206a40ce40fd810e09a4087880f20d602dc07e80d4821f03144f240fda412279205ec01b033502c633f929e812719fc97c407d8d6e513c00a405787ba4a2200ac0fd002a51f400d81be802b02c40dc80b1036201f407e81ad016256d414e82cf002a015c03b810f1bd5015e0588169036100562118b11285218b48c58057004200540498971158a4fa40c4874509c219bc39180bc82d302c40d680fd0382018c34b8169084637946f393b31bde09a464c414d882e394a07ec0fd003606940da80fd029a043e05880c3036103f605880fd16ea03f40a680b1038a043c08585c5203e01e40c6846d1c1e104cae9410f821e02c20e2c0b1036301dc07f40fd836250fc07e80b0838301dc05841b1829a02c40dc80630eee06c420b94b6829b05341fc81bf80c63b9405880fd035b0c3405841ab8c7235e2058c0b1287e021a0cdc0d5015e02dc0d680d6832f018c00c40b19af602c40d281aa82f31a2c9c58197033502b60568178835f02dc06e867f04a63f0447c86a0835702c40d581af010e16ac6c38d751b0a17942d88d811b0e362c2cd877b18da31c438d8a70835f02c42d28086835702c46ae80868187006c0a785b70185066e345936b27c641b2061c01b1222517c061414d87f2006a073c3cf22e502c60588d750356039c0e0801a816302c41e78d871b0635d46c0850929ee116c94b40b19f36021a03ec0b1034a02c400d943f033602c400d81af029a2444a2f842f1bbe030c03e41af835602c20cdc19b016206960d7801a833702c40df80b1034a06ac00d8dab0336) (ReplayFast.packedGroup 6 0x1b0c12885db1a9a104c2b440b9802e034c02a80870076049434b941f0172205c4078e9d10ba41ac09e807f016d005e06c80db003e012c04e8a91008e015400b84a307e21804808801b01ae021c09282690cfe037c064923d016e037406a80271929037e00f85b303de02ac40b85b91446058a00bc04b013a011c00f8a9100aa017406c80db01be003c8e2849d244e184c1358016809705940758055010e037c025801b018e000493a810701a5012e00f80eb010e049401c80d7283e205c42e88491446098c07680b50bce012a076c039283e205c42e88491446098c8ee80d30bde012a075c165026a037c043826301920b540908055003e06cc0758afd01da2c9c1d780ab0b72060c59540ed8366059415793170002006c13940eb81920484a12959105be0b9c1938b8705ea1b842ac85a30b7202ac3dc83af08e9037e0b281f881730404145800f020102be91a83d48027004c6d140a58026369204bc0131b2902560098d8e8127004c6cc408f80263672042c0131b2502060098d9080fb004c6b740798026365a03ac0131b3d01ce0098d8c80d7004c6d040638026369a02bc013192d01560098094809f00eca57404b8cfe069c0be401f8026012c06b867f012a007c0698101015e036c027808702e2019401d82550152104c007812705164f9403080b3102e203c40a94571446425c06a8373033e02ac02b86a0809f004c06b80d3012a04040278065010d013e009804f012a104c0cc8286809f004c04a80d302e20402025c01b018e02bc00f80b901a501060418086807f04f402a401f807e035c00d801f01aa031c22c80af009e021a01fc0af007e0324043812d03de205c407885d20d602b405b403f803e02bc00980d5007e021c2aa8509012a02dc02080b327fa031c22c812a8083010406b80b707a2114c9ea404180364a4493a80c7013a064c059403f810e028c01f801b01ae12ac02280d50a1201041f7841f01660f4422981848083155401f801b01ae176c33f80a30036035c13080d50d3a23d484b8efd00e500fe93a80d5018e116428480b307a200fc06b867d0082176c95a8073016a16343d0877b00e9010622c80df014500fe05980c7095648ec94892ab22ce02d411680e1092618945da401f8026025402e80d901b602bc00f80c728ba00fc02084ab2aae012c06b859f22cd012e00980a3012a5174059845507a255ac05b40418026036c04a801f28ba00fc05180b3018e02bc06480870096035c33e82610de602ac2d6804103f1012e00980c901b6025400f945d007e021c05780a3018e04b4059824700fa45a404e84fb02c2497405a40418026115404a826122d2205c407890526ae141c95b879f09f900fe3a18000805344bc145930727fa4bb474e90f50baa0af492c82270c79007e00980af0036035c04a945d01660f44043801f0146098405b850b005202ac3bd8ab1012500a6009801b01ae02dc04380a304c2025406c80db0b5a00fc13b828d051e010406484ab01da48d492f874f014a1404014815303f100a6051801b01ae00a406d94fd0a4246d403585db013a03840b940418052142c00d80d701b645a44898817027a2174a7e92c72a3e1484035809c807f004c0438555016e028c04a801b01ae03741308027281e45ba013c83f107a217440a80ef2669007e00980af016e142c0438095257202a4093801b01ae09543c1833f035e4e242ed91b5019100662a282e8801702bc2358013015e002c7058d9d08d200647148b1300ba1ad400f8e410b8610bc724809b0062390a00fc5ab015d0066a2f80ae80171a140578147138e392413d91071c8244fc47e9087003238a46c08247210a002c47f88932bde4a2c721948b1c350066057947d028d005635a855b0b2a023a009c063004e00546c1803f010a012c00980151aba007c79d80410032361420b8078803300fc07e801880f34534075889080830054009803f003e35f201fc041002a3602013c041002a360401380632472116c0258013002a16dc6bd8d891ae60f3c33e8511112e22449e08d7d16ce043a013c063008200546c080271fba020404293c12766012c00a8413085236146be8d7b280e00fc2f291a6804f004c00a8d890b6e009c81f80970f42012c33e845b002a36146ba93c11afa189435c807100f235ea013c0151b1605142db855b00261e842ca8026810300546b8404b821a012c020811d1bc9012e020806328be38a4025889d1c8205140098e47010203fa08ed43f00c504367cd806281ff018c07f80151b0e010400a810d1b01045e9e08d7c821f40fc6c2410d810a16dc5558015278240fc6bd8d7d1b0a189420b82a4803f108c00f40ff81fe0272085c4170c4a052a07fc0411a3503de72586251c5500ae015941a80eb200444b893111fa01d207acd8b01e355e46be40df8a124a82050cd691b0901060208085802a004c6c4404180c6227400a8d83008205140318015287e35d2020c0850a1200540208d7c812f00546c54085a8be018a03bc67d227d01d635c86450fa9018e00a8086806f0994ae040199af6005600a889d0031005600c8037002a02bc28c85a3094e44141864015802a279202fc41302fd010613f80a10a1900660208063002a03242488019015e00de01b845d009f04ac05b404181fe01dc020804f28be3782020c04100be00ec1e7804f006e)))) (q (q (ReplayFast.packedGroup 6 0xc00084130846017c3ba80790d0a01342c780252b4a2bcc0848127090201f46498d711626538c057404d8eea006c0018001084610bc209803d001e02ec00a807519a638ac07b805d08d62c4c18985890b8613dc274898b0c7e4d3413b8c6712ba2b445258487009a219460b40798036000c6c48e4f1c62049c01d858f0a124a3436c88bd0cf6515a02fc01b0006000421184130096003c05d803d00ae00ac35986af0bb619ec02f8d891c9e38c4ab7894680bf1acc30886af29ae0a74025800f007a015c37b802b0176017c00d80030002324c6c1846b2426009427484dd23de35c202fc01b00060004357867b0d66176c211842f08260a74025800f007a015c37b802b0176251c4458883120a565c03a8cd31c5603dc4c584552275015e00d80031556000201ec01b002f000c44e8000801f006c001800101f648a4836801700ae023c01585db00da00f4039800f2aae56d40bc400f8036000c0078000809701e400dd43f0036031c342805301aa116400f8015013a4b0c043825100a6035401583cf016e024406e85112a7500660198d88802b00641fc80150033037c02980d50036031c00f81b324d203249f680b6802b03f4131804b00d600544e38003024a0064053802a803305fc20b957901250056025806301fa0054345943f0006049402f808f00da169403a815d0b2a038c089833f172e2b5c4cd801880bf4efc2cd877f102a425ca6c806c802b50fc00180fd0096018c02f8075019a02ec05285b70029017e025806b01fa098c02980ed024a4d7c233805f005503f603e804b010d03ee0a880b88097034c0d980fb1b0a227407e804f017208b40d582571b1203fc6be80b91b12360c02e947d2af2000c1e383851b16026c02540ff8bd6189420b865b11d2239c422888f2922420a07ec0fb113a360c6c2805d08d6054458984691b12108c2e18d7d0c7e04fc6c540fb81f650fc07e40fba87e03ea07ec00304c60494234841302fe227472540fb800604941318005009e11ac0a884691f36104c05d817f0b86326472b40b987f203ec19e805d0d16517c0a7912f122216ac2db814301721aaa07dc04f00fa020c0a785c5000503be041804f9b8e025c0518d7904a20244027944f1c09013e01d80610396205c407827710ba41ac02740d3a89e00aa067d28b003901e603c8002818711a400f40a98a8203ec35040898a4a227400f4081802601a40154067807600aa029d10700aa441c00f808100ce014a040c29d05a21d0a033d10700ce007a03fcb13264e0a2c34986910f7218f4367406d80da11a4000406d88260004211842f00fe170c2d580811baa35cc036802b00ca2c72040cdd11bb2374c6e5809500ba35cc0418dc71626054431f813f1bad01fe235800080f33e6c000406da89e0002015c0d308d616dc069846b0b8a00ac71180791c3601b471081511c0a09140698003025237243b9833f10e64fbc4888e2480db01e41298a0911de1dcc6e4402b805635ea025c7a1175900ae0258e05000a01b4005804b1c0a034c4e38e25220e3874259858d0f4200aa036cd7b01a6407c02580051c09012e069846b01a616ac069807f0b8601b403f804b00f2034c5898e1d0d6a3c5c7128469085e385c35a80311c3d01fe23580d280db034c23585c501a5012e001945f0001009e0ac94d2800b020c001c0a908d6001405480ed1bce000c6f6808100ba517c2e1842f1bc237bc04d8de9292a18fcad18cdc803b37ac0018ded015200142098429084610bc6ef8de11bd202246ee89c51ae9001623480a88007370c00e8deb015202040368ddf1aea0244025833f04a6009c33f877d14c2001400195f680db35d400e8deb1b860cfc1298081012200ec0e5802700c209dc40b885d009f503c03f404b814e37ba002c2550cfe435453088ef000a4284968928e803b02040a8868b067a377400e813d009635d46e18507067e0244081883d20d6205445e804f1bbe471430984810d561dd42a3853f1bc9012e00e8081067a02a402e806d08d615d4025406d9bb6069c04081511bba090c34586ab01de03f403680c3019e379200ec0fd0039033e6f48ddb041e176c2928d751d4200e4831815e803b007407f80810d16017406189270285030e040833d02ae02a432f846880db020419e81570ba237bc0a88ddd0d1601746568ca9222e199c28e901100da37a40ca87151bb608b4203820f019e030a07fc01d1b8602040a88ddd0d160174355831301fa37bc08f83c7066103f648880a8803b02a42d8808100ba0f34345801d06920bbc6e181511bba37bc09b83c71d420cfc1d68b3081df069c07782410d1602a4040805d12da0f340a88ddd195a32a4581893f1bbe37a494285f71bc103be040805d0d1625b41e681511bba0cf46568ca92112046c0c58de9045a376c1078243175103b644e80a881d73edc18740df800202a2061cbbb176e1f045dc40bb8016391a05cc911043218f40ab404b8d16053c488834f017501069e0809280670f3c01940178d164672007c3f9018500060b2801701a60154025809d0082028c043803b024a02e400080d7001e09a4032941f27fa205ca738a230cfe57344c6400181a60154043803b0036000498b8277039602da05cc0550096027402080a3010e04940b2801701a6036406d87750172035c00d826b2a16000435786b31316) (q (ReplayFast.packedGroup 6 0x1164251802b0046000c6bc93c7111a206401384a71b5d009e004800f1c2208446bc4023879e00246bc80171c1a028c8818dc7082646ac0bd401b80360086004800f00aa007c08080328037034c00d82510042000c2408017001200ec01184132666009c7068e0b024e536ca55402780360084002402380460a02010c01b251600ac24094ad004209442af8280804312042538251299a0a0200dc481002e00240078d87010e360c6bc801b0056009c6c080a71b1600844364027803600ca010c77b118a288c54f401b802e360c00d8d810a12003c6c383cf001235e403e802128ca35f42298027005e362a013cd69010d008600d8d81001e361c2408d850bca00846c5800f1b0e00246bc80872b0a23cc443941107bd00860048d79002e360c0078d87049228b200dc00f1b0e021c0048d7909020fe42538d8502ce1794abd83e4802b0fe46c24009801e005406b800907f2394a004c00f002a035c0048f9b1c89002600780150026035c00d8e4d001217dc7174009801e005400980d71626006c72692a519b63364013830f1b0e04c4321800911222044442935f0056019c0a691d700c2251c8e58dff0482176ca6f8dbc80130054007801b1c9a361c321801301ae4d7c015814d00423964a458049001201bc09e8dd50a164d54420850c8043003c00a801301ae4d7c0158b13254a336c66c8027061e014c0768d8700520a2c8248e5b1d3a00842cd813d1baa443c4d18dbd09023edc0d1401b8c86003c00a801301ae01742ad801b1cb20a2c9fe90491d3a38bc0248453007a00ac0a6804111220ffc31186cf12220b2a020c00f002a361c009801b1cb24ff4717803d0056190c0a6845307a24124028802105163a742848b1319b63364442889723ae472c9e3867b1bfe36f4240837101d500f60078015289e035a00dc509001e005406b801b1c5e18948ff88fd12224e3472d401b801e00546c380d7083a00ac03383cf0a4d005600b801b007a007c00a93fd262e02ec13b80411b063624025841d0055012e22c8509079e566c31185ce808300f400d801f002a4ff405d8041002e012c72a8e4b08b2142420e802b00ce0f3c034818f024e000a025c01b007a007c00a825527fa02ec00b841d005601a403285e50006104c093846d07f6170c7278a7f1cb90056020803d003e00546c08e43009e38a200ac0570096010400d803d003e013466a8e551c5a00540728002809b017c098804c80bf015c0078d7d08a604ba026c25500be0134015405f80ae00f400f8065138a17942098a7f276638ca02bc041007a007c00b8d831c56392c027c9c501a5012e020801b007a007c58980170d6a002c31f804b1b0638ac72580f7138a00ac0278e51247206446dc404f807a007c00b80411c96360c005801b001e11ac2e48003024e03cc6fd804f0f063202027c05d013d012e025804d807a007c214803d0185012e01e800b0082007c015804b00ca27b420993b31819012e14e86f70056116433e80410036324c6c28d7d0c4a105c03888550d7601ec1208277131635da020c03d003e35a401e801f0036005c00780411b06362c6c0877b009636243d0903f1e2e1e64644404b807a01046c08d8b0ef6005c6c185091926007c00d842b00560f3c14e86f727fa1fec6be824108a6022c2ed85ef131a35da020c03d003e10ac015956300c900f600d8017001e3e6c04380d90002036c06a801d007a17041df80b70082031c33e8459009609dc08a8255009a0ce493d8133017d01360078001003a02dc06d94d101660f4404c404b801e000400e8087262e0aec059824107a21f3c86280c880830efca5a828b24b60f2c15d403d9f36003c000801d0036036c02e8017007a12f49fe8a55051644bc16589dc807b3e6c055801b002e035402e80c70cfa11643d0803d01664c5c04d8277016e2aecac08076807b3e6c05580c7002e035433e808707a202dc87e88ef01a100c600780010b76007200dc0550062029c00d4033894600aa018c055003601f4007802b28221dda00dc01700ea01f400780630062023c3bd858d006600ac03380810006049c00d403380c600c4047807d00aa48e40c88072806300c404a807d002e01d402a9239085253848818073010a038c1338f7a806300ac018806b00fa01544e280408063005c03a807d00aa00cc04280390062023c28481311dd602f2019c07d002e01d402a800f28b6019c0408003024a507c40a9097279e023c018cfdd00a9005e0298016803719fc12a941f102e20545119097015100561458e9d27fa017402984bd138e0b2c03f86cc801f00f4025801b00060004007801504d602e405d83f9009e2aac01580311b1236146c18033021603d2018c01b0006003c00a826b01dd005600d8003002a35dc0778015010a006c0018001162611a423580fb00623802007c01b0006000400a800f010a03ec700804d08d611a458980318b560fe42e184231bf63c5c6fe8e03006237d2026c00f002a006c00180ef1aed003e00d80030002003c05c804d0096022405d404d8036000c000800f0172013c471801b000600040268aab00550136007804f0d0a012c00d8003000202e405d83f9079e01342848459006621bc48280831b0a362c0aa80f0809b006c0018025873a013a007c01b00060004234804b001e02ec01e805700560f3c14e86f70036) (ReplayFast.packedGroup 5 0x23419f81051f7e03a2013c0270b7a0002013c009001e09c40118d871af2092400b8d831b02009c001813b0b1e03e2013c9c70001008e0008d73001e361c91c802b0cfe00246bc80171b060fe46c292a911de41aca928d7d28fa556c0014019801208ca008d4571c95002e00780090021001e128800b0032008c3c1867d27521a7c00388ee8047005c9b88db880430f3c00b8009102e203c5119571243a383200fc4290001006e1ed8001002e002405d8e4f1b12384c12f816d0f0604c40338e5d00c2205c5118d691caa17943514019a4720002008c0271c21000600f800f000200742dd800f01ae19fc00a801f0012003c000801d016e021c05180d704c2005c06a801101660f44229952525f6203c09980c50191004600f8009001e0154080802b0022031c04380a301ae098401a80b5003223e440c80c524ea032200cc009001e0154080802b010e028c06b826101b6036400f80150d3a12342f3809c802300240078055010e028c06b8261002e035433e80b7002203243e78f7b07a200fa008c019002e035422c800f01ae19f400f800900aa0404015808701460984000801d01b6036400a915d22ce04cc4c890bb0eca176c97d809d0a3645140708010803300c400f4015804200640078015203e007200ac0150106008a00ac019010e045c00c84a7094600ac0b38087003636240078d870046046400a4019803e00640158029005e48e46b8402f8052006c6c484810176003c6c3802f0006005c6c1858f0a12007c03e80190056048c29d88c5117a241445c8429006635f41e88ca0806711642e780c10c4609dcacc4007800e55c2017c01f00324a2c0154029803e00640158023001e009e04180ce8033006c05d80230902005c00780191cb2393c6c4803b04c2009c0308815212e49c2013c0291b11006600d80bb001e00646c38555001e00646c38251001e006400f8d8700461204140808308264d0c00e401980321204011801b0176005c0138d830a1205ba013c019004619f4240801b0176007c00b800f00760984013828114c2104c3bd8e510106446400e4019803602ec00b80190aaa360a014c1310175006600f8459003602ec28480230cfa0f3c0148019049202c46c585e5014100a600f801b01760f3c240800f0076049ca26801d110652b41f040238036120400b8009001e38346bc8e111c2619f422c8023017600a40158131004d00a600480a3002e38342848d79012e4a2c21480032956163c45e88b928ae503470340278a12116433e83cf0076039cab895df1032220c030869907c9008e011841300124ccc0514023890200240078e110036384c33e80171c1a))) (q (q (ReplayFast.packedGroup 4 0x9c722867f0046005c720800504a2000400a916727ea176c714869d07a2114c47791ab1b9d0016013800100120014015800b251608ca005c00b00460944008801922d2205c511805a8033008c00580050056000400b80091b5e36e428480191b5a10ac01c81751b750046002802b000200440538dc08033005c6dc8001002a011c9c793af0bb636cc1e884530221004600080050056029c005802304a245a440b8001000a00ac00a80091c2a10a41f485db2a19002e00080050056002c0114005804e008c1288001002e003c0028e4d1c8a36f428494b902b6104c2c4846c800b00440028027003100460148010800b008c002825122d2205484b94b90826203c096848900220f3c000867f004a4464017944d1dfa515c71993e51cb900be00b80091c1a05ac7284025800a008c1289169102a425c00191a90049004600280230076009c12880090cfe00bc0308817101e204c511906b110e00440188927027a00cc2f292a90386382a019ce43232a374a008c023004e005c16d80111c8500c60048e07255238b2017c005162a008a002c0230076009c1288db70cfe00146dd909f11f220642aa941e800b00246d78023000a00a6af78000804f3e6c0004025802e002401240238046009c6c58d71001235e400b8d83001e361c6b980cb0a22) (ReplayFast.packedGroup 3 0x1600280012472008c0058555000e003433f800504a20054004800f0056019c0308817101e288c42e906b0f0602b4350803700da328c2f28dc5003a00646e940078046002c0138251000e00ac033802100c100360028027002a006c0158045003e4482001c0030046002c2aa80050002002400780831c220034407941f2472019a006c009001e384433f800b000601b4011825120d64284a2b87591c0e0034a75928e8017009c004800f002a00146668ccf0176002c7228e0b0056004440b8a23037a543c6fc8233003324dc0219327296a09c47b2822505b24e92008c00f0046002c03380271c8a157ca0f400b801e)) (q (ReplayFast.packedGroup 2 0x3c0098009012e098400b80750cfe009c047800100c606842594001801e000c013808f00261e0c03e81310cfe002404b82610002298405380668007008c00582510002005c007800519b6533c669867f1982515c47791890006271c67240058046002c1288009001e09c40028e111baa0cfc01680591cb1) (ReplayFast.packedGroup 0 0x300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41293 : (runProg 6 (evenMask 217) (s41293,get4 s41293 0) p41293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h56 h68 h70 h77 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7745,(R u1 Z3 1)⟩,⟨(R u91 Z973 91),Z4434,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1791,(R (R Z5594 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2577,(R (R Z6804 u4 4) u68 68),Z2577,Z2577⟩⟩,⟨⟨(R u8 Z363 8),Z3620,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1173,(R (R Z4608 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2117,(R (R Z5864 u56 56) u120 120),Z2117,Z2117⟩,⟨(R u37 Z2712 37),(R Z6916 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z640 u5 5),Z3822,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1385 91),Z5091,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),(R Z6088 u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2948 57),Z7047,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z796,Z4168,Z796,Z796⟩,⟨Z1553,Z5184,Z1553,Z1553⟩,⟨(R Z2430 u103 103),(R (R (R Z6725 u4 4) u68 68) u70 70),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u30 Z3177 30),(R Z7303 u77 77),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,Z7803,(R u65 Z25 65)⟩,⟨Z1026,Z4476,Z1026,Z1026⟩,⟨Z1847,(R (R Z5659 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2593,(R (R Z6845 u4 4) u68 68),Z2593,Z2593⟩⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,⟨(R u8 Z1204 8),Z4672,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2152,(R (R (R Z5965 u4 4) u68 68) u77 77),Z2152,Z2152⟩,⟨(R Z2778 u38 38),(R Z6940 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u30 Z683 30),Z3863,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1402 27),Z5113,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z6304,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z7112,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4214,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1596 91),Z5297,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2461 u44 44),(R (R Z6744 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3219,(R Z7385 u77 77),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,Z7850,(R u1 Z45 1)⟩,⟨Z1095,Z4518,Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2646,(R (R Z6869 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z511,Z3745,Z511,Z511⟩,⟨Z1254,Z4726,Z1254,Z1254⟩,⟨(R Z2194 u44 44),(R (R Z5996 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2832,(R Z6978 u70 70),Z2832,Z2832⟩⟩,⟨⟨Z728,Z4084,Z728,Z728⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5137,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R Z2355 u38 38),Z6548,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3077 u44 44),Z7165,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z908,Z4274,Z908,Z908⟩,⟨(R Z1653 u94 94),Z5432,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2477,(R (R Z6763 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3265,Z7466,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3539,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1111,Z4558,Z1111,Z1111⟩,⟨(R u8 Z2029 8),(R (R Z5783 u56 56) u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2677,(R Z6886 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3784,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1355 u94 94),(R (R Z5069 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2256 108),(R (R Z6024 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2931 121),(R Z7011 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4128,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1509 30),Z5162,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2389,Z6660,Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z7251,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z928,(R (R Z4356 u56 56) u120 120),Z928,Z928⟩,⟨(R Z1734 u38 38),Z5472,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2547,(R (R Z6784 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3296,Z7543,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7758,(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z4446,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u103 103),Z5606,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2581,(R (R Z6821 u4 4) u68 68),Z2581,Z2581⟩⟩,⟨⟨(R u8 Z373 8),Z3637,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1183,Z4630,Z1183,Z1183⟩,⟨Z2135,(R (R Z5871 u56 56) u120 120),Z2135,Z2135⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6923 u70 70) u77 77),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z671,Z3830,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5096,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z6112,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z7072,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z807,Z4178,Z807,Z807⟩,⟨(R u27 Z1565 27),(R (R Z5189 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,(R (R (R Z6729 u4 4) u68 68) u70 70),Z2435,Z2435⟩,⟨Z3192,(R Z7312 u77 77),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z7808,(R u65 Z29 65)⟩,⟨(R Z1036 u68 68),Z4486,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z1855 108),(R (R Z5689 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2621,(R (R Z6850 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z491,Z3692,Z491,Z491⟩,⟨(R u8 Z1215 8),Z4686,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2157 108),(R (R Z5970 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2797,(R Z6944 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u30 Z687 30),Z3875,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1422 91),Z5117,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2333,Z6341,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7129,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4228,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u30 Z1619 30),(R (R Z5323 u56 56) u120 120),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨Z2465,(R (R (R Z6748 u4 4) u68 68) u77 77),Z2465,Z2465⟩,⟨Z3241,Z7410,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R u21 Z1099 21),Z4528,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z5748 u56 56) u120 120),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2651,(R (R Z6873 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4906,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),(R (R Z6000 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6995 u70 70),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,⟨(R (R Z1495 u85 85) u94 94),Z5146,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2365,Z6564,Z2365,Z2365⟩,⟨(R u108 Z3094 108),(R Z7180 u77 77),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z913,Z4286,Z913,Z913⟩,⟨Z1657,Z5443,Z1657,Z1657⟩,⟨Z2481,(R (R (R Z6769 u4 4) u68 68) u77 77),Z2481,Z2481⟩,⟨Z3271,Z7478,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3570,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u30 Z1115 30),Z4570,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z5813 u56 56) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2687,(R Z6896 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3794,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1364 27),Z5073,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2260 108),(R (R Z6038 u70 70) u77 77),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2935 121),(R Z7015 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4136,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1513 30),Z5171,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2401,Z6698,Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z7268,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z932,Z4382,Z932,Z932⟩,⟨(R Z1759 u102 102),Z5493,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2556,(R (R Z6789 u4 4) u68 68),Z2556,Z2556⟩,⟨Z3303,Z7649,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z7771,(R u1 Z17 1)⟩,⟨Z1004,(R (R Z4456 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z5636,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2585,(R (R Z6826 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z434 65),Z3644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),Z4646,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2140 u44 44),(R (R (R Z5955 u4 4) u68 68) u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u101 Z2738 101),(R (R Z6928 u70 70) u77 77),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z675,Z3840,Z675,Z675⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z6194,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),Z7085,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z815,Z4186,Z815,Z815⟩,⟨(R u27 Z1572 27),Z5214,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2443,(R (R Z6733 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3201,(R Z7358 u77 77),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3436,Z7813,(R u65 Z33 65)⟩,⟨(R Z1040 u68 68),(R (R Z4500 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1867 u68 68),(R (R Z5698 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2630,(R (R Z6854 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨Z499,Z3716,Z499,Z499⟩,⟨Z1232,(R (R Z4710 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2161,(R (R Z5976 u4 4) u68 68),Z2161,Z2161⟩,⟨(R Z2804 u102 102),(R Z6951 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u30 Z691 30),Z3887,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1426 91),Z5127,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z6400,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7137,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4242,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,(R (R Z5399 u56 56) u120 120),Z1631,Z1631⟩,⟨Z2469,(R (R Z6754 u4 4) u68 68),Z2469,Z2469⟩,⟨Z3251,Z7448,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R (R Z4540 u56 56) u120 120),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z1962 37),(R (R Z5757 u56 56) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2661,(R (R Z6877 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z548 91),Z3756,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5047 u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2214,(R (R Z6010 u4 4) u68 68),Z2214,Z2214⟩,⟨(R Z2858 u103 103),(R Z7000 u70 70),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z758,Z4110,Z758,Z758⟩,⟨(R u30 Z1501 30),Z5150,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2376 u102 102),Z6610,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u108 Z3098 108),Z7192,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z920,Z4310,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5454,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2516 121),(R (R (R Z6774 u4 4) u68 68) u77 77),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,Z7502,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3579,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z4582,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R u57 Z2070 57),(R (R Z5848 u56 56) u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2695 u120 120),(R (R Z6901 u70 70) u77 77),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z603,Z3811,Z603,Z603⟩,⟨(R u27 Z1377 27),Z5082,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),(R Z6056 u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2940 121),(R Z7027 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z784,Z4146,Z784,Z784⟩,⟨(R u30 Z1517 30),Z5176,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2407,(R (R (R Z6714 u4 4) u68 68) u70 70),Z2407,Z2407⟩,⟨(R u121 Z3150 121),Z7280,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z936,Z4404,Z936,Z936⟩,⟨(R Z1763 u102 102),(R (R Z5504 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2562,(R (R Z6794 u4 4) u68 68),Z2562,Z2562⟩,⟨(R Z3312 u120 120),Z7662,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7775,(R u65 Z21 65)⟩,⟨(R Z1015 u4 4),Z4466,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1824,(R (R Z5647 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2589,(R (R Z6840 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨Z1199,Z4662,Z1199,Z1199⟩,⟨(R u108 Z2145 108),(R (R Z5959 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2771,(R Z6934 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u30 Z679 30),Z3859,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1398 27),Z5108,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R Z6264 u77 77),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7094,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4202,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),Z5257,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2450,(R (R Z6739 u4 4) u68 68),Z2450,Z2450⟩,⟨(R Z3208 u94 94),(R Z7373 u77 77),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,Z7835,(R u1 Z41 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4510,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z5710,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2641,(R (R Z6859 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4718 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2170,(R (R Z5984 u4 4) u68 68),Z2170,Z2170⟩,⟨(R Z2827 u56 56),(R Z6972 u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z4074,(R (R (R Z722 u70 70) u77 77) u94 94),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R u91 Z1430 91),Z5132,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),Z6480,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3073 u44 44),Z7148,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z898,Z4262,Z898,Z898⟩,⟨Z1649,(R (R Z5413 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u108 Z2473 108),(R (R Z6759 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3260,Z7462,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z4550,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z5772,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2668 u56 56),(R (R Z6881 u4 4) u68 68),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3762,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,Z5063,Z1347,Z1347⟩,⟨(R u108 Z2252 108),(R (R Z6018 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2924 57),(R Z7005 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,⟨(R u30 Z1505 30),Z5155,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2381 u102 102),Z6618,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3111 57),Z7207,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z924,Z4344,Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5466,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2537,(R (R (R Z6778 u4 4) u68 68) u77 77),Z2537,Z2537⟩,⟨(R Z3289 u56 56),Z7527,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3604,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1151 21),Z4594,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2102 121),(R (R Z5858 u56 56) u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2699 u120 120),(R Z6909 u70 70),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3817,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1381 91),Z5086,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),(R Z6072 u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2944 121),(R Z7032 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4156,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1522 30),Z5180,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2420,(R (R (R Z6719 u4 4) u68 68) u70 70),Z2420,Z2420⟩,⟨(R u30 Z3168 30),(R Z7297 u77 77),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨(R u91 Z964 91),Z4424,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1774,(R (R Z5581 u56 56) u120 120),Z1774,Z1774⟩,⟨Z2570,(R (R Z6800 u4 4) u68 68),Z2570,Z2570⟩,⟨(R Z3316 u120 120),Z7678,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z7747,(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z4438,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨Z2578,(R (R Z6805 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨(R u8 Z367 8),Z3632,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1180,Z4614,Z1180,Z1180⟩,⟨Z2122,(R (R Z5865 u56 56) u120 120),Z2122,Z2122⟩,⟨(R u37 Z2714 37),(R (R Z6917 u70 70) u77 77),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z642 u5 5),Z3823,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1387 91),Z5092,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R Z6092 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2949 57),Z7052,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4172,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1554 27),Z5185,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2432 u103 103),(R (R (R Z6726 u4 4) u68 68) u70 70),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u30 Z3178 30),(R Z7304 u77 77),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,Z7804,(R u65 Z26 65)⟩,⟨Z1028,Z4478,Z1028,Z1028⟩,⟨(R u108 Z1849 108),Z5661,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2594,(R (R Z6846 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨Z481,Z3689,Z481,Z481⟩,⟨(R u8 Z1207 8),(R (R Z4678 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2154 108),(R (R (R Z5966 u4 4) u68 68) u77 77),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6941 u70 70),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z684,Z3864,Z684,Z684⟩,⟨(R u27 Z1403 27),Z5114,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2325 u77 77),Z6312,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2981 121),Z7114,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4218,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1597 91),Z5312,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2462 108),(R (R Z6745 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3233,(R Z7387 u77 77),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1096 21),Z4520,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2647,(R (R Z6870 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3746,Z512,Z512⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R (R Z5997 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2845,(R Z6979 u70 70),Z2845,Z2845⟩⟩,⟨⟨Z731,Z4094,Z731,Z731⟩,⟨(R u21 Z1461 21),Z5138,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2358,Z6552,Z2358,Z2358⟩,⟨Z3089,Z7167,Z3089,Z3089⟩⟩,⟨⟨Z909,Z4276,Z909,Z909⟩,⟨(R Z1654 u94 94),Z5433,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2478 108),(R (R (R Z6764 u4 4) u68 68) u77 77),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3267,Z7467,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z300,Z3563,Z300,Z300⟩,⟨(R u30 Z1112 30),Z4562,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z5784 u56 56) u120 120),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2681,(R Z6891 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R Z588 u44 44),Z3787,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1356 u94 94),Z5070,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2257 108),(R (R Z6026 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2932 121),(R Z7012 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4130,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1510 30),Z5163,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2392,Z6676,Z2392,Z2392⟩,⟨(R u121 Z3136 121),Z7252,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z929,Z4364,Z929,Z929⟩,⟨(R Z1735 u38 38),Z5481,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2551,(R (R Z6785 u4 4) u68 68),Z2551,Z2551⟩,⟨Z3297,Z7553,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7764,(R u1 Z10 1)⟩,⟨Z985,Z4448,Z985,Z985⟩,⟨(R Z1813 u103 103),Z5610,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2582,(R (R Z6823 u4 4) u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3639,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1184,(R (R Z4634 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2137,Z5946,Z2137,Z2137⟩,⟨(R u101 Z2729 101),(R (R Z6924 u70 70) u77 77),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z672,Z3833,Z672,Z672⟩,⟨(R u91 Z1391 91),(R (R Z5098 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z6124,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7074,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z809,Z4180,Z809,Z809⟩,⟨(R u27 Z1566 27),Z5190,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2437,(R (R (R Z6730 u4 4) u68 68) u70 70),Z2437,Z2437⟩,⟨Z3195,(R Z7335 u77 77),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,Z7809,(R u65 Z30 65)⟩,⟨Z1037,Z4488,Z1037,Z1037⟩,⟨Z1856,Z5691,Z1856,Z1856⟩,⟨Z2623,(R (R Z6851 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z492,Z3694,Z492,Z492⟩,⟨(R u8 Z1218 8),(R (R Z4694 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2158 108),(R (R Z5971 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6945 u70 70),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z688 30),Z3880,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1423 91),Z5120,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,Z6370,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7133,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4234,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u30 Z1620 30),(R (R Z5359 u56 56) u120 120),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u108 Z2466 108),(R (R Z6749 u4 4) u68 68),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3245,Z7426,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4530,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1959 37),(R (R Z5749 u56 56) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2655,(R (R Z6874 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z541 91),Z3752,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5008 u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),(R (R Z6005 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6996 u70 70),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z749,Z4104,Z749,Z749⟩,⟨(R (R Z1496 u77 77) u94 94),Z5147,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2367,Z6570,Z2367,Z2367⟩,⟨(R u108 Z3095 108),(R Z7182 u77 77),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z914,Z4292,Z914,Z914⟩,⟨(R Z1658 u94 94),Z5444,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2485,(R (R (R Z6770 u4 4) u68 68) u77 77),Z2485,Z2485⟩,⟨Z3274,Z7481,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3572,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1134,Z4572,Z1134,Z1134⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z5834 u56 56) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2688,(R Z6897 u70 70),Z2688,Z2688⟩⟩,⟨⟨Z592,Z3795,Z592,Z592⟩,⟨(R u27 Z1365 27),Z5074,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2261 108),(R (R Z6040 u70 70) u77 77),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2936 121),(R Z7022 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z780,Z4138,Z780,Z780⟩,⟨(R u30 Z1514 30),Z5172,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2403,Z6700,Z2403,Z2403⟩,⟨(R u121 Z3143 121),Z7270,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z933,Z4384,Z933,Z933⟩,⟨(R Z1760 u102 102),(R (R Z5495 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2557,(R (R Z6790 u4 4) u68 68),Z2557,Z2557⟩,⟨Z3306,Z7650,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,Z7772,(R (R u1 Z18 1) u5 5)⟩,⟨Z1011,Z4460,Z1011,Z1011⟩,⟨Z1818,Z5637,Z1818,Z1818⟩,⟨Z2586,(R (R Z6827 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),Z4650,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2141 u44 44),(R (R (R Z5956 u4 4) u68 68) u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u101 Z2740 101),(R (R Z6929 u70 70) u77 77),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z676,Z3841,Z676,Z676⟩,⟨(R u27 Z1395 27),Z5105,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),Z6210,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),Z7087,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z816,Z4188,Z816,Z816⟩,⟨(R u91 Z1580 91),Z5215,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2444,(R (R Z6734 u4 4) u68 68),Z2444,Z2444⟩,⟨Z3205,(R Z7362 u77 77),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,Z7814,(R u65 Z34 65)⟩,⟨(R Z1041 u68 68),Z4502,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1879 37),(R (R Z5702 u56 56) u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2632,(R (R Z6855 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z501,Z3718,Z501,Z501⟩,⟨Z1238,(R (R Z4712 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2162,(R (R Z5981 u4 4) u68 68),Z2162,Z2162⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6956 u70 70),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z710,Z3888,Z710,Z710⟩,⟨(R u91 Z1427 91),Z5128,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z6454,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7144,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z883,Z4246,Z883,Z883⟩,⟨Z1640,(R (R Z5404 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2470,(R (R Z6755 u4 4) u68 68),Z2470,Z2470⟩,⟨Z3257,Z7449,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3514,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4544,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1969 37),Z5761,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2662,(R (R Z6878 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z550 91),Z3757,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,(R (R Z5053 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2222,(R (R Z6012 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u57 Z2915 57),(R Z7001 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,⟨(R u30 Z1502 30),Z5151,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2377 u102 102),Z6612,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3100,Z7196,Z3100,Z3100⟩⟩,⟨⟨Z921,Z4318,Z921,Z921⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5460 u56 56) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2519 121),(R (R (R Z6775 u4 4) u68 68) u77 77),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,Z7504,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3598,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z4584,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨(R u57 Z2076 57),(R (R Z5849 u56 56) u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2696 u120 120),(R Z6902 u70 70),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3813,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1378 91),Z5083,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),(R Z6062 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2941 121),(R Z7029 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4148,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1518 30),Z5177,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2411,(R (R (R (R Z6715 u4 4) u68 68) u70 70) u77 77),Z2411,Z2411⟩,⟨Z3155,Z7282,Z3155,Z3155⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4406 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R Z5505 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2564,(R (R Z6796 u4 4) u68 68),Z2564,Z2564⟩,⟨Z3313,Z7663,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z7783,(R u65 Z22 65)⟩,⟨Z1016,Z4468,Z1016,Z1016⟩,⟨Z1830,(R (R Z5648 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2590,(R (R Z6842 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z472,Z3665,Z472,Z472⟩,⟨(R Z1200 u85 85),Z4664,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z5960 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6936 u70 70),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z680,Z3860,Z680,Z680⟩,⟨(R u27 Z1399 27),Z5109,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),(R Z6274 u77 77),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7108,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4206,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),Z5270,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2451,(R (R Z6740 u4 4) u68 68),Z2451,Z2451⟩,⟨(R Z3209 u94 94),(R Z7375 u77 77),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,Z7836,(R u1 Z42 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4512,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R (R Z5713 u56 56) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2642,(R (R Z6860 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z508,Z3741,Z508,Z508⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4719 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2188,(R (R Z5990 u4 4) u68 68),Z2188,Z2188⟩,⟨(R Z2829 u56 56),(R Z6973 u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4078,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1446,(R (R Z5134 u56 56) u120 120),Z1446,Z1446⟩,⟨(R Z2351 u38 38),Z6536,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3074,Z7149,Z3074,Z3074⟩⟩,⟨⟨Z901,Z4264,Z901,Z901⟩,⟨Z1650,(R (R Z5414 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u108 Z2474 108),(R (R Z6760 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3262,Z7463,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3522,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1108,Z4552,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z5773,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2670 u56 56),(R (R Z6882 u4 4) u68 68),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3763,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1348,Z5065,Z1348,Z1348⟩,⟨(R u108 Z2253 108),(R (R Z6020 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2926 57),(R Z7006 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z771 u77 77),Z4122,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1506 30),Z5156,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2382,Z6622,Z2382,Z2382⟩,⟨(R u57 Z3117 57),Z7209,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z925,Z4346,Z925,Z925⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨Z2541,(R (R Z6779 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3291,Z7531,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3613,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1152 21),Z4596,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2106 121),(R (R Z5859 u56 56) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2700,(R Z6911 u70 70),Z2700,Z2700⟩⟩,⟨⟨Z621,Z3818,Z621,Z621⟩,⟨(R u91 Z1382 91),Z5088,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),(R Z6080 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2945 121),(R Z7036 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4158,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1524 30),Z5181,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2424,(R (R (R Z6721 u4 4) u68 68) u70 70),Z2424,Z2424⟩,⟨Z3172,(R Z7299 u77 77),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z967 91),Z4428,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,(R (R Z5583 u56 56) u120 120),Z1786,Z1786⟩,⟨Z2571,(R (R Z6801 u4 4) u68 68),Z2571,Z2571⟩,⟨Z3317,Z7685,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,Z7755,(R u1 Z6 1)⟩,⟨(R u91 Z979 91),Z4442,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,Z5601,Z1801,Z1801⟩,⟨Z2579,(R (R Z6819 u4 4) u68 68),Z2579,Z2579⟩⟩,⟨⟨(R u8 Z368 8),Z3633,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1181,Z4618,Z1181,Z1181⟩,⟨Z2126,(R (R Z5869 u56 56) u120 120),Z2126,Z2126⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6920 u70 70) u77 77),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z643 u5 5),Z3824,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1388 91),Z5093,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R Z6096 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2950 57),(R Z7060 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z804,(R (R Z4174 u56 56) u120 120),Z804,Z804⟩,⟨(R u27 Z1560 27),(R (R Z5187 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2433 u103 103),(R (R (R Z6727 u4 4) u68 68) u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3186,(R Z7305 u77 77),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3394,Z7806,(R u65 Z27 65)⟩,⟨Z1030,Z4480,Z1030,Z1030⟩,⟨Z1850,Z5665,Z1850,Z1850⟩,⟨Z2600,(R (R Z6847 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,⟨(R u8 Z1209 8),(R (R Z4680 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2155 108),(R (R (R Z5968 u4 4) u68 68) u77 77),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2784,(R Z6942 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u30 Z685 30),Z3866,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1404 27),Z5115,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,Z6316,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z7115,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z830,Z4222,Z830,Z830⟩,⟨(R u91 Z1598 91),Z5315,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2463,(R (R Z6746 u4 4) u68 68),Z2463,Z2463⟩,⟨Z3234,(R Z7391 u77 77),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4522,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1902 101),(R (R Z5743 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2649,(R (R Z6871 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u27 Z518 27),Z3747,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4730,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z5998 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2847,(R Z6980 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z733,Z4096,Z733,Z733⟩,⟨(R u21 Z1467 21),(R (R Z5144 u56 56) u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2359,Z6556,Z2359,Z2359⟩,⟨(R u108 Z3092 108),(R Z7173 u77 77),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z910,Z4278,Z910,Z910⟩,⟨(R Z1655 u94 94),(R (R Z5439 u56 56) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2479 108),(R (R (R Z6765 u4 4) u68 68) u77 77),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3268,Z7474,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3564,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u30 Z1113 30),Z4564,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z5785 u56 56) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2682,(R Z6892 u70 70),Z2682,Z2682⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3789,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1357,Z5071,Z1357,Z1357⟩,⟨(R u108 Z2258 108),(R (R Z6028 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2933 121),(R Z7013 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,⟨(R u30 Z1511 30),Z5165,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2394,Z6692,Z2394,Z2394⟩,⟨(R u121 Z3137 121),Z7257,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z930,Z4366,Z930,Z930⟩,⟨(R Z1737 u38 38),Z5487,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2553,(R (R Z6787 u4 4) u68 68),Z2553,Z2553⟩,⟨Z3300,Z7563,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7767,(R u1 Z15 1)⟩,⟨Z989,Z4452,Z989,Z989⟩,⟨(R Z1814 u103 103),(R (R Z5613 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2583,(R (R Z6824 u4 4) u68 68),Z2583,Z2583⟩⟩,⟨⟨(R u1 Z411 1),Z3641,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1193,(R (R Z4636 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2138 u44 44),(R (R (R Z5953 u4 4) u68 68) u70 70),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u101 Z2732 101),(R (R Z6926 u70 70) u77 77),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z673,Z3835,Z673,Z673⟩,⟨(R u91 Z1392 91),Z5099,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2287 37),Z6140,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),Z7077,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z810,Z4182,Z810,Z810⟩,⟨(R u27 Z1570 27),Z5191,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,(R (R Z6731 u4 4) u68 68),Z2438,Z2438⟩,⟨Z3196,(R Z7354 u77 77),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,Z7810,(R u65 Z31 65)⟩,⟨(R Z1038 u68 68),Z4492,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u108 Z1858 108),(R (R Z5694 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2626,(R (R Z6852 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨Z1228,(R (R Z4696 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2159 108),(R (R Z5972 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6949 u70 70),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z689,Z3881,Z689,Z689⟩,⟨(R u91 Z1424 91),(R (R Z5123 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2336,Z6372,Z2336,Z2336⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7134,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4238 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1621 30),Z5372,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u108 Z2467 108),(R (R Z6750 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3246,Z7430,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3508,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1101 21),Z4536,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1960 37),Z5752,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2656,(R (R Z6875 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z544 91),Z3754,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5019,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,(R (R Z6006 u4 4) u68 68),Z2207,Z2207⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6997 u70 70),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z755,(R (R Z4106 u56 56) u120 120),Z755,Z755⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5148,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2371,Z6594,Z2371,Z2371⟩,⟨Z3096,(R Z7183 u77 77),Z3096,Z3096⟩⟩,⟨⟨Z916,(R (R Z4298 u56 56) u120 120),Z916,Z916⟩,⟨Z1659,(R (R Z5450 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2490 57),(R (R (R Z6771 u4 4) u68 68) u77 77),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,Z7482,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z343,Z3574,Z343,Z343⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R Z4574 u56 56) u120 120),(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z5839 u56 56) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2693,(R Z6898 u70 70),Z2693,Z2693⟩⟩,⟨⟨(R u108 Z595 108),Z3799,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1371 27),Z5076,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2262 108),(R Z6044 u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2938 121),(R Z7023 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4140,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1515 30),(R (R Z5174 u56 56) u120 120),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2404,Z6708,Z2404,Z2404⟩,⟨(R u121 Z3144 121),Z7271,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z934,Z4386,Z934,Z934⟩,⟨(R Z1761 u102 102),(R (R Z5499 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2558,(R (R Z6791 u4 4) u68 68),Z2558,Z2558⟩,⟨Z3309,Z7652,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,Z7773,(R u65 Z19 65)⟩,⟨(R Z1012 u4 4),Z4462,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1819,(R (R Z5639 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2587,(R (R Z6828 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨(R Z455 u77 77),Z3649,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1197 u85 85),(R (R Z4658 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2143 u44 44),(R (R Z5957 u4 4) u68 68),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2748 u85 85),(R (R Z6930 u70 70) u77 77),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u30 Z677 30),Z3854,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1396 27),Z5106,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),Z6212,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),Z7091,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z819,Z4190,Z819,Z819⟩,⟨(R u91 Z1584 91),Z5221,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2445,(R (R Z6736 u4 4) u68 68),Z2445,Z2445⟩,⟨(R Z3206 u94 94),(R Z7371 u77 77),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z7817,Z35⟩,⟨(R u21 Z1044 21),Z4504,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),(R (R Z5703 u56 56) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2633,(R (R Z6857 u4 4) u68 68),Z2633,Z2633⟩⟩,⟨⟨Z504,Z3719,Z504,Z504⟩,⟨(R Z1248 u72 72),(R (R Z4714 u56 56) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2163,(R (R Z5982 u4 4) u68 68),Z2163,Z2163⟩,⟨Z2806,(R Z6957 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z3890,(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u91 Z1428 91),Z5129,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z6456,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7146,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z894,Z4252,Z894,Z894⟩,⟨Z1641,(R (R Z5408 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2471,(R (R Z6756 u4 4) u68 68),Z2471,Z2471⟩,⟨Z3258,Z7450,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),Z4546,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1970 37),Z5768,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2663,(R (R Z6879 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z554 91),Z3758,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1324 30),Z5059,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2250 108),(R (R Z6014 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2916 57),(R Z7003 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z760,Z4114,Z760,Z760⟩,⟨(R u30 Z1503 30),(R (R Z5153 u56 56) u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2379 u102 102),Z6614,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩,⟨⟨Z922,Z4320,Z922,Z922⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5462,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2525 121),(R (R (R Z6776 u4 4) u68 68) u77 77),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3285 u56 56),Z7509,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3602,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4586,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u121 Z2093 121),(R (R Z5853 u56 56) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2697,(R Z6905 u70 70),Z2697,Z2697⟩⟩,⟨⟨(R u108 Z607 108),Z3814,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),(R (R Z5084 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),(R Z6064 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2942 121),(R Z7030 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4152,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1519 30),Z5178,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2412,(R (R (R Z6716 u4 4) u68 68) u70 70),Z2412,Z2412⟩,⟨Z3158,Z7289,Z3158,Z3158⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4408 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1770,(R (R Z5538 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2567,(R (R Z6797 u4 4) u68 68),Z2567,Z2567⟩,⟨(R Z3314 u120 120),Z7664,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,Z7787,(R u65 Z23 65)⟩,⟨Z1019,Z4472,Z1019,Z1019⟩,⟨Z1845,(R (R Z5649 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2591,(R (R Z6843 u4 4) u68 68),Z2591,Z2591⟩⟩,⟨⟨Z475,Z3666,Z475,Z475⟩,⟨Z1201,Z4666,Z1201,Z1201⟩,⟨Z2148,(R (R Z5962 u4 4) u68 68),Z2148,Z2148⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6937 u70 70),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u30 Z681 30),Z3861,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1400 27),(R (R Z5111 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),(R Z6276 u77 77),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7109,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z826,Z4208,Z826,Z826⟩,⟨(R u91 Z1591 91),(R (R Z5273 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2455,(R (R Z6742 u4 4) u68 68),Z2455,Z2455⟩,⟨(R Z3210 u94 94),(R Z7376 u77 77),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,Z7839,(R u1 Z43 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4514,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5728 u56 56) u120 120),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2644,(R (R Z6861 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z509,Z3742,Z509,Z509⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4720 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2191 u44 44),(R (R Z5992 u4 4) u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z2830 u56 56),(R Z6974 u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z6538,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3075 u44 44),Z7150,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z904,Z4266,Z904,Z904⟩,⟨Z1651,(R (R Z5427 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2475,(R (R Z6761 u4 4) u68 68),Z2475,Z2475⟩,⟨Z3263,Z7464,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3524,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u30 Z1109 30),Z4554,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1974 37),(R (R Z5775 u56 56) u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2675,(R (R Z6883 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨Z560,Z3776,Z560,Z560⟩,⟨Z1353,Z5066,Z1353,Z1353⟩,⟨(R u108 Z2254 108),(R (R Z6021 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2929 57),(R Z7008 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z772 u77 77),Z4124,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1507 30),Z5159,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2385,Z6624,Z2385,Z2385⟩,⟨(R u57 Z3118 57),Z7211,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z926,Z4348,Z926,Z926⟩,⟨Z1726,(R (R Z5469 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2544,(R (R Z6781 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3293,Z7540,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3616,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1161 21),Z4598,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u121 Z2109 121),Z5860,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u37 Z2703 37),(R Z6912 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z624,Z3820,Z624,Z624⟩,⟨(R u91 Z1383 91),Z5089,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2270 108),(R Z6084 u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2946,Z7038,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z794 8),Z4162,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1525 30),Z5182,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2427,(R (R (R Z6722 u4 4) u68 68) u70 70),Z2427,Z2427⟩,⟨(R u30 Z3173 30),(R Z7301 u77 77),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u91 Z970 91),Z4430,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z5587,Z1787,Z1787⟩,⟨Z2573,(R (R Z6802 u4 4) u68 68),Z2573,Z2573⟩,⟨Z3320,Z7737,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,Z7756,(R u1 Z7 1)⟩,⟨(R u91 Z980 91),Z4444,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,(R (R Z5604 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2580,(R (R Z6820 u4 4) u68 68),Z2580,Z2580⟩⟩,⟨⟨(R u8 Z369 8),Z3635,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1182,Z4620,Z1182,Z1182⟩,⟨Z2134,(R (R Z5870 u56 56) u120 120),Z2134,Z2134⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6922 u70 70) u77 77),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z644 u5 5),Z3825,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1389 91),Z5095,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R Z6100 u70 70),Z2276,Z2276⟩,⟨(R u57 Z2951 57),(R Z7067 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z806,(R (R Z4176 u56 56) u120 120),Z806,Z806⟩,⟨(R u27 Z1564 27),(R (R Z5188 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2434 u103 103),(R (R (R Z6728 u4 4) u68 68) u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3187,(R Z7310 u77 77),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,Z7807,(R u65 Z28 65)⟩,⟨Z1033,Z4482,Z1033,Z1033⟩,⟨(R u108 Z1852 108),(R (R Z5668 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2616,(R (R Z6848 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z488,Z3691,Z488,Z488⟩,⟨(R u8 Z1213 8),Z4684,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2156 108),(R (R Z5969 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2788,(R Z6943 u70 70),Z2788,Z2788⟩⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,⟨(R u91 Z1421 91),Z5116,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,Z6320,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7116,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4226,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,Z5317,Z1606,Z1606⟩,⟨Z2464,(R (R Z6747 u4 4) u68 68),Z2464,Z2464⟩,⟨Z3239,(R Z7397 u77 77),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1098 21),Z4526,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1903 101),(R (R Z5747 u56 56) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2650,(R (R Z6872 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨(R u27 Z522 27),Z3749,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4732,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2201 108),(R (R Z5999 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2850,(R Z6993 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z737,Z4098,Z737,Z737⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z5145,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨Z2361,Z6560,Z2361,Z2361⟩,⟨Z3093,(R Z7178 u77 77),Z3093,Z3093⟩⟩,⟨⟨Z911,Z4282,Z911,Z911⟩,⟨(R Z1656 u94 94),Z5441,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u108 Z2480 108),(R (R (R Z6767 u4 4) u68 68) u77 77),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3270,Z7475,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3568,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1114,Z4566,Z1114,Z1114⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z5807 u56 56) u120 120),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2683,(R Z6893 u70 70),Z2683,Z2683⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3793,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1358 u94 94),Z5072,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2259 108),(R Z6032 u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2934 121),(R Z7014 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,⟨(R u30 Z1512 30),(R (R Z5168 u56 56) u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2398,Z6696,Z2398,Z2398⟩,⟨(R u121 Z3138 121),Z7266,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z931,Z4368,Z931,Z931⟩,⟨Z1752,(R (R Z5490 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2554,(R (R Z6788 u4 4) u68 68),Z2554,Z2554⟩,⟨Z3302,Z7644,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z7770,(R u1 Z16 1)⟩,⟨Z1002,(R (R Z4454 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1815,(R (R Z5634 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2584,(R (R Z6825 u4 4) u68 68),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z417 1),Z3642,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1194,Z4642,Z1194,Z1194⟩,⟨(R Z2139 u44 44),(R (R (R Z5954 u4 4) u68 68) u70 70),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u101 Z2734 101),(R (R Z6927 u70 70) u77 77),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u30 Z674 30),Z3839,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1393 91),Z5100,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z6168,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),Z7078,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z813,Z4184,Z813,Z813⟩,⟨(R u27 Z1571 27),Z5192,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2439,(R (R (R Z6732 u4 4) u68 68) u77 77),Z2439,Z2439⟩,⟨Z3198,(R Z7356 u77 77),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,Z7811,(R u65 Z32 65)⟩,⟨(R Z1039 u68 68),(R (R Z4498 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u108 Z1861 108),Z5695,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2627,(R (R Z6853 u4 4) u68 68),Z2627,Z2627⟩⟩,⟨⟨Z497,Z3708,Z497,Z497⟩,⟨Z1229,Z4704,Z1229,Z1229⟩,⟨Z2160,(R (R Z5974 u4 4) u68 68),Z2160,Z2160⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6950 u70 70),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z690 30),Z3883,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1425 91),Z5125,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2339,Z6394,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7135,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4240 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1622 30),(R (R Z5378 u56 56) u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u108 Z2468 108),(R (R Z6752 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3247,Z7432,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3509,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1102 21),(R (R Z4538 u56 56) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1961 37),Z5754,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2657,(R (R Z6876 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u91 Z546 91),Z3755,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5038 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2211,(R (R Z6008 u4 4) u68 68),Z2211,Z2211⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6998 u70 70),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z757,(R (R Z4108 u56 56) u120 120),Z757,Z757⟩,⟨(R (R Z1499 u77 77) u85 85),Z5149,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2374,Z6600,Z2374,Z2374⟩,⟨(R u108 Z3097 108),Z7188,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z918,(R (R Z4300 u56 56) u120 120),Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5452,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2493 57),(R (R (R Z6773 u4 4) u68 68) u77 77),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3277,Z7488,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3575,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4576 u56 56) u120 120),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u57 Z2067 57),(R (R Z5847 u56 56) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2694 u120 120),(R Z6899 u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3810,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1374 27),Z5081,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2263 108),(R Z6046 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2939 121),(R Z7026 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z783,Z4144,Z783,Z783⟩,⟨(R u30 Z1516 30),Z5175,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2406,(R (R (R Z6713 u4 4) u68 68) u70 70),Z2406,Z2406⟩,⟨(R u121 Z3149 121),Z7278,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z935,Z4396,Z935,Z935⟩,⟨Z1762,(R (R Z5503 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2560,(R (R Z6792 u4 4) u68 68),Z2560,Z2560⟩,⟨(R Z3311 u120 120),Z7661,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7774,(R u65 Z20 65)⟩,⟨(R Z1014 u4 4),Z4464,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1821,(R (R Z5643 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2588,(R (R Z6839 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨(R Z1198 u85 85),(R (R Z4660 u56 56) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2144 108),(R (R Z5958 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2753,(R (R Z6931 u70 70) u77 77),Z2753,Z2753⟩⟩,⟨⟨Z678,Z3858,Z678,Z678⟩,⟨(R u27 Z1397 27),Z5107,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2299,(R Z6262 u77 77),Z2299,Z2299⟩,⟨(R u121 Z2975 121),Z7092,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z822,Z4200,Z822,Z822⟩,⟨(R u91 Z1585 91),Z5251,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,(R (R Z6738 u4 4) u68 68),Z2449,Z2449⟩,⟨(R Z3207 u94 94),(R Z7372 u77 77),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3441,Z7834,(R u1 Z40 1)⟩,⟨(R u21 Z1055 21),Z4508,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1882 37),(R (R Z5704 u56 56) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2639,(R (R Z6858 u4 4) u68 68),Z2639,Z2639⟩⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨(R Z1249 u120 120),(R (R Z4716 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2168,(R (R Z5983 u4 4) u68 68),Z2168,Z2168⟩,⟨Z2824,(R Z6958 u70 70),Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z3891,(R (R (R Z721 u70 70) u77 77) u94 94),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R u91 Z1429 91),Z5131,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨Z3052,Z7147,Z3052,Z3052⟩⟩,⟨⟨Z896,Z4256,Z896,Z896⟩,⟨Z1642,(R (R Z5412 u56 56) u120 120),Z1642,Z1642⟩,⟨(R u108 Z2472 108),(R (R Z6758 u4 4) u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3259,Z7453,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3519,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1106 30),Z4548,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1971 37),(R (R Z5770 u56 56) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2667,(R (R Z6880 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z555 91),Z3760,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1331,Z5061,Z1331,Z1331⟩,⟨(R u108 Z2251 108),(R (R Z6016 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2917 57),(R Z7004 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z768,Z4116,Z768,Z768⟩,⟨(R u30 Z1504 30),Z5154,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2380 u102 102),Z6616,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3106 57),Z7205,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z923,Z4324,Z923,Z923⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5463,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2529 121),(R (R (R Z6777 u4 4) u68 68) u77 77),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3288 u56 56),Z7525,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3603,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨(R u121 Z2096 121),(R (R Z5857 u56 56) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2698 u120 120),(R Z6907 u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3816,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),Z5085,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),(R Z6070 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2943 121),(R Z7031 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4154,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1520 30),(R (R Z5179 u56 56) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2418,(R (R (R Z6717 u4 4) u68 68) u70 70),Z2418,Z2418⟩,⟨Z3161,(R Z7295 u77 77),Z3161,Z3161⟩⟩,⟨⟨(R u27 Z954 27),Z4412,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,(R (R Z5547 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2568,(R (R Z6798 u4 4) u68 68),Z2568,Z2568⟩,⟨(R Z3315 u120 120),Z7665,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z7789,(R u65 Z24 65)⟩,⟨Z1022,Z4474,Z1022,Z1022⟩,⟨(R u108 Z1846 108),Z5656,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2592,(R (R Z6844 u4 4) u68 68),Z2592,Z2592⟩⟩,⟨⟨Z478,Z3668,Z478,Z478⟩,⟨Z1202,Z4670,Z1202,Z1202⟩,⟨Z2150,(R (R Z5964 u4 4) u68 68),Z2150,Z2150⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6938 u70 70),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z682,Z3862,Z682,Z682⟩,⟨(R u27 Z1401 27),Z5112,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),(R Z6280 u77 77),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),Z7110,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4212,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1592 91),(R (R Z5294 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2458 u44 44),(R (R Z6743 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3211,(R Z7384 u77 77),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,Z7847,(R u1 Z44 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4516,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R (R Z5734 u56 56) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2645,(R (R Z6862 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z510,Z3743,Z510,Z510⟩,⟨(R (R Z1253 u72 72) u120 120),Z4724,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2193 u44 44),(R (R Z5994 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z2831 u56 56),(R Z6976 u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z726,Z4082,Z726,Z726⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5136,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R Z2354 u38 38),Z6540,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3076 u44 44),Z7151,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z906,Z4270,Z906,Z906⟩,⟨Z1652,Z5431,Z1652,Z1652⟩,⟨Z2476,(R (R Z6762 u4 4) u68 68),Z2476,Z2476⟩,⟨Z3264,Z7465,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3525,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1110 30),Z4556,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2011,(R (R Z5779 u56 56) u120 120),Z2011,Z2011⟩,⟨Z2676,(R (R Z6885 u70 70) u77 77),Z2676,Z2676⟩⟩,⟨⟨Z565,Z3783,Z565,Z565⟩,⟨(R Z1354 u94 94),Z5067,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2255 108),(R (R Z6022 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2930 121),(R Z7010 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4126,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1508 30),(R (R Z5161 u56 56) u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2388,Z6628,Z2388,Z2388⟩,⟨(R u57 Z3124 57),Z7232,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z927,(R (R Z4354 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1733 u38 38),Z5470,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2545,(R (R Z6783 u4 4) u68 68),Z2545,Z2545⟩,⟨Z3294,Z7542,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3619,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u21 Z1164 21),(R (R Z4606 u56 56) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2112,(R (R Z5863 u56 56) u120 120),Z2112,Z2112⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6913 u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z639 u5 5),Z3821,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1384 91),Z5090,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),(R Z6086 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2947 57),Z7045,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4164,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1526 30),(R (R Z5183 u56 56) u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2429 u103 103),(R (R (R Z6723 u4 4) u68 68) u70 70),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u30 Z3174 30),(R Z7302 u77 77),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u91 Z971 91),Z4432,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2574,(R (R Z6803 u4 4) u68 68),Z2574,Z2574⟩,⟨Z3321,Z7744,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41293 ok41293)
