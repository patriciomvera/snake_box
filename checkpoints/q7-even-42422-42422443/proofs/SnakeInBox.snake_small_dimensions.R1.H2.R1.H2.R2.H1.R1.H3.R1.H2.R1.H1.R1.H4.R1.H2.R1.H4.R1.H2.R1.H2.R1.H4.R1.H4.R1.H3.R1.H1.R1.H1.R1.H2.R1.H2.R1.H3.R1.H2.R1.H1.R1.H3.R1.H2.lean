import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s23942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529116033048) (lf 57349) (lf 57349)) (node (lf 15906218149) (lf 9150593972437638709312) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 12617515068) (lf 6375989319) (lf 6375989319)) (lf 2007157)) (node (node (lf 9740205152083657170948) (lf 1135014320561684532) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9002857885867424759972) (lf 13289021510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101255893) (lf 140204511772894)) (node (node (lf 83418980840616371454885892) (lf 1144052856904466556) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810909) (lf 8707601867903835865096) (lf 68723570810909) (lf 68723570810909)) (lf 140202833862871) (lf 3490077)) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 114358739402766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16174882985) (lf 3162463))) (node (node (node (lf 1597579) (lf 1144021518205829148) (lf 1597579) (lf 1597579)) (node (lf 11745419407) (lf 806221308240166920) (lf 11745419407) (lf 11745419407)) (node (lf 1513271052884099144) (lf 7674728330355460833316) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549813)) (node (node (lf 17985282052) (lf 1035935129564659776) (lf 17985282052) (lf 17985282052)) (node (lf 2023615) (lf 2023552) (lf 2023615) (lf 2023615)) (lf 16711950537) (lf 70926889590849)) (node (node (lf 14429659287) (lf 138550009004156) (lf 14429659287) (lf 14429659287)) (node (lf 139100905971885) (lf 8707502790911056789516) (lf 139100905971885) (lf 139100905971885)) (lf 15772475619) (lf 3473717)) (node (node (lf 811043) (lf 1008905284121002036) (lf 811043) (lf 811043)) (node (lf 44535120453641) (lf 1062927585975828494) (lf 44535120453641) (lf 44535120453641)) (lf 200119438647396) (lf 3342701))) (node (node (node (lf 9463472261) (lf 963877533915988008) (lf 9463472261) (lf 9463472261)) (node (lf 12953395345) (lf 1062947927746248716) (lf 12953395345) (lf 12953395345)) (lf 5839151123) (lf 2040053)) (node (node (lf 6420178585566483398790) (lf 1026937276360065108) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953526453) (lf 8190984947447971807240) (lf 12953526453) (lf 12953526453)) (lf 12765696389844703002650) (lf 3482023)) (node (node (lf 50031738724379) (lf 7084360455804573614104) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114341567) (lf 129751768203276) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 3178821)) (node (node (lf 8412526040113757855906) (lf 1117015864433901664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399305) (lf 8191093040436098662420) (lf 14027399305) (lf 14027399305)) (lf 8523751471) (lf 3539321))) (node (node (node (lf 9597689991) (lf 138551552737404) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 12013748250) (lf 1466531) (lf 1466531)) (lf 1745045) (lf 70926889607277)) (node (node (lf 1543675923) (lf 1135030264486920288) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393243) (lf 6051225685288554807304) (lf 138001394393243) (lf 138001394393243)) (lf 1135030266031145164) (lf 3244303)) (node (node (lf 33537051025421) (lf 7379508363183486566428) (lf 33537051025421) (lf 33537051025421)) (node (lf 811075) (lf 8707754992490189996044) (lf 811075) (lf 811075)) (lf 16175128805) (lf 3178833)) (node (node (lf 1333096278779019300) (lf 9150449850652492824628) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8634058124478226382986) (lf 7231862351899992031258) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 679987) (lf 116561319952468)))) (node (node (node (node (lf 286739) (lf 1135014318682636312) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 9372026958916594040896) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 129755526299716) (lf 6375989263) (lf 6375989263)) (lf 8389566565)) (node (node (lf 6198790635083801870468) (lf 954870335869190202) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 466967) (lf 13960110160) (lf 466967) (lf 466967)) (lf 15101255881) (lf 70927023841401)) (node (node (lf 6641530511650192507012) (lf 810733704497758236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115557187765) (lf 7305793433487435923464) (lf 106115557187765) (lf 106115557187765)) (lf 9371954918371161194702) (lf 3326245)) (node (node (lf 105014032031887) (lf 9150666010240467468316) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 7305649321597894688782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1080990369708572840) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 963877533244899358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953444525) (lf 9395658764) (lf 12953444525) (lf 12953444525)) (node (lf 123709085524113) (lf 7305793462074738245692) (lf 123709085524113) (lf 123709085524113)) (lf 9298276040562678857908)) (node (node (lf 7526974222789667537028) (lf 1144021520621748288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361316282518) (lf 1112503468176310308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1117015867253227720) (lf 70926621089889)) (node (node (lf 31337759285257) (lf 1026922979286351930) (lf 31337759285257) (lf 31337759285257)) (node (lf 9298023808194401697964) (lf 7231790286609372577804) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 59930162520133) (lf 3408183)) (node (node (lf 55528088969251) (lf 1135006073687605300) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512069) (lf 8707556838504631844884) (lf 13490512069) (lf 13490512069)) (lf 139104127639725) (lf 3309935))) (node (node (node (lf 10000375941) (lf 1116999921246863400) (lf 10000375941) (lf 10000375941)) (node (lf 864786797510852752) (lf 1112479277443743758) (lf 864786797510852752) (lf 864786797510852752)) (lf 64327135043605) (lf 8389615675)) (node (node (lf 7600842271574514024582) (lf 1135023667417153620) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526441) (lf 5682236760618164142088) (lf 12953526441) (lf 12953526441)) (lf 1794203) (lf 3178761)) (node (node (lf 10404224882845128286226) (lf 9150593950447406153752) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114325167) (lf 7305649320498383061004) (lf 17114325167) (lf 17114325167)) (lf 16443547813) (lf 3293509)) (node (node (lf 8412526040113757855876) (lf 1144046258291196016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 181425459019842) (lf 8707709960891962720276) (lf 181425459019842) (lf 181425459019842)) (lf 1974385) (lf 3416479))) (node (node (node (lf 10134610055) (lf 1008913530592428078) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 882803943590625306) (lf 31339638464533) (lf 31339638464533)) (lf 14295802005) (lf 16980599021)) (node (node (lf 82814444134824463330082835) (lf 1117018065000661092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126003273486450842) (lf 90169080578056) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1135026967093543068) (lf 3227925)) (node (node (lf 1279055281468375052) (lf 8855247889082935050268) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1859779) (lf 936825696897597452) (lf 1859779) (lf 1859779)) (lf 16712081639) (lf 3342673)) (node (node (lf 12416524453) (lf 9371954894725486215220) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 103365099356196) (lf 14027432077) (lf 14027432077)) (lf 2007267) (lf 126456924602470)))) (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 9372081006510169096264) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 13288603718) (lf 14027448463) (lf 14027448463)) (lf 7852564533)) (node (node (lf 7379454317793767399558) (lf 1116999922454822970) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515687) (lf 16577708126) (lf 1515687) (lf 1515687)) (lf 14430052505) (lf 70927023808625)) (node (node (lf 7822230220957683957892) (lf 1080956279210246184) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139100906021037) (lf 891787501600555016) (lf 139100906021037) (lf 139100906021037)) (lf 193522637217886) (lf 3457321)) (node (node (lf 999886538786652302) (lf 1008900885806055464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466157489772093634) (lf 7305757407988951777294) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906726115) (lf 3457381))) (node (node (node (lf 2483101701) (lf 1116999920575774750) (lf 2483101701) (lf 2483101701)) (node (lf 12953444497) (lf 806234502648332300) (lf 12953444497) (lf 12953444497)) (node (lf 8855378520966094717072) (lf 8707755023276515573828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974935)) (node (node (lf 1171471) (lf 1026930679290298440) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 1112497972765573188) (lf 3825639449) (lf 3825639449)) (lf 1117015867253129368) (lf 116061638510497148659695712)) (node (node (lf 1261038683667218440) (lf 1135017066924834888) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9298023808193998979228) (lf 7305604284502109274124) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 59930162274341) (lf 3506491)) (node (node (lf 10773348921001831055364) (lf 1116994973712973882) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646791) (lf 108861583835156) (lf 1646791) (lf 1646791)) (lf 9298240007368016167116) (lf 3391859))) (node (node (node (lf 13221666949) (lf 107214867365946) (lf 13221666949) (lf 13221666949)) (node (lf 1080969475363504272) (lf 78073916481550) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 12544308434414017740820) (lf 16980599003)) (node (node (lf 114908697059465) (lf 1080981571400237142) (lf 114908697059465) (lf 114908697059465)) (node (lf 9150449853405299277976) (lf 7674485120582419595272) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14698569883) (lf 3178765)) (node (node (lf 102815008792731) (lf 837764099160358940) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441222253865320504) (lf 738667313292935180) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 9003074083391570215076) (lf 3227975)) (node (node (lf 6912598055) (lf 8265006131814288850990) (lf 6912598055) (lf 6912598055)) (node (lf 1925325) (lf 90170288537626) (lf 1925325) (lf 1925325)) (lf 70926084186193) (lf 107212853870620))) (node (node (node (lf 13356032135) (lf 1135014320159031342) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 16577232932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12618104422856248672278) (lf 139104664527037)) (node (node (lf 1220629) (lf 1117019164512288870) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 114358336749576) (lf 35738222026781) (lf 35738222026781)) (lf 69825498701915) (lf 3424537)) (node (node (lf 103914386186381) (lf 7822284264148849655836) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940559313576148996) (lf 7674512145478718750734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15503794345) (lf 3490133)) (node (node (lf 12416524425) (lf 8855301948771138011194) (lf 12416524425) (lf 12416524425)) (node (lf 1941709) (lf 122056797306916) (lf 1941709) (lf 1941709)) (lf 2023651) (lf 139651064135806)))) (node (node (node (node (lf 1204359) (lf 1026927927893983260) (lf 1204359) (lf 1204359)) (node (lf 516143) (lf 9298276037806919712880) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 129757271130206) (lf 1712209) (lf 1712209)) (lf 16712114389)) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 1466535) (lf 16577822828) (lf 1466535) (lf 1466535)) (lf 15101239449) (lf 70927023743041)) (node (node (lf 5838675991) (lf 109962706681928) (lf 5838675991) (lf 5838675991)) (node (lf 106115557073053) (lf 6051171644292049518604) (lf 106115557073053) (lf 106115557073053)) (lf 1843409) (lf 3244331)) (node (node (lf 1335331) (lf 1008901985586118702) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8707754993589701623822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727060930661) (lf 3178861))) (node (node (node (lf 4630618117) (lf 878300894658461736) (lf 4630618117) (lf 4630618117)) (node (lf 16174653609) (lf 891789700019830796) (lf 16174653609) (lf 16174653609)) (node (lf 5839167571) (lf 936857582734803014) (lf 5839167571) (lf 5839167571)) (lf 2023639)) (node (node (lf 9961593105864873598982) (lf 1135017070347386952) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8120705081) (lf 1062958375723958342) (lf 8120705081) (lf 8120705081)) (lf 8255168603) (lf 3252619)) (node (node (lf 10268876937) (lf 7822122132363240767512) (lf 10268876937) (lf 10268876937)) (node (lf 4228341791) (lf 107761535320076) (lf 4228341791) (lf 4228341791)) (lf 13134604257418382180388) (lf 3375425)) (node (node (lf 99517413531813) (lf 1135012670757371968) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 9933160468) (lf 14027399365) (lf 14027399365)) (lf 9298226494919463764140) (lf 3408249))) (node (node (node (lf 1543577607) (lf 123158389948512) (lf 1543577607) (lf 1543577607)) (node (lf 417827) (lf 846775146168942612) (lf 417827) (lf 417827)) (lf 14295916741) (lf 16846250171)) (node (node (lf 14026940557) (lf 1026943873429831776) (lf 14026940557) (lf 14026940557)) (node (lf 8254890043) (lf 6051198663690790535176) (lf 8254890043) (lf 8254890043)) (lf 16980385997) (lf 3293453)) (node (node (lf 8043618172539877081226) (lf 1008900885000749084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 7674728317161321299980) (lf 1597507) (lf 1597507)) (lf 13208400238163494748198) (lf 3195211)) (node (node (lf 8486285992611741450374) (lf 7084387492795500675124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 114359544709146) (lf 1794243) (lf 1794243)) (lf 1974481) (lf 107214061830190))) (node (node (node (lf 40134926082057) (lf 1008913530995081268) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915996881045) (lf 13154803780) (lf 103915996881045) (lf 103915996881045)) (lf 14430134471) (lf 2089087)) (node (node (lf 46731190542357) (lf 1135039060579942512) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 6936714436824497684488) (lf 68723570860061) (lf 68723570860061)) (lf 52232909938719) (lf 3244315)) (node (node (lf 10537312397) (lf 8265042150715703230492) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 90169483231246) (lf 125908377182341) (lf 125908377182341)) (lf 16711983305) (lf 3424599)) (node (node (lf 19998916654) (lf 8265096213702441074752) (lf 19998916654) (lf 19998916654)) (node (lf 5436465223) (lf 108864268189756) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 878304192119652376))))) (node (node (node (node (node (lf 286725) (lf 1026927927625547800) (lf 286725) (lf 286725)) (node (lf 12684992653) (lf 9371954901322555981888) (lf 12684992653) (lf 12684992653)) (node (lf 647239) (lf 108864805060676) (lf 647239) (lf 647239)) (lf 8389599349)) (node (node (lf 84122371432581) (lf 1144021519816441908) (lf 84122371432581) (lf 84122371432581)) (node (lf 9002857885867424759956) (lf 13288529990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430150857) (lf 140204511772862)) (node (node (lf 99516339658901) (lf 702645114417414168) (lf 99516339658901) (lf 99516339658901)) (node (lf 11658900736126696767516) (lf 738665114269679624) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 123710025097375) (lf 3408159)) (node (node (lf 52228882915343) (lf 9150593952646429409308) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 122055320911886) (lf 1630279) (lf 1630279)) (lf 16711753897) (lf 3318163))) (node (node (node (lf 1335443) (lf 878300893987373086) (lf 1335443) (lf 1335443)) (node (lf 12819226767) (lf 12013600776) (lf 12819226767) (lf 12819226767)) (node (lf 1513271053890756686) (lf 8707745998485074772004) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547861)) (node (node (lf 147336437276676) (lf 1080971125838446656) (lf 147336437276676) (lf 147336437276676)) (node (lf 1368215) (lf 882803944261713956) (lf 1368215) (lf 1368215)) (lf 15101141145) (lf 70926889525345)) (node (node (lf 14429708439) (lf 139649520631934) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971869) (lf 639588121490604044) (lf 139100905971869) (lf 139100905971869)) (lf 15504007331) (lf 3506485)) (node (node (lf 11208532131) (lf 1026919682630516788) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 84672327663636) (lf 44535120437257) (lf 44535120437257)) (lf 1639378441600868452) (lf 3162479))) (node (node (node (lf 10000343173) (lf 1008913530189774888) (lf 10000343173) (lf 10000343173)) (node (lf 16174817449) (lf 1112518859728715788) (lf 16174817449) (lf 16174817449)) (lf 8043744303020015894674) (lf 2039993)) (node (node (lf 7600770206283894702214) (lf 1035944475614822484) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622761) (lf 8707493781512778776584) (lf 12416622761) (lf 12416622761)) (lf 1827035) (lf 3514795)) (node (node (lf 50029859659795) (lf 7822284261949826400280) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819325087) (lf 9396289548) (lf 12819325087) (lf 12819325087)) (lf 15906676933) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 1144037462198173792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399305) (lf 8707601874500905631764) (lf 14027399305) (lf 14027399305)) (lf 8523669551) (lf 3187075))) (node (node (node (lf 10134560903) (lf 139651064365182) (lf 10134560903) (lf 10134560903)) (node (lf 1466515) (lf 10335739930) (lf 1466515) (lf 1466515)) (lf 16443416773) (lf 70926889558125)) (node (node (lf 1812111379) (lf 1144037463741677664) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221082) (lf 7305604282303086018568) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008926177527169180) (lf 3293455)) (node (node (lf 33537050976269) (lf 7822230220953321111580) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 891789700623810572) (lf 1614019) (lf 1614019)) (lf 16711999717) (lf 3211601)) (node (node (lf 10920724715757726105608) (lf 9371810779537410097204) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027432133) (lf 7231970438291049119770) (lf 14027432133) (lf 14027432133)) (lf 111830139851395718072385586) (lf 117660831580246)))) (node (node (node (node (lf 548899) (lf 1144021517937393688) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 9298276011418640646208) (lf 130303739076749) (lf 130303739076749)) (node (lf 647183) (lf 13154385988) (lf 647183) (lf 647183)) (lf 8389566549)) (node (node (lf 7379382255801213173892) (lf 1008913531397734458) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93696104730989123072213014) (lf 13959618640) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16711950551) (lf 70927023841393)) (node (node (lf 7822122132367603810436) (lf 900805697045331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139101174472891) (lf 7674737322161552801800) (lf 139101174472891) (lf 139101174472891)) (lf 8265145767599913156766) (lf 3375401)) (node (node (lf 122606218076303) (lf 7084360459103108497438) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217785703672605851654) (lf 7674584203072756809742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1117019166727536808) (lf 3514795))) (node (node (node (lf 1089541) (lf 1008913529518686238) (lf 1089541) (lf 1089541)) (node (lf 11745468561) (lf 12013633548) (lf 11745468561) (lf 11745468561)) (node (lf 132506252353681) (lf 8707746011679214305340) (lf 132506252353681) (lf 132506252353681)) (lf 991351)) (node (node (lf 7527046280383705464964) (lf 954873085252239432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515577) (lf 1062947929356861476) (lf 1515577) (lf 1515577)) (lf 1008923978503880856) (lf 70926621089857)) (node (node (lf 1261021641035644936) (lf 1080969473349779520) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9298023808194401697948) (lf 7674512144379207122956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 59930162520101) (lf 3506487)) (node (node (lf 55528894308389) (lf 1144013272942362676) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 90169885884436) (lf 14027399367) (lf 14027399367)) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 11074117765) (lf 1135014319756378152) (lf 11074117765) (lf 11074117765)) (node (lf 1080969475363537064) (lf 891811142040076302) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 1531287650685304900) (lf 8523833403)) (node (node (lf 79724190736521) (lf 1144030866671910996) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526425) (lf 78074452492296) (lf 12953526425) (lf 12953526425)) (lf 14967070931) (lf 3211529)) (node (node (lf 10404368998033204142098) (lf 7895963154052764991516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114325151) (lf 7674584201973245181964) (lf 17114325151) (lf 17114325151)) (lf 15369543845) (lf 3342661)) (node (node (lf 1368103) (lf 1135043457082949752) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 7305793440084505690132) (lf 1695949) (lf 1695949)) (lf 8657969261) (lf 3383707))) (node (node (node (lf 11208351879) (lf 1035935128356700206) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 11006271524) (lf 33538661720085) (lf 33538661720085)) (lf 16443416725) (lf 139105067180221)) (node (node (lf 10403094675) (lf 1135032463510175844) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 103363220307976) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1135030265628426396) (lf 3277077)) (node (node (lf 86322065875085) (lf 9150395794262824747036) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1062926486464200716) (lf 1613893) (lf 1613893)) (lf 16175128777) (lf 3375445)) (node (node (lf 11342749833) (lf 9150666023434607001652) (lf 11342749833) (lf 11342749833)) (node (lf 1679557) (lf 107763145932836) (lf 1679557) (lf 1679557)) (lf 2007251) (lf 131954482741360)))) (node (node (node (node (lf 1204357) (lf 954870333855924252) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 9150666047623862812768) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 122059750096976) (lf 14966972615) (lf 14966972615)) (lf 7852433461)) (node (node (lf 7379454317793767399556) (lf 1135014320964337722) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1515671) (lf 15838576691) (lf 1515671) (lf 1515671)) (lf 16711868569) (lf 70927023808609)) (node (node (lf 7822230220957885309060) (lf 98967590404148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139100906021021) (lf 936823497874341896) (lf 139100906021021) (lf 139100906021021)) (lf 1843423) (lf 3522857)) (node (node (lf 999903581552459926) (lf 8265006128515753967656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7896134315035445444742) (lf 8707709957593427836942) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846266603) (lf 3506533))) (node (node (node (lf 4630585349) (lf 1135014319085289502) (lf 4630585349) (lf 4630585349)) (node (lf 16174817455) (lf 1112479277309526028) (lf 16174817455) (lf 16174817455)) (node (lf 8855446076609906966672) (lf 8707800059272789360708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2040055)) (node (node (lf 1216014782356905990) (lf 1035937878545055816) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8120639541) (lf 936856486645727300) (lf 8120639541) (lf 8120639541)) (lf 1117015867118911640) (lf 3162371)) (node (node (lf 1261038683667202056) (lf 1144024266179592264) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362592315) (lf 7674539165976971395084) (lf 4362592315) (lf 4362592315)) (lf 64328208785445) (lf 3277117)) (node (node (lf 10773348927598900822020) (lf 1135009372222488634) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 114359142055956) (lf 13490512009) (lf 13490512009)) (lf 9298240007368016167084) (lf 3506547))) (node (node (node (lf 13221798021) (lf 107215270019136) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475229286544) (lf 12013699092) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 1531287650685190164) (lf 16980598971)) (node (node (lf 14026940559) (lf 1117010368419266646) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 8190993954647226564616) (lf 1531963) (lf 1531963)) (lf 16846119067) (lf 3195149)) (node (node (lf 6862900449933387776138) (lf 864785696924631068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575613) (lf 7231970430594467725324) (lf 12953575613) (lf 12953575613)) (lf 1892455) (lf 3342663)) (node (node (lf 15503532199) (lf 8486403089496225153070) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 103364428267546) (lf 1695939) (lf 1695939)) (lf 16175177937) (lf 107212988088350))) (node (node (node (lf 7305658333200028598407) (lf 878304193998700596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568007182266614972436) (lf 12617932860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 12618104419007622332438) (lf 16980549821)) (node (node (lf 46730922074131) (lf 1135033563021803622) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723839311931) (lf 122054918258696) (lf 68723839311931) (lf 68723839311931)) (lf 69825498701911) (lf 3473689)) (node (node (lf 10537361549) (lf 7896071240443822080028) (lf 10537361549) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 8707529813608332689422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712081637) (lf 3539285)) (node (node (lf 1515689) (lf 9150449853951027707962) (lf 1515689) (lf 1515689)) (node (lf 1679501) (lf 129753378816036) (lf 1679501) (lf 1679501)) (lf 2023603) (lf 878287699444989976)))) (node (node (node (node (lf 1335431) (lf 1080971123422527516) (lf 1335431) (lf 1335431)) (node (lf 385039) (lf 9372063014101892137072) (lf 385039) (lf 385039)) (node (lf 62128917192777) (lf 14899216478) (lf 62128917192777) (lf 62128917192777)) (lf 16712114357)) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 1466519) (lf 1048627) (lf 1466519) (lf 1466519)) (lf 16711852233) (lf 70927023611969)) (node (node (lf 2080563219) (lf 123156846215264) (lf 2080563219) (lf 2080563219)) (node (lf 139101174472877) (lf 6936615359831718608908) (lf 139101174472877) (lf 139101174472877)) (lf 6913040483) (lf 3309867)) (node (node (lf 2617548835) (lf 837768498280611892) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8707800029585975410702) (lf 1646665) (lf 1646665)) (lf 1639378441600868452) (lf 3195245))) (node (node (node (lf 2483200005) (lf 878307491728326696) (lf 2483200005) (lf 2483200005)) (node (lf 12953428113) (lf 936825693676134412) (lf 12953428113) (lf 12953428113)) (lf 6107603027) (lf 2039929)) (node (node (lf 96217938927759) (lf 1144024269602144328) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825541145) (lf 76974940848136) (lf 3825541145) (lf 3825541145)) (lf 6376087579) (lf 3318163)) (node (node (lf 12416393353) (lf 8412417942723020161048) (lf 12416393353) (lf 12416393353)) (node (lf 4228243487) (lf 108861046964236) (lf 4228243487) (lf 4228243487)) (lf 15906676963) (lf 3408193)) (node (node (lf 125906229502117) (lf 1144019870012129344) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 6936714443421567451156) (lf 1646789) (lf 1646789)) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 2617319431) (lf 125357413204068) (lf 2617319431) (lf 2617319431)) (node (lf 417811) (lf 846758101792555028) (lf 417811) (lf 417811)) (lf 14295916693) (lf 16846119099)) (node (node (lf 14026940553) (lf 1035951072684589152) (lf 14026940553) (lf 14026940553)) (node (lf 4228341787) (lf 7305577260705321746440) (lf 4228341787) (lf 4228341787)) (lf 16980385949) (lf 3326221)) (node (node (lf 1286173) (lf 1116987276057837596) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 8191237151226128269324) (lf 565315) (lf 565315)) (lf 15504007367) (lf 3260747)) (node (node (lf 1384489) (lf 8855274923874838855732) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 122056126218266) (lf 1925315) (lf 1925315)) (lf 958547) (lf 107214464483380))) (node (node (node (lf 9740205143286557491204) (lf 1026927929504596020) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702859460773) (lf 13154312260) (lf 134702859460773) (lf 134702859460773)) (lf 14967038151) (lf 8658083963)) (node (node (lf 46732801155093) (lf 1144046259834699888) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 7305649318299359805448) (lf 35738221977629) (lf 35738221977629)) (lf 69825364418591) (lf 3277083)) (node (node (lf 12684861589) (lf 8265096193911231774748) (lf 12684861589) (lf 12684861589)) (node (lf 8412670172896167502018) (lf 103363622961166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16711983273) (lf 3473751)) (node (node (lf 19998916642) (lf 8265105220901695832128) (lf 19998916642) (lf 19998916642)) (node (lf 6376005711) (lf 114361826410556) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 878307490654584856))))) (node (node (node (node (node (lf 155655) (lf 1080971123154092056) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 9150666030031676768320) (lf 15906349229) (lf 15906349229)) (node (lf 5302181903) (lf 114362363281476) (lf 5302181903) (lf 5302181903)) (lf 8121131093)) (node (node (lf 92919001391241) (lf 878307492936286266) (lf 92919001391241) (lf 92919001391241)) (node (lf 9002839869819446395028) (lf 16577511494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16711868629) (lf 1148555360443547838)) (node (node (lf 117110136316053) (lf 756690508969213980) (lf 117110136316053) (lf 117110136316053)) (node (lf 11658900734477227950108) (lf 7231970428395444469768) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 140202833862815) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 8855464061865049227292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 56630687899719) (lf 129751902421006) (lf 56630687899719) (lf 56630687899719)) (lf 1117024664420122824) (lf 3342687))) (node (node (node (lf 1597587) (lf 878307491057238046) (lf 1597587) (lf 1597587)) (node (lf 104465350049934) (lf 891787497708085256) (lf 104465350049934) (lf 104465350049934)) (node (lf 1513271053890756680) (lf 7674737337554715590692) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547829)) (node (node (lf 86321394720901) (lf 1116999922857476160) (lf 86321394720901) (lf 86321394720901)) (node (lf 2023591) (lf 1112496871106445348) (lf 2023591) (lf 2023591)) (lf 16711950489) (lf 70926889525313)) (node (node (lf 1253401) (lf 900815592649981998) (lf 1253401) (lf 1253401)) (node (lf 139100905906333) (lf 81373255860236) (lf 139100905906333) (lf 139100905906333)) (lf 8634112179769926238370) (lf 3522869)) (node (node (lf 15235063971) (lf 1080962878159061044) (lf 15235063971) (lf 15235063971)) (node (lf 1477224663142154308) (lf 7231817312605183361044) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 139104396091627) (lf 3211631))) (node (node (node (lf 11074084997) (lf 1026927928699289640) (lf 11074084997) (lf 11074084997)) (node (lf 16174620817) (lf 12013649934) (lf 16174620817) (lf 16174620817)) (lf 1744981) (lf 2056315)) (node (node (lf 7600842263877932630150) (lf 1080980471888609364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622745) (lf 630578723212591112) (lf 12416622745) (lf 12416622745)) (lf 1794259) (lf 3547567)) (node (node (lf 50031738740763) (lf 8265006119719660945432) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 6936714439023520940044) (lf 17114325179) (lf 17114325179)) (lf 15906676901) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 1117024660526923888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646729) (lf 7231970434992514236436) (lf 1646729) (lf 1646729)) (lf 1648386740367179854) (lf 3219847))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 16577151002) (lf 1482805) (lf 1482805)) (lf 14295802005) (lf 70926889492541)) (node (node (lf 5570207763) (lf 1035953271707844708) (lf 5570207763) (lf 5570207763)) (node (lf 1126004373065261234) (lf 7674539163777948139528) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1135030266031145116) (lf 3326223)) (node (node (lf 1279055281468424212) (lf 8264952078723155656732) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1630403) (lf 8191291194421656813580) (lf 1630403) (lf 1630403)) (lf 15504023753) (lf 3244369)) (node (node (lf 1333096278779019272) (lf 8855446060660679245876) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1712333) (lf 7674737332057157451802) (lf 1712333) (lf 1712333)) (lf 2023669) (lf 123158389719136)))) (node (node (node (node (lf 9518817198302440767492) (lf 878300893853155356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812884109) (lf 9372062987713613070400) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448519) (lf 114362497499206) (lf 14027448519) (lf 14027448519)) (lf 8389566517)) (node (node (lf 7379454313395251101828) (lf 1026927929907249210) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515699) (lf 16577593424) (lf 1515699) (lf 1515699)) (lf 15101255833) (lf 70927023841377)) (node (node (lf 7822230220957885309074) (lf 1116978479159509020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916399665309) (lf 8191246156226359771144) (lf 103916399665309) (lf 103916399665309)) (lf 1843297) (lf 3408169)) (node (node (lf 122606218043535) (lf 8265006123018195828766) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821735768159698950) (lf 738668412804562958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1117024664419893416) (lf 3309923))) (node (node (node (lf 872488965) (lf 1026927928028200990) (lf 872488965) (lf 872488965)) (node (lf 16174669997) (lf 9396215820) (lf 16174669997) (lf 16174669997)) (node (lf 8855446076609906966728) (lf 8707755018878469062716) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1040503)) (node (node (lf 7527046286980976582794) (lf 963880284506996808) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362543157) (lf 882808885621522483) (lf 4362543157) (lf 4362543157)) (lf 1117015867253227672) (lf 70926620958785)) (node (node (lf 1261038683667218452) (lf 1026930675867746376) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9298023808194401632412) (lf 84671790792716) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 55531981545509) (lf 3522871)) (node (node (lf 10773132748219717271556) (lf 864793394579767354) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 103364025614356) (lf 14027399367) (lf 14027399367)) (lf 139104396091565) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1144021519011135528) (lf 13221601413) (lf 13221601413)) (node (lf 1080959579624636560) (lf 936847138313863182) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 1531270608053633044) (lf 17114833147)) (node (node (lf 9731956877) (lf 1008923977362178134) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 6936615357632695353352) (lf 16711688377) (lf 16711688377)) (lf 16846151899) (lf 3227913)) (node (node (lf 10404369013426366930962) (lf 9150341751067296202780) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1581121) (lf 8191093036038052151308) (lf 1581121) (lf 1581121)) (lf 134706081079493) (lf 3162439)) (node (node (lf 3154452519) (lf 1144050656337707128) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 8707745989688981749780) (lf 1679555) (lf 1679555)) (lf 7584194641) (lf 3309953))) (node (node (node (lf 13355835527) (lf 1080971124630487086) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 12013830180) (lf 64324987297813) (lf 64324987297813)) (lf 1761367) (lf 16980598973)) (node (node (lf 10403111059) (lf 1144039662764933220) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 107761266884616) (lf 1548349) (lf 1548349)) (lf 1826911) (lf 3375385)) (node (node (lf 103914386186389) (lf 8855274910680699322396) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 81373390077966) (lf 55531042054213) (lf 55531042054213)) (lf 16175128745) (lf 3391829)) (node (node (lf 1384613) (lf 9372026952319524274228) (lf 1384613) (lf 1384613)) (node (lf 15906480325) (lf 108862657576996) (lf 15906480325) (lf 15906480325)) (lf 2007219) (lf 136352529252472)))) (node (node (node (node (lf 1335429) (lf 963877533110681628) (lf 1335429) (lf 1335429)) (node (lf 385063) (lf 9372026976508780085344) (lf 385063) (lf 385063)) (node (lf 13893165199) (lf 129756331606096) (lf 13893165199) (lf 13893165199)) (lf 16980582645)) (node (node (lf 1155211) (lf 1144021520219095098) (lf 1155211) (lf 1155211)) (node (lf 2023609) (lf 15839158380) (lf 2023609) (lf 2023609)) (lf 15101239497) (lf 70927023808577)) (node (node (lf 2080579607) (lf 102266125287482) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138589) (lf 8707863076682223829000) (lf 106115557138589) (lf 106115557138589)) (lf 15101321425) (lf 3162411)) (node (node (lf 999903581552459918) (lf 8855446054063609479208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486430125394151096454) (lf 8707745986390446866446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 137454793089250) (lf 3539301))) (node (node (node (lf 1409392645) (lf 1144021518340046878) (lf 1409392645) (lf 1409392645)) (node (lf 16174669969) (lf 891789696731340812) (lf 16174669969) (lf 16174669969)) (node (lf 8855446076609906933904) (lf 936856483223175236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2089207)) (node (node (lf 1216014783430647814) (lf 1080973874818842696) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362543145) (lf 1112503470323793988) (lf 4362543145) (lf 4362543145)) (lf 1794139) (lf 3195139)) (node (node (lf 10268893333) (lf 7084252369413516525592) (lf 10268893333) (lf 10268893333)) (node (lf 4362592303) (lf 90169349013516) (lf 4362592303) (lf 4362592303)) (lf 13134604257418382426148) (lf 3309885)) (node (node (lf 10773348927599102173188) (lf 1008911881190768704) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13490512009) (lf 122055723565076) (lf 13490512009) (lf 13490512009)) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 1105927) (lf 109964250415176) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 16577101844) (lf 434227) (lf 434227)) (lf 1745107) (lf 17114816747)) (node (node (lf 9731940489) (lf 1135024766928781398) (lf 9731940489) (lf 9731940489)) (node (lf 4228358203) (lf 639585922467348488) (lf 4228358203) (lf 4228358203)) (lf 16980386005) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 900814493943660572) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559225) (lf 8707709956493916209164) (lf 12953559225) (lf 12953559225)) (lf 6913024071) (lf 3457353)) (node (node (lf 15503515811) (lf 8855337970971087274030) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 107762474844186) (lf 1794255) (lf 1794255)) (lf 1974509) (lf 107213659177000))) (node (node (node (lf 1122313) (lf 878307492533633076) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 12617441340) (lf 103916265447589) (lf 103916265447589)) (lf 12618104422856248573974) (lf 16980484285)) (node (node (lf 29139004465171) (lf 1144040762276560998) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504349) (lf 129751499767816) (lf 33539064504349) (lf 33539064504349)) (lf 53332690001951) (lf 3162395)) (node (node (lf 12684861595) (lf 8412580074508629049372) (lf 12684861595) (lf 12684861595)) (node (lf 11953940565910645915652) (lf 666610818766503950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175112393) (lf 3359063)) (node (node (lf 1384585) (lf 9372026955618059157562) (lf 1384585) (lf 1384585)) (node (lf 15906480269) (lf 11006902308) (lf 15906480269) (lf 15906480269)) (lf 2056419) (lf 107213927677976)))) (node (node (node (node (lf 1597575) (lf 1116999920441557020) (lf 1597575) (lf 1597575)) (node (lf 3154436111) (lf 9372081028500401651824) (lf 3154436111) (lf 3154436111)) (node (lf 12396716473473078771784) (lf 15838740588) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549861)) (node (node (lf 147336437276676) (lf 1008913531800387648) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564839) (lf 1466496) (lf 1564839) (lf 1564839)) (lf 14295834777) (lf 70926889590897)) (node (node (lf 5838725143) (lf 131952939237488) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472861) (lf 7305550241306580729868) (lf 139101174472861) (lf 139101174472861)) (lf 13060754226330580041762) (lf 3326251)) (node (node (lf 303139) (lf 864790096044884020) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 936826796409225230) (lf 44535120453701) (lf 44535120453701)) (lf 200118633341028) (lf 3244397))) (node (node (node (lf 4630683653) (lf 900827139132686376) (lf 4630683653) (lf 4630683653)) (node (lf 16174817453) (lf 936847138179645452) (lf 16174817453) (lf 16174817453)) (lf 5704933395) (lf 13872528070710259515448)) (node (node (lf 113810124972175) (lf 963886881576763476) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639529) (lf 6051162634893771505672) (lf 8120639529) (lf 8120639529)) (lf 6107586587) (lf 3326211)) (node (node (lf 828746454143238280) (lf 6641584554839210524696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575611) (lf 114358605185036) (lf 12953575611) (lf 12953575611)) (lf 15369789637) (lf 3440961)) (node (node (lf 125906229436549) (lf 1144024268058640456) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 7231862348601457147924) (lf 13490495625) (lf 13490495625)) (lf 8523751527) (lf 3473785))) (node (node (node (lf 4764803079) (lf 131954482970736) (lf 4764803079) (lf 4764803079)) (node (lf 1482931) (lf 882803943187972116) (lf 1482931) (lf 1482931)) (lf 1745093) (lf 9372081034554964132026)) (node (node (lf 936828446616682632) (lf 1080987068958376032) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550665754) (lf 8707529810309797806088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980287645) (lf 3162383)) (node (node (lf 15944730714125) (lf 1135001674567352348) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 882782501369053196) (lf 581699) (lf 581699)) (lf 15503777959) (lf 3293515)) (node (node (lf 22542605918217) (lf 7822284277342989189172) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925339) (lf 129752707727386) (lf 1925339) (lf 1925339)) (lf 958515) (lf 107215269789760))) (node (node (node (lf 9740205152082650513412) (lf 1080971125033140276) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460757) (lf 16577495108) (lf 134702859460757) (lf 134702859460757)) (lf 14430036119) (lf 8658083935)) (node (node (lf 46732801187861) (lf 1135043458626453624) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311925) (lf 7674584199774221926408) (lf 68723839311925) (lf 68723839311925)) (lf 105785658228184424664121374) (lf 3293467)) (node (node (lf 12684861581) (lf 8265105201110486532124) (lf 12684861581) (lf 12684861581)) (node (lf 7822338331541218279556) (lf 107761669537806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712081609) (lf 3490135)) (node (node (lf 12684992677) (lf 8412724209487914467392) (lf 12684992677) (lf 12684992677)) (node (lf 663631) (lf 122058407919676) (lf 663631) (lf 663631)) (lf 1728691) (lf 900827138058944536))))) (node (node (node (node (node (lf 286727) (lf 1116999920173121560) (lf 286727) (lf 286727)) (node (lf 15906218125) (lf 9298239982621621616704) (lf 15906218125) (lf 15906218125)) (node (lf 778319) (lf 122058944790596) (lf 778319) (lf 778319)) (lf 8121131061)) (node (node (lf 110511187435657) (lf 900827140340645946) (lf 110511187435657) (lf 110511187435657)) (node (lf 9002857884217955877012) (lf 13959299123) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14430150809) (lf 140204243140798)) (node (node (lf 117110136348821) (lf 94568470151196) (lf 117110136348821) (lf 117110136348821)) (node (lf 11658900736126696718364) (lf 7305757404690416893960) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 140202699579551) (lf 3309861)) (node (node (lf 87421577519247) (lf 9150611967044938924060) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821735768226848834) (lf 9530507278) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1117024664420122792) (lf 3408225))) (node (node (node (lf 1597603) (lf 954870333990141982) (lf 1597603) (lf 1597603)) (node (lf 11745468585) (lf 806222408020246540) (lf 11745468585) (lf 11745468585)) (node (lf 114912858284177) (lf 936838891037130788) (lf 114912858284177) (lf 114912858284177)) (lf 16443416757)) (node (node (lf 95118293082253) (lf 1135014321366990912) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023575) (lf 1112497970618089508) (lf 2023575) (lf 2023575)) (lf 16711753881) (lf 70926889394241)) (node (node (lf 13745439023113) (lf 900818891184865332) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084401006900703232156) (lf 6936642381429482881036) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1876069) (lf 3359031)) (node (node (lf 1351717) (lf 1116991675178090548) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 7674539170375017906196) (lf 13490512069) (lf 13490512069)) (lf 139104127639781) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1080971124227833896) (lf 13221568645) (lf 13221568645)) (node (lf 16174817425) (lf 16577052686) (lf 16174817425) (lf 16174817425)) (lf 46734814781461) (lf 8389615707)) (node (node (lf 7600842271574581174410) (lf 1117009268907638868) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622837) (lf 5460875831733246869512) (lf 16711622837) (lf 16711622837)) (lf 2056411) (lf 3383707)) (node (node (lf 50031738707987) (lf 8855446045267516456984) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819226783) (lf 7231862344203410636812) (lf 12819226783) (lf 12819226783)) (lf 16443547845) (lf 3260741)) (node (node (lf 8412526040113556504708) (lf 1135039059036438640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 7305757411287486660628) (lf 745551) (lf 745551)) (lf 1648386740366983214) (lf 3375485))) (node (node (node (lf 13355786375) (lf 900827139535339566) (lf 13355786375) (lf 13355786375)) (node (lf 33538930286629) (lf 846775146571595802) (lf 33538930286629) (lf 33538930286629)) (lf 16443416773) (lf 14020102025499227619388)) (node (node (lf 1812127763) (lf 1080989267981631588) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 8707556831907562078216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1135030266031079580) (lf 3358995)) (node (node (lf 1279055281468424204) (lf 8412526031313100505116) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1728707) (lf 8707800028486463782924) (lf 1728707) (lf 1728707)) (lf 15504023721) (lf 3293521)) (node (node (lf 1384615) (lf 9150593965840568942644) (lf 1384615) (lf 1384615)) (node (lf 15906513101) (lf 8707800036183045177370) (lf 15906513101) (lf 15906513101)) (lf 2056437) (lf 125357412974692)))) (node (node (node (node (lf 1106053) (lf 878304192388087836) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 9372081002112122585152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966989007) (lf 129755660517446) (lf 14966989007) (lf 14966989007)) (lf 7852564565)) (node (node (lf 7379454317793297612932) (lf 1080971125435793466) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564857) (lf 14899634270) (lf 1564857) (lf 1564857)) (lf 16711868617) (lf 70927023841345)) (node (node (lf 7822230218758660702340) (lf 900812294115098664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139100906021045) (lf 8707754990291166740488) (lf 139100906021045) (lf 139100906021045)) (lf 70925010329681) (lf 3424553)) (node (node (lf 855771350710796430) (lf 9150449838557864919070) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 7231970431693979353102) (lf 127008023060679) (lf 127008023060679)) (lf 1117024664285675688) (lf 3391845))) (node (node (node (lf 1409359877) (lf 1080971123556745246) (lf 1409359877) (lf 1409359877)) (node (lf 12953444521) (lf 16577036300) (lf 12953444521) (lf 12953444521)) (node (lf 8265082710607389065360) (lf 7674737355146901635140) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974951)) (node (node (lf 7527046286980775231620) (lf 1008916280780783688) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825639465) (lf 882808889044140092) (lf 3825639465) (lf 3825639465)) (lf 1117010369560772760) (lf 70926084087873)) (node (node (lf 10330428896601853558792) (lf 1080973871396290632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9298010295745849426076) (lf 7231817308207136849932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 64328745918533) (lf 3440955)) (node (node (lf 10773348927599102173218) (lf 1008908582655885370) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455614601) (lf 107762072190996) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590573) (lf 3359091))) (node (node (node (lf 11074183301) (lf 107214464712756) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475363537040) (lf 1112503466699915278) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 1531287650685304852) (lf 16980599019)) (node (node (lf 9731956873) (lf 1026938375871692886) (lf 9731956873) (lf 9731956873)) (node (lf 16711622809) (lf 7305550239107557474312) (lf 16711622809) (lf 16711622809)) (lf 14967070875) (lf 3326217)) (node (node (lf 10404369013426501148690) (lf 810742501396086812) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1441187619047702584) (lf 8707601870102859120652) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 130307497435301) (lf 3211591)) (node (node (lf 6912548903) (lf 1144052855360962684) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 8707863083279293595668) (lf 1794253) (lf 1794253)) (lf 8657969233) (lf 107212585435160))) (node (node (node (lf 13355901063) (lf 1116999921649516590) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 11006828580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 52232641372183) (lf 16980549869)) (node (node (lf 14161240211) (lf 1080990367493259366) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 108860778528776) (lf 35738222026805) (lf 35738222026805)) (lf 53332690034775) (lf 3408153)) (node (node (lf 10537361557) (lf 7379562406379015110684) (lf 10537361557) (lf 10537361557)) (node (lf 11953868501719538221060) (lf 7305577264003856629774) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16711999657) (lf 3473749)) (node (node (lf 11342749833) (lf 8265006138411358617658) (lf 11342749833) (lf 11342749833)) (node (lf 13758931085) (lf 114360215797796) (lf 13758931085) (lf 13758931085)) (lf 2056439) (lf 138551552508028)))) (node (node (node (node (lf 1597573) (lf 1008913529384468508) (lf 1597573) (lf 1597573)) (node (lf 4228243471) (lf 9372063005305799114848) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 13959692368) (lf 14966972559) (lf 14966972559)) (lf 16712114405)) (node (node (lf 1171595) (lf 900827140743299136) (lf 1171595) (lf 1171595)) (node (lf 1564851) (lf 15838666860) (lf 1564851) (lf 1564851)) (lf 16711950549) (lf 70927023743073)) (node (node (lf 1677910023) (lf 105564660170816) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472885) (lf 78074720927756) (lf 139101174472885) (lf 139101174472885)) (lf 15101321425) (lf 3195179)) (node (node (lf 999903581552427150) (lf 9150593959243499175976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8486466154191170060422) (lf 7674737325460087685134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3539303))) (node (node (node (lf 2483134469) (lf 107213927809064) (lf 2483134469) (lf 2483134469)) (node (lf 11611218065) (lf 891811141905858572) (lf 11611218065) (lf 11611218065)) (node (lf 8855446076609772716176) (lf 8191291226307494019142) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2023655)) (node (node (lf 1216014783430770703) (lf 1117002671837872200) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4362543129) (lf 1062957276212330564) (lf 4362543129) (lf 4362543129)) (lf 6376087635) (lf 3227907)) (node (node (lf 10268893321) (lf 7379400274593406222360) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 103363488743436) (lf 4362592287) (lf 4362592287)) (lf 13134604253569890156580) (lf 3350935)) (node (node (lf 125906229436579) (lf 1116998272247857216) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 129752305074196) (lf 14027399365) (lf 14027399365)) (lf 9298240007368015970476) (lf 3375481))) (node (node (node (lf 1006706695) (lf 116561320181844) (lf 1006706695) (lf 1006706695)) (node (lf 483379) (lf 846758097833058324) (lf 483379) (lf 483379)) (lf 14295916741) (lf 17114816699)) (node (node (lf 114908697043081) (lf 1144031966183538774) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124059) (lf 81372987424776) (lf 4094124059) (lf 4094124059)) (lf 15101239453) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 954857689472204828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115624304824) (lf 846753704350023692) (lf 106115624304824) (lf 106115624304824)) (lf 6912794663) (lf 3162443)) (node (node (lf 15503581351) (lf 9371846805035894243374) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 108861986488346) (lf 1925327) (lf 1925327)) (lf 16175177937) (lf 13087637648))) (node (node (node (lf 22541666164743) (lf 954870335466537012) (lf 22541666164743) (lf 22541666164743)) (node (lf 134702859493557) (lf 13153894451) (lf 134702859493557) (lf 134702859493557)) (lf 14967038163) (lf 1139548161054703804)) (node (node (lf 29139004497941) (lf 1117024662070427760) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860085) (lf 9127854088) (lf 68723570860085) (lf 68723570860085)) (lf 69825498701855) (lf 3195163)) (node (node (lf 103914386137229) (lf 9150449837458353291292) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 84671925010446) (lf 125908377215173) (lf 125908377215173)) (lf 16175112361) (lf 3408215)) (node (node (lf 19998818338) (lf 8265042170506912530496) (lf 19998818338) (lf 19998818338)) (node (lf 1695823) (lf 107764756545596) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 878300893584719896)))) (node (node (node (node (lf 1204363) (lf 1135014318951071772) (lf 1204363) (lf 1204363)) (node (lf 4228243471) (lf 9372081032898448162936) (lf 4228243471) (lf 4228243471)) (node (lf 1513262256791076936) (lf 7231970443788607258660) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549845)) (node (node (lf 147336437276676) (lf 1026927930309902400) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564823) (lf 1048695) (lf 1564823) (lf 1564823)) (lf 16711852185) (lf 70926889590881)) (node (node (lf 10671562903) (lf 136350985748600) (lf 10671562903) (lf 10671562903)) (node (lf 103915996946589) (lf 8190993956846249820172) (lf 103915996946589) (lf 103915996946589)) (lf 15504023779) (lf 3391797)) (node (node (lf 319523) (lf 900818893063913524) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 8707863079980758712334) (lf 40136939708425) (lf 40136939708425)) (lf 200119438671981) (lf 3309933))) (node (node (node (lf 4630814725) (lf 954870334661230632) (lf 4630814725) (lf 4630814725)) (node (lf 16174653585) (lf 936825696293617676) (lf 16174653585) (lf 16174653585)) (lf 6107619411) (lf 1693419988264583224)) (node (node (lf 113811198828687) (lf 1008922877850550356) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 7305541231908302716936) (lf 8120639513) (lf 8120639513)) (lf 8255135771) (lf 3416479)) (node (node (lf 32437673631771) (lf 1008900884732313624) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 122055186694156) (lf 12953575583) (lf 12953575583)) (lf 130307497681093) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1026943871886327904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712329) (lf 7674584206371291693076) (lf 1712329) (lf 1712329)) (lf 7584145455) (lf 3506553))) (node (node (node (lf 4764852231) (lf 136352529481848) (lf 4764852231) (lf 4764852231)) (node (lf 1532083) (lf 1112496870032703508) (lf 1532083) (lf 1532083)) (lf 2007253) (lf 2072701)) (node (node (lf 1204243) (lf 1117015865977405536) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 84671522357256) (lf 105016045559963) (lf 105016045559963)) (lf 16980222109) (lf 3211535)) (node (node (lf 33537051025429) (lf 7084360458003596869660) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 8191246158425383026700) (lf 680003) (lf 680003)) (lf 1108012517094375590) (lf 3342667)) (node (node (lf 31338833158153) (lf 8265006135112823734324) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925259) (lf 10335813658) (lf 1925259) (lf 1925259)) (lf 811091) (lf 109964250185800))) (node (node (node (lf 9740205152083657170950) (lf 1116999922052169780) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6936804533563976614036) (lf 13288128563) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798001593970114710) (lf 70927023595583)) (node (node (lf 83417800140907063963435012) (lf 1144050657881211000) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311901) (lf 8191093033839028895752) (lf 68723839311901) (lf 68723839311901)) (lf 105785658228184424395685918) (lf 3326235)) (node (node (lf 846763051944411276) (lf 8855401011470265925660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412634141899923931268) (lf 108861181181966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712081577) (lf 3539291)) (node (node (lf 11611185293) (lf 8855446067257749012544) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 129754989428796) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450) (lf 954870333587488792))))))
set_option maxRecDepth 524288 in
private def p23942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd941cb439386ca0e4a292c3690a490dee1b1837a87030d8c1c0437f86c60dfa063c097018d030e04b80c2886f025c21b40ab812a02aa054c095015111fe31c847e9a370d8c68d4c85812a321267ac15d01c633d40514d81843602d26b7c35b1add35fe2ad85fe9adf35bc1b74d7d83da070a6abc4c71aad35ee1b283a71a3534c61f58d3099c3104c6704d7987960f542714d7784420aa23d4c7830f5135d629e85470bfd35ce1b1845d070135c633e85c68da71f143694d6f81f201ea6b4c7c51ad135b602f835d0d961b7c3a7807b00fa02cc05a838902320cec0e68d669ad700e429886b89ad300e4369c6d30141359e692807b18c30aec6304d65990e16726afc39d0072357c2104d63805a358a367c7370d9d358e6af8d5c9ac311b409284aa9abf1d8c6a5809e9abb0e84210409383ea0246048800f0125356e1b183eb08ba014c1be4c6380ba34920e4c28b0bc6318c39441c1839200540e04d59830e0aa26abc4c50bfd1ebe20187ae81170f140454d55967a05845ec472d85161cfc39646f78f8a1bda6a9c58f0b1a147c2af4d518b0e123c2c44d4f8c2a19da654c36307d60ef40238ca89a9b1b2c6a5c7c50da535261b383e09a8f0d8c029837e9a5702646954c4384be310a3c4c89d11521a4c45247158f121c52173c25f06860b9a6a2c25f05cd33ce2898cf28f631ec42f14d43829a00240fd4d41809205ac69fc0eb02211e6e00d81c281031e6c3e2876280ff0204000807e9a7b0efc2594c37877e10d2374c7b50dd11eee071814c8f131f0c3a047798f121eec3bc42e584be0b92065c0610082032c04647af87fa101c61b476d8f5e1db269dc7990b3d34e601283e09a6f194c1724d3587c234ce1b485fe8f4f31f43cc47338f4e1cca36dc7370db534c622e84e29a5f187c33b4d2d813203ac64c4d2b81d6133c0aa4d29805a0282693c6390c6a1422692c02d00f91bee3d386fa9a47347c0504d2184c609840144d1f98a2167a68ec2d7122933c601c8cf0803f007c00983f5015d346e02883eb08d20df268cc035014631442ce479f8f061e7a68bc3ef015d34561eb83dd0a151cf631a83450e791a1631a86849a27194c33b4d1184ba040c162828285c7097c1714d0f80f61b7636e87c30d911d7e3af83c89a1b1d0c3b14d0b807234260508d07883e341636d87370ed10b8e1a182e29a07028436a807d0d9b1ed43664d018f8a1e6a67fc57f09610b7612b813f05b933f612b82dc8e3712ec0c1814a813b027436c87830e3607e267dccef014133e636f87438f8a1d0a67bc6d1013d33d60a586f50da133c6678809e99e711842714cf186de33be36d87370e9533b607d827099d72df40c18bd499d314ec2ff4ce7823a10e42394ce58c6a1404342829f08fd338e39186c38d861dc42254cbf997e09c264dc6350682326a665c2550c0e332a670c47b0a15337e22a85fe999718ac1598cca8e3f187438f4cd18c561814624863f0eeb33443ba4cdd863a0d5a630c1e10516318438547258c420a1235fc62b0d7d1b16362872484e309541384cd78c6a335a66dc44f0f7233663e4876c99af19343404cd596762ce41ce8b3c8323144c0c84cd384ba0c5c1608621050533463e587b68e231eb4388428784ba0a1a667c64d0ced333638887ad0f791c7e2d586768d7f1c7c35f87b90c7d332e31f826f197a1ee2664c34b031d065623081108323064414f8194998f10e43618771089d331628c84e29987146427046f18f761bc265fccbf02591ebe3e486ee8d8f1b1c3d785e2998332743764cbf8dde32f63e4871e8e7b195c34247278d8e1c9c145470f8e7a1eec3874cbb825a32e61458c610dd932de2fc82a88d830aec3604cb58e221eb437946878c6a1a1a659c62505091ce639c834e99631934341c6350d0532b631a8cac995f06fc2a84cad86921a1a655c5190859311612f8c44995311741be4ca784be18d432b85fe994b10e4225428184ba0a02142c25d05091b060f287110d821bcc0984ca3862a139a650c139011d311632b8c44993f0f140464c9d8f961dd264dc64d0d051bae3d386ea993313240aa427f84ba09fa64bc25f0ca60ba264ac25f05c5324e19a83510516318439c4c91940628543558a169433281450c868f1435270e4da86951385323e1a08684991b025402480a8991711ec1c94c89812a082c1fa804b0155321e3ce87458f6a1d1223ac63108e932161f9804902f202a21cac3650729320e04a804d07de02aa640c1ff0155031604b80c4989f02546274c7f98f631f63e1871498f70d6c368874106de1114051815b09d11ae605086d50d721d141b84c7986b614c41b84c7786b614c401f837098eb18742ff46bb8d761c6a639c03f06b60dc40d98c718e921c1e3c1870698df10441124c6d868e0aa238bc7c50e2d31ae05a8c5398a61c5a634c4110861313601b8c4d0141319e00d801518cb07d40464c638f921ec23a6c7c30e9931863e5872698bf017c05a4c5d83de023262dc34b0c9a311a62cc6d118af1f0c36e46f58f861bd262ac6f718a71f1436f4c518f3e1e0c36c4c4f87d202aa626c1b118971b54382c7b50e0910de20880c4886b10d41e58436989310e42384c478c6a14143424c45868a0baa621c3450cae0b9a620c635187f075c2af412188fe04842594c3d8a3614d20f3c1f303ce0aa261dc06f0731) (q (ReplayFast.packedGroup 6 0x2d5e2e78b56987b073c1ad809f19e21b5422480f30e8a36c41b881e1187a39b63ae870c9cd701747348d6f166d39a62e687909ccf126c2714d6f80661d8c3b28d4b0e861b346b7809e9ccb115422f8dd09cc705ac6ae4e3d8992055a6cbc35d1c791b266cb86c885b700b402e86d90da21b5435d874d0d9a0e241c58c6305b601ea730c6330b0d397e0cc800c9b9f16ec2da864f1b9d0b6e08c81cf057604b437686f30e4e1c4416d81e11cbb06740fd4e5b8a8611a26d8c19d1b61396635b86d49caf0eec5fb4e558ec6107a729cd970ec11e8637287688e131c243d04e518d9e1da20d8c19d0361393e3a887649c9b105c2854e4b9a0a02826cdc0e31b35392601a80a09c8f00fc38a8c789c8b133c0cb4e438dca1d7a67cc033080a0e7c67a8cf906e134ae0c58d2a817b0f5405e8d5c9b4306741b8871503ed05366d0814c9c830334642408b8272022a71fc6531a8931c663881b09c7b100c3954e3b9aee06360c680c29be701241f78df29c7300fc29883749c6f017c20280b29c6b11f41c94e33878a0242679c4c302f233ca6d9c3bd1b6537ce1dd8df29c630eec68d4e2f82ae378c0aa4e2d80ce0d941d9878a9c530fcc714463d856618f2715c0411c5305cc05445218a420e62701ce031931389e27384e30c3e193c2ff4e2580da36a61b28da89c47195c1a286829c4317242c74e1f869a094270ec34302ad31ae10d8c6b1acd386e06a8e19840e02aa70bc21b1ace314c62f4e1588ba0e9c1be4e13809a0fbc22e83bb06f9384628984e09c1f04ec09b82a89a6b130c1f8851309c6139c22f84550cd2374469a4d77818635dc0624e0d858a0a0a705c36d113d382622d8dd0811304e403080cf011135de1a38d769c0f011403080cf18b938160b780eb02ad380e0c48e0187c2055c32c82e49bff130c2704dfd8552190c2c741b7836e00a26acc1891ab137ee0ab81890e6d178e25e84bf089e1dc42f14df98f021dba6fbc43908e2113c66c87769beb186c32182809be711941be4df18e4e1c2c0f240b798a602da650c043194132060b78c8080e301c41544def81d637b602184610272042a6f5c5d50b6937a623b844298b331640594de78b7e1672235c3f10cde11ac2744de589d2055c6f1c3430e6d378602b807a99df33bc04f4ddf807202826eec5271b29372e6e586de9bb70fd4105804b015d37662368445095d36ce1f68db29baf17542a282010b0e070430d82829bab0424313810a9ba70284677ccef06e137462c98dcf8b2217fa6e6c1090216189c1404dcb8e2e359e0ce8d669b93355c2ff859307c1371e29383709b8b11e42214dc383b601f26dac4091b6937062ff855b0a49044e01181c2821b044c009810c9b7f0fc42d88dbd8cde35263348d571a9217fa6ddc6e70da136e61f885410a76355c27384e30cd2337a6dbc09f0daa1b3403d4db5830602ca6d3cda71a51153e029854e8f6b1b6436886bb18ae1ed26d9c5431b0536c63598cf69b5f150c6c84dad840e320a1bfc3a906fd316662c80a299d315046744dab86921a0a6d4c3b10f15369e3688c570f87102c3e14da5879635ce1eb85b48a9f0fb42a78d729b47086c62f4da18df60f226cfc35b00ba0e7c35e874b06dd366e25d875f0dfe052a231cd9b08af164c2c8845708c617fa6cec5d50a8a16d26cdc3ed0baa150c2da4d998a6206742d087a703ed0b9e32d82e69b2f315c0594d958cbe16826c9cc5303ed364602683f31ae5363e0ce81f69b1b019c0144d8b833a1af43af4d89801e030a6c3c7a70b3936161f7804d015135ae1e284b29acf086c0fb4d6387760dea044c04503d602226aec0eb02a934de016809e88d30fac028846907011eb625d87ac99eb015c0594ce780ae02d2645c41500da0322640c0eb021531260f7808e8f9b195c1a282e48f97060c38d800501651f261d883948f8b105403680c28f87015c6c047b5816a001c0fb47b387d6360a3d8c02d1acd1ae601c86b8824318e409047ad806a33d23d1c3f91ac51e461fc8d5c8f1f0d6c6b5478d8c62339a3c5c41319151e0e04a8c808ab318bc2ac436f86b60dba1b9c35b06e50dd61ad837486e30d6c1b844718c6211c239fc631189118f6315863c8c7f18ac31f44738c6211ca1c6c35d07190e1e1ae838687170d741c5426f84aa09ba139c25504e50e261ae83888e6f097c69b47138e7e1c4a35ec7370d791c7639b871c8e131cdc38446ff8e6e1bfa372c7370dc91cae3e2872a801b1f14006477d8f161df23b8c78b0ee11c063c587008f031eb43c847558f5a1d523bfc7c90f611d763e4878e81d31f2c074451d8f0614723adc7830f991cd63c187348d6f1ed435b47518f6a1d42373c7c30dcd1ace3e186b28eb31f0c3d147578f861e022f1c7b30bc514763c6851c89831dfc26043c98eb60f22395c75907911ca63ae83c88dcf1d5c1e4428b8e560a2a35ac729051503a637380e8801b1ad400646bd8d7a003235bc6b700191ace359800c98bf101462f4d83808e0dfa68bc0951a2d323e31a8c8e9933026464c41538132054a0abc09902ad056604c815887330d941cc439186ca0e42060c0970181032604b80c898770d9461d46818c6a1a02175c25f05d50ba612f82e882ab02640aa444386ce110a056c095015902be04a80ae86fb0d8c1be428384ba0a0a61fc637187d157e31b855e872f) (ReplayFast.packedGroup 6 0x12444be843919b524d63dc8e5e8a6b0cfc6c1405b8cde0fac60486730c3e19bc3108e99010618542148bb707e60f941e781250bce180409c8bff0a6a2bd460a8b41074639bc67786d50d9a01fc74a805500ba016c60789350a1e36a460c49359306259415981ab03c21784139453581ba2d040b08bdd1aba03ac0ab818905c910a60868bb687030cfc0c9829306ad020e310866f0c3e1874339861509b61364041810d07023a9c5db853518111096751842501f210a229ac50d01aa24d429a8bfe926b033c06d80d503ea00f449a8c1516822e141ff89371d3a258c4b38d4b06da395249bc26b17e6028c0e08d4b047e1d8c2c7839b083d24d65fd8b551726027c1ff8d4b0ec6107c211839b1c4114d60b18b408703187c31080831d3219bc30e86730c2a18041c0442b9a0e027a214c0f713b9109621589348703136c08684d90a6a3a5c1bd8381073610a4015804d176e143432f8bff17e630545a0826b02c6027c4b586d91a961cd43b183070d56109229ac10d0a1a25045db8af5181200cc1ad8937025214642898c1518320e8c1fd841f0ec61d843b287430d9a3a241b880fb01e625844b5874d0c7e0ec43de8c0f0f0201741c5807d0d66146c0d48534926f00cc286893912760db449b85190a26305460c83fb083e1d94366807b00ba0ec46074941821a30245db850d17fe2bd40b18b4101b2033460a8b850746015c1ff841f0ec61d943a186cd1d1203e474a46dd80ae0ffc67a86dd1d2910ae4a080fd1285020e26c84db1d321884337861f0c3a19cc30a80831a7e10aa0e4c51b03913af60368415072537de27d811d1bed336e66d8e5e9d7725bc4b8836d12e9360e1658356885730242158519182934fe251837a88572bd425183a3024a1434215858f03b601fc36687650b9e1092215c1250b923aec3b286cd1d2a015402b805d170a303c20a848d0725020e042808701062ffc2c785c90856305475d87631a96360c06a8b4102c2058c5ee8d3f176d360e6c18c091cde03545a04ebb8a1a108c1fd851318313ae60d583069a7334e40ab4eb7808202a275ac3a706f53ace1d183fd083d3ac61d1841e885f103c2174eaf8bb2163a756c3b10b1d3aae1f583809d53013c087802303893a9e02383809d4b101473b4ea3926a257c07d89709d430ffc20f4e9f830633d274ec16301453a6e1f5837a9d3319bc60e491b8a0a0d2c343491987e605f4057441b9236106c48c4e9780a60e024a8c951133a253c1778952933b254417882f513391b2602b86c900f926ce12e82630329266e03687c892a325444cd82fb135926a674b89b913520bbc4d94e979d2e26b417b899c9d2f0bcc17e899a9d1b04147464e95874600cc03d4e9387fe02d2687c3ff00ae343c05a47cb8dea315c20487ca9d23352c3b184209d1f015c02f8abe99df00e46774e8d8c4e0a12745c3ff08413a2601e836e9d0f108401e8e708c7b181c31e4e85807233ec1b74e8387f21082740c05700f9315602781088d730d6c35c471b98aa1c6a1c7c47f071e12ca73fc3fd0dcd13fe0c0846d09fd142e0c0850a9cfb1b546a587450ec60dbc20f84450a1a1392275c05f0715139627283cf09d5386e0208e1a9cf7104421744fd8cfa13f273cc17d040602b268fcd1f014539de02f83889ceb34142114e7380ba0e22738cd0d06dd39be01c809e9cdb003c00c84c902e6055c64c80af09ce0d0c18887369c370fd470d4c6d8766023c24983928e1f073c0f145bb8ae6070a2d9c5b307a216ea328c501191d0d46387835083af17e42f781d718d9193e327865107c139ae1ce841e9cd30d8c1f583e09cbf181c31f4d45867a351272bc31506ad393e03684150189393630582b705fa33b2658c349196139261918d109c870ffc21087a10169387632686849baf03640564d9f8ba60f9c2164d6f830612ec72180b29a7700dc0504d159c9e1e42074cbfb1cae03a45754c7983fe02ba61ec34b0d091bbe2218dce81d303a41fe86ef17f12d5e0b980ac968b138c27584b50cbe1b9c69d478380961e0a3bcc3d70d073454284834b0d051bbe019835b07361de4377804902f202bc10381ff17fe31e45f4477980ba0e6c3a0874b0e8a1d343678765071201ec20f87910232173c373870d887e13bc288877908e11bbe02e803306b60dc41b786ef0ec61d843b2874d0d9a0e2c1c4807b00fa18bc28d81cf0e1a2d145d6470d857604641b7843906e2183c1ad8c790e560784385870d193a336439f844f097203cc3bf825900191bbe3778790968b183c03d807d057603cc593c00d033a296e0d0819f08811bbe2e78c008d97397c0e145e18e221c822eece1d1ab911060f08e6d0a6903a61fe8bf90736110459b80f100661b4c02e803306b61b2c3a7807b00fa0e2c1c48119057604b431786ef01d2336412c85dd04b617842278d9e94af02846a587631cd11bce2618e4c888300cc1ad839b168a296c5938a570da603a216dc3dd0b6903a602e86cb0e9e01ec03e838b0712046415d812d039e1bb4379871103c2067405086d105b61acc22080e8968b0174019835b1cd62d5c3b187610eca35bc3a1874d0d9a2d541b8836f071601ec03e85d50a4e154c07981db0b0e0034321819d1bae2d125abce6b16ae2cdc6a58e4896af1e4402e80330d961d3c03d807d071604a45ab8c3d01f20dbc3a586db1c91))) (q (ReplayFast.packedGroup 6 0x5cc057497588123a7a104c04b041202ba4adc05d0742256c3c84973858a09fa4b8c7670f521712371c6e3016925be23d842692d7019c0464969882a35da4b2c1390121258e30d8d108f37003c3cd46e38dc61ea42e349618806114a3d5c71d0f55257e1ff80570842256e728807c92af018421b49558082313a37ec6fd129b1aec0fd494b87e638aa4a4c2c304fd251e13c81be85b70f3c16d494584ae0ce43964943839e156628d855892730ff42e6842289a7026426982e11a71142e202850a926b174c1f3843087131b5436686d10e9a0174201807b1ac20e223c5c3e31a8d1bee1fe842087930b5c1e487290df61aec6a1475387d203643c1442f8a2e10ba3a7c0810b3917ae01983a306dd176e1dd845d1d35142e3a68c5700be39dc059846d0a1516961f28caa88d30fc41ee85a509d1114e02e838a889b111474243ab8a8a16ca183c365074e1e2a173c06d05130d943c541e986aa07a412941338752351a095c4530bb61132090c133051204aa038c06f00e1021e1f7837c810b00d404f8d051d05020e206840f08fd01fe33e85c480b719bc30f861d00b60484604405b85ce016c041866f0c3e1874339861500fe11a457a8bff019e03546b58087010a0c1c1fd83ff07f22e7c7168b98860f00f45a0858f1d3a172474840a587562c3a03fc07f126a0b9c02d80830cde187c30a803d182a03640698b41170a3a7402b86d10daa1d34366807b024a12b4259846d0756303c202838880ff24d402d803d06b60b9c0418e990c4219bc30f861d0c2a197c05285eb02c63a7467886d90daa352c39a86cd0dd21d8c03f812501f612b43a7841f08421abc183474f87f60fe460c847b181d01fe2f5816300f601fc002805d03b603fc607826b17e6070411f8eac8bd72d040668b84814b106403a803d01620ffc02b80dd0bd6049425680a51832143c20f87630ec21d0c62b836f016603e407d818312ca05cc5ee40a588da0fcc01e835b098611ec2718c0f014e05cc052838917ba1d3c3a980e30e861b3c006837100fa06640ed81a9037e2fca2f5c05707fe01ec36687650bd524de3e0863e926b19bc3398bfe8bd7173c21042e78cde19cc5ff805b0c2a187430f866f0c423a64041839b1d36302401e85e705ce11a41ce8af5181e38b406a81f518322d0434083fb0a1e058c33e893713d10b9e1cd83a3073e305460783e5081a0b9a234cc1501b62bd2214c16317fd109e26184130a11099e1d1805707fe1b4436a8c570d9a02d4059807d1d2a045419d81cd057632ea090c3eb1ac5016e337805b02422edc0bc8b40824318743378121126a2eda090c66f1d32016c133815b1cde1b543668469024204945db8c150272143c57a8c191d2a015402e8da9181d0486234812500b6056c73786d50d9a00e430a861f0cde020c26f85eb0852109c206840f024212a2248c05d073e01ea214c0d3085111a602d86150c3e19bc041815b1a7a39bc368874d09660e6c256846d182a0f141d88af5181e0fe4739426780b6137c041866f0c3e1874339861504ce12445e4846902f230ac5aa815b1cde352c3b184b307360efc1d88bfb185a0fe420f44918c2a19cc30e861f0cde188474c808300b6137c13389390c0212444a2823b046e08ac4ef8a0113fa264c4e882b11285251630a86730c3a187c33786211d32020c02d84df04ce24e43008491136a26844e089bf0462090415889991322250e0e681ab127f078449dcccd0c7d24e60ad8bb708d205e40b78c09168224ec11b823f1272163c1cd8cee92770d344d089c113860bbc62189ae927308dc11f8ea917e624e40d589e70d56279249cc9970d562652248c949092225143558947047e24fa248c23b127d099e133816f176d099e1338179176d099e248826702b62d0473786d11a961d8c60c8bdd0f962e1406980cf182a2bd41fd8eb0892312440bf893588d23022248c0a502f23aac5e6426782b62edc0bc8b411cde1b546a586cd0ec6124460a8267019e3acc57a4491881e034c5a08039024a10a65c280db15ea015c03d839b05cf17642164267982a03745c28085010e0ffc2c785c90845016e0418e990c4219bc30f861d0ce610a402d84e3098613245db846918122ffc310861f0c3a1854133893512720b9c24889df04762682248c6ab13ca08fc4d042e78bce180417d82f5127627e44fe89ef06da0b9c39e89f7131a280c2488df713f524ee11d8d45135d24e64f382fb140208ec4e049358c4218542f38935127224ec4f086af13d608fc4d3493b8476269a49cc2fb05ea24e411d8d45136124e64f982e70e7a263c50684f7183124d631085e70d5a1a4c354893505ea24e449d873d13e208fc4d6493b941208fc4dd49399b063514123834113e924d649a8d83048e0d044f6493593c6387439e834b13b2262c09f8bdc84cf188430a893904ce25ac35686a912be091c4b442678c3e187430a8267126a1abc3568989047e256a49ac6150c0224d44bb823b12b524d61598273197a24d2133c93b0356099c4a5839b06da1ab44a18eba9277261c35686a912ea091c4c2426784ce18040d5894b0d5a2534248893a929b25bc11d89549297256c11b894c92771ab4354863f0f72336449d894112e2250e11d8956928310e4227493b929625cc121897e9273188430f861d0c2a18044c1898112f62594159836d12f2) (q (ReplayFast.packedGroup 6 0x1e3c01c8a8715160872589c11f02792c465888c39073e2c4a588c39d07462c42643c4bb02c20f2249fc2bd127d166e1b88c870b353c0e29885a08eb31d646b84f018a1e107277fc1fd04953bf62a8858a9df700641c9459b8b96166a77cc6650b3d3bde12e825f064d387e2e889f8813b058404e430382c619942e58d1e813b028c36c8735013a0b5c1088e1f06053bd601c8ede8b3f172c2cf4ef38b96255a778cd291a9a378210ec21d1a5137de0fe8df69ddf149c6e9421d8816015c36886d518ae1b3405980b5043a01ea776c5cd0b3d3bae2e6859c9ce3102c10d87b58f6a02824b5ce7108410ed61da896a9dd31ec430e858e9dcf152431081c08f63163c2c6851f0aa1087608a833b043a1ec204ec2d702c2027266fc45f19bd3b9603683929dc718b431785c48a3b13240ba84e682db09e40b641a18342147262ac16f18a937fe1f285151bfd3b860ae809e9dbf17341fe8e9699ef05747628cf69dbb30542988bee9a5705bc695410d88c2043276dc33d06161cda76cc39f18c512b623684ac9d673acc03d4ed784d626aa76acd5919153b4e12e810e9da3100473c44b989721b9a767c4c902b113c61fe85cd01421b643688d4b0f5239fc3b185c509e2108a766c61d0aa135a66b487629d97149c35c4e8382ba2eda725ce4b1d053b262228e389d8f17344ab4c2b888a143461585ea8f9310543e44ec5880e39e22d0c371190e16822b2c3930aca0e62761c4030dcd3b061a086869a8317346a04ebf88ee17fa75dc66515ed3ace07986b2933710544cd4ead8a1a1072755c4bb0791022e030808a9c8f391c6c74ea9863e0712624c045078a3122753c4bb029906660cc81f6893b128c24e84e081970f140654e9f878a32825aac3c516a93506298895693db105474f43c78e1216820b5cd4102d60fcc2648ccd078e27b24bbc3f312ed3a8e0b98c55899213a20bbc177022105b6075816d18a9381624084e89bdf05d42724dc3899238120dec1631765031e11180c7067e093a0dbc1bd036d299e0e08cd304a5044e009811294b301546e1879a831b01846f7406980d206324cec15b133a29640ae8a66879f0f3c1ee85b680d701ac6bb4e9f8c6e18e4036839888d30fc42d984690b7134b601c816105ae34b40514d61840a358274ec5cf17e93a6601c8e979c961082748c5cf15ed3a361d1839d15dd3a2e31b83989b930fc46e44e8987e216c41ee84e09ac70f2c6b14dfb880639ca6aec0eb1bf6357273dc3fb1cf312ec37343ab8baa0eaa73bc41700c2033c71d4e6d80c2033c0218c649cc7097412f832e9cc3098c12f81569cbf030c0c38d769cb310d425280909caf0e74741496d992a25b2661cd571985395628c84e69c9317546b04e2b9cea027a710c017004e06fa70ec3cb07ae16e270ac45509d1384631b8e609c070efc49a4cfb99f60dd23acc7590ec135c62038d709bef09e40e04def819e03124d8c03f136136c601b8db09adf10246b740b7843602da6f5c40700fd37a61f98e6c98db019c63641a584020692683c3c31a0d26b620289ac9bcb00f474e4dd78582395a6cec2011b3914761b0851c9a370f0c68d46078566181a275c40509d536b61f98e7887d30fa46eb4d658566397a265c4cb1bd133ce1f98cf292af35941b8420987e60822068c0d112ad262e18b898a810f01340434d99858a3a326b5c6211c91358e1eb85b69ac319d42d94d0d840a25525e6cd0d084125561f88954875f019c1d78bcc9a1b34341b841a587e207d42ea80451b3a15140e181a3034a0f5c1e2801b0b12163c636855e9a8b00e405086d90d7635126a3c5cf1349351612b825903f534fe0b78dee9a7b047c0cb4d398a4e37aa699c675185934b64a686d89a37036c6334d178272024a045c0430115341e06d8c64979b01145e64cfd84b6096401c8e591cdd261e0228986928f013c4a3476987fe0d6c12d825900ae0e8c01984210d7a1da2678c3ef0f05336e0268d16999b01240bc83f3015d32ae0b78d2c991b017474a4c7187f20e842294c5d87ca146473d4c4f87e219d461681931897130c7084c2d899205d42744c2b9a1a10725e6c0db18b92f261e180db0bb22e7e28c84349727157c2c44b559c1e023a4fece4b084527ee02383bd18c927e67258e8a93ef104c1f049f58e0a1c623e3c3bf0b4910ce28c84328ccf1b1c3e3866693e70f844f8c3671a6527be00980171c0527b61f9817901d613246f28e6293d717343a7c74f0f2127a620685a493cf014c4da49e580da0c1a4f1c3fd0b9a10824f0c00f13691e2e1dc854b0f15277e06c8dac93bb150c2ed49d987da0e9c2a1837a93a3150c74d49bf8b5e13824dac3eb1c2926c66388370935f17642d249ad873e39da4d3c04d08ba021a4d0c3b71a35266620480b2932f0fd4057414d85ae05324cac61104e1264e23082829323127c084498f80f207924c6c60d04e1181e303826e93170b044c4c6210501261e0f581c2930b192467e498398fa07e205bc40b016e359a371c40b0dc5260662581b28e67149c22283748daf0cfc1ab4351856a0d440f04117858e0a0a073c11701cd0f1e19084e8860b058416b80a3060a1ccc36b40e7822a039c1e380b292ff086c6cc49558cea16da06bc0d712a91e163728784841305f4104497d9c961e424bdc6730bfd039e0738115029525e60b58c8c92ef) (ReplayFast.packedGroup 6 0x261c2d2843d040200e405085d51a961d8c226803901421b543a283710a4e352c3b186cd0db21cd435d87071d0a11143688d4506b60ff44978d0b14a22e34286819d04d6363c7448eb3035a085432f805903be324c75c4077833a09ac75981ad000a01dc07f4a638072028436a874506e2149c6a587630baa026c2d9866f089a03743e18287122609ac5bc49f9800e00e40508d4b0ec624bc5ba49878072028436a874506e2149c21e87cb840a39223e1c5d503da151453383aa8b4b058c5bd444d925e3002112c24b0522089221ecf051dd10f060948a5a84cf175c032c0db07822e7a003c007130e019204ecc3f0b0d001e0328007013a099c1f385d500720efc21e8b9d0b4a056c0b783d70146367436c86d10d7611343e58ade889b359c57f42679b4e001a112c28f0449027600380650072026c06e8eef089a17540788ef1013a2fec57286d118ae1f0c578409d8baa351401c80a113f20ffc36a8d0b1d0a1b3428684451d12197c133809d03b63a04748409d94c600e404e8ade94c700e465d809d14c5099e5758a7504cd3bd6600850f17f92b9601c8d2901460584572444d87e21754102817b0cea0f3c22684e8800f019400389878072028474286d5088a1d141b885271dea07d42ea8043078a04e474f858f0032006c0878df50402261a77ace85088a00e405086d50e8a0dc429381f50baa08142d9804302723a7c00c810f0646042a696c19d1a59001e03280071d9510f61df840f0a2e367a003c5d500720efc28c8b9d1b3e10d40ad817b07ee10340518cef0db21b4429386bb0e9a259411b85890aa62dfc1c58453000e10f45664ef187e2370c65583430df53b2e01c80a11a961d8c5c08cfd925e2e1a5cdcb8307f63ac4564c50f170d1bee6b082e50e6e164c2d8443d9a5a2b240fd40a587ba13a2032c0a5087a07d403286fa89d700e405086d10e9a315c27589f88df707d40318039182a3a7c05089f900ce1b44607844f98ae1d34275443d814a07d4032806317360ff40fa803901421b4436a8d4b0e9a1d143b183710df6149c1e28e9f0b120154033855307162e62052c0a51dd210f40318af4887b018c01c8ef11d0a0d6c69486d100ae069c36a86cd1d021d141b882bb0c1e296c359843d0db21aec078844f0576296c3b787111e0e078265dcd290072099a052cee91dea32ec2ec80630072028436880a5173a2c540ad816f0f962b9a052c3e5081e1454261850b014a10b265dc5d900c600e47788d290da2315c36a86cd1d02015c078835b1d9633f415d805717e62a5c20581dd016a02cc08a833b19753bd6774806315ea03c403180391a521b543a2837115263b7454b82669dd3018c5c24ecb82b62e761df84610a3235e42d246ef85b61bba37dc5c90df525962ea8da4925f173c37d44fd881612ec0c184fc80c701fc0fa806301b617641e18435012212947658eae80c701fc4978d1b00c502261e2858880c7018c0448ef5037a2fec01c80a30db21e7c5ce408980fe24bc044807f03ea259403f803901421b643cf80631dea036c5fd8b9d9df23c145ce4965878a2592769cc5303f124c67828b80925f3b4c03f892f019e07d403180391dd20f140488f0918ee14c43a589310db6028c0de8f0b87ca31a2784c07f14da29c45f780d10442088c7074ee980723504769806300722fa45d5830317e93b4e03f808b125d39560338e9e9c3f17645fd8ef9184d06f60de8bfa926317244ab406581b601923c7c2631da51ae61e084308117033c045406380fe018c68d807f03ea018c067859700720dac3c78edf17de17641e186b880c73c1403f892f03fa018c77a8b80925f01fc70f80db0b2e0dac2ec83c303ea1ae621a80911caa1ae22c6c6370c66163235cc6b9126224ba07ac0f50145387e01c878f16f22fbc70f8bf49a370f1470341e984ba09840df406587822592031c1eb008a036c2ec83c31a36341c12981e9086a02440df806500c60d4c12e82a9094a18dc2c64e55894a3ba268bc0db0786345a03fce551e2201fa275cc5f0b7e13aa564c2d31b862b2272ac7c91596395401c80a30daa1d141b885270da21d3478481ed00fe17643e483bf0b1216942a9840d09d62bba72ac7c91e1207b403f83e51caa2b5c7858aeb02c22b7c6e18cab06861cdc2268c549cab01fc0ad8f090f92058c0ae8aeb15be07f47658e549e131f247844dfd83ce37f21d6c3ad081a10c26f1ccab1b86378c62a47c980fe3c443e44c5d877e3172498c59912611f263e48f0f00fd3c562ec87c69e2717644f4c3bf13d13c3e0f685d9007202843688c570d72149c1df85890aa63c3c2ec89e89e1f1f0c368874d12c22dfa3e4c07f0bb21f247874f118bb21f2606984110f913c3e01c80a10da2315c3c787c316f139561f284c903da07040898157061e39523e4c3e5086501fe77a807f15e110ee1698e5c843b1d146e3407f843a069c77a807f181a01745458a8700720d6c35c8e85014214bc29486d90da21b543cf874d1d861b344b0843b18c601ec2ab82bb03c2305c385859f0cc21b1a10ecef50f1e2fba03fcef5043a01fc20387c880ff00e405086d90f5201fc60b47c99c4a304a03fc06d0b9638943e48c130aa601fa786c5d115ed3c2e7658df69e131e3c5744f07839a07da004c2d703f600240a4421d9dea08745688f05807239c210ecef51702)))) (q (q (ReplayFast.packedGroup 6 0x84411087250a4e384437d84df0026098c5aa449387ae175468681f50be2033c12883c51b0602421d9ce1b0282124c59a818d00c2033c06183b30baa06341088e1b12120f147168986921300fc6b085271b410ece11180cf0326047c4844093819e0ecc049490983ea38ca3d7cb431e022cfa392c03f1b41124e20b841507ae386c03080cf03ea175468685f1078a261c0488493018117c603080cf0446030419f82508bdf047c6e640d1878603422d3c6690cde16a44f9451d82f637b21e0ca9515320aa204fc0391a961d0c04f837106de056c1e044df87aa02fc0ac4493823e064a0a0c3c502810e1e2e4842084d319d428e4141819e07d40488e070282018c01c836b04d2088411183870baa163470785fb1dde0fde2c7858909263af461f438781220924707825d0bda17ec5558551125a243c0d5892684d3033c0fa809100c2030413485d506a7093412882050a6909a60a08063019e39b45db892506d6381c0fa82490282018c0678061018a105c1ea83cb07ee0304727809102760234009812518ce39b401c835b152a303c5f98a97152630640ce8219042a33dc5ee8d5903b2154c134815b0852055c16981fb0e3231f43a28c7b06de1c9418880fd133d09a601c835b01461b4436a874d09721b9c3748745070e0e2c25b837106de11bc002860f0a5a03fc3bf82690d6905061b5839b028203460688221019e104449a8e0703ea17640488249086a12946a9848d1dc9075e336897a8283075c067839b03ea0244703836b00c204ec09b814113da10543e28e4f1dca0a246bb83470926121c0c98c4f06a5106e20d891c86a717b43d8822d046605d477b4141819e0e6c0fa809103ae050410285d50b1a09341108d53094a127c1f8867506170f3c2704141819e0e6c0fa809103ae39b4703803906d6050411082230492383c12e825f0bda17ec61f85510b12172411682331dee0ca40ad865f06160e7426f430b9a3e2ae2124c6330c6e17942f88efc8283033c1cd81f5012204dc0eb8061011a004c06280c107960f5420b814106a6064c124817502ae0c2c2734249893205d4616830b02ad05061cd80cf03ae018406283d507960fdc0fa8091011a004c7368e070072092412885c90b4e05040ad80a30db21e7c26f839d14a1050617685ef02820e742d184e3088a366424f803901461b543a28905121224341ba81ab19950506273865f0282137a2f7c157062214722d3c5c90a1a12642f7815b0b4d17be01c84e90cbe0c440ab85a713fa05022d1cbd702ba2ec20a0c03906b617bc5f785310b461e643ce879f18fa1c143a2819d1c721ca40fd81b3028203f45d345ef9d062f9a2d3c039014639d426fcedd182a34645d941d78736033c03081f5012239b4703809b06d6169c26f89ed082a1f147278ee5072a088408f8347041e07d46d4813b092612343d78e0f04fe075c2f68c3d0f6208cc33b89c089bf169c1cd80cf00c207d40468013012239b4703809b027604dc4e182210446083c4fc84df01860fdc1e583d50f5e05640bf85ef14c6299a2f7c5ef196d1ebe12f82e50bde383a26fc9c3019e0e6c0fa80910446026c70385a7041e27e411985c91cda04ec13f813700c2023400980bf12a6137c0ad87af192a26740c98e770986349a3d7c061019e13244ae44df8136083c04b84df031605fc48344df8072028c04d820f002e004c3d781930992253c0a884df13522fec77a8e7489bf137c32783e112b319dc2f48594929f253c4ac8ef517f5254e1cd8e0700c2033c28987af032613244a9815b12bb055c73082e50bde35da4a9c4c90a1a026c1078039014639d45fd894f09b605444d4494f929e055c4a9873705fa25724e1c0cf073607d404885a71c0e026c03089c30181298e28685c90072298c4fe81bc94cf0f541e58d791a5e139a531c03901461b643cf85c90a1a1264274865f1cea30542e48e1f0a62168a528cc0f073a29442988bec94a30e74527ceeb181d27e66c18252938714d41078248938326a46008bfb1dea270c4e045a78736033c03081f5011a005c04880970baa27e420a87c51c9e3b941a3811f1b52124c243848d0326163c1f884c907c2169c27049f98baa033c1cd81f50122026c03087c38f86261e1f881f50baa163406780911cda08841118d531c1e129424f85fb1b0630fc12985890b5e139427084c902fd1f0e060853504a11cd672281568b4b0c7c087442988522eda22ac455088511a62618ce0889b0f942648461198910f61b8836f0783149c2228468800f00e421e85d5000e07d41e080db078610d40488eef094a3aba1e0cf051d9501de10087c280b30fe473540079e0a001c21e8059089a2b2c742803901421b543a283710a4e10f42ea8d610dd21b3436c8707088a1b44031835b0b4a08041e0816313d214641df838900ee2e221e0c3c113d22e422d2c03901421b543a283710a4e17544b287c6889b1754563803901423a1422289e90a320efc1c48b6e80b33c1402c803901421b543a283710a4e1ba436686d90e0e3a1422286d1087a1754003806306b62dc45688a4f149a35845fd816307822e5c226820100ee2e2a226c3f10baa25942d981ad8cde06b21e0c60f00ba318c759807b033a0f020d6c5b51ba20ec423c8efb0ddd016678280390142352c3b18059125e2b5202cc9f9130e10f40038a6313f2) (q (ReplayFast.packedGroup 6 0xeac72481c11dce0a0c5a18643060624ba03fc08d073a0244201807f014700e402382aa80ff01fc1ce84031772173c74c407f873a011c03f80a3125e30740f6820100ee15142ea83ab0382044c32f826519a6092c11180bb0baa0b6c1ce80a3125e00e41f88e490df630040ac830517bd028e3b187651a961d0c3668d370bd603e4646408d811a02440688b38811b0244023808d01a22bb204ec09d0499023604880a301a200b404640d18a96176a051c091040207b403b85450baa0eac0e081131c220b6c12e8cd3049602ec0518baf1816173c3d1815b02ba05545ea4091812203445f78b35073a100c74e8e9881a302441b580d1151a0182181c05d073a1d8c3b087650e861d34366837118e201f4293855303b6161a068c0d101220e740ce804715760174592803f06ba2d0c49787630ec21d943a186cd1d6617aa068c09101a20c0a134c3f104d10c0e023839d007e100c155ce911d2d034602e839d007e100c1ae8e851d32028468185cf0da21b54366874506e206a47598bb8812303440488bef008e2ba459a802d0555028e231818881230344051809107420c0c5178a2b06c6100c04b83bb13ba2d042e683eb08ba176c1be85270a8e14f40098eeb0f3e1d9c3d784170996312c32785fe86070e84018805d08060d740508e970da21b546a586db0b9e1d3436687631bf601ec20f81190e1a1d7a16cc3bb0b1106362e6818d0e9d0aae1d084030142352c3b1841f0a1a0eec22e83888123034459e845d07d62a345448bb30776176c0c4837d0a4e151c29e8c150026355c60b85cb1a3216740ad815d0f322f6463e809082770a1c3128df5050e09fc16185870bd20a442af40a381a204ec4ee804701462aea136cc4b0996075a051c04715ea117401b83eb08060d742e680a302b62d14286826c814700dc05182158db21e7c775818d8a4e176a0c4c3bb13a103d610285431c9103465f580f503122ce40c683a10806028472586d90da2067435d874d01a207da0c4cab500c103d60238aec811b295c604406180c2301407a808c830f0fd470c40f582760174066803f06ba32141f98dad17f630545d98207033a02b40b98bd901cb038c16b86b70e323972046c08d180a018404b813b01c205ec07282050cea398c06f40e580ba00fc5b3840306ba02840ce86d90da21aec35986e71cba051c1698dc317cd03861cf803f17f630541f88b3d1a5a2f642648dc302de0b4c6ae8c7f1cb9037e33a817b040a0fc42ea8e491a1a0f3c6b1853b0a820f6c274845b1b910236602803f00c20d7409d839f00ba3054046820517662cf4724852706e21d2c0ce86db0d7a03d4639408d80ba0e7c01f840306ba2fec5d98a89150e2a2c59e8163011a1b6436886d50d761d343a2845306e20dbc2aa85331b6234b437380f317b212d41358e5d1b1e0b4c16a82d9042a011c06f80e501c205643bf818703121ad40f382ab03be09fc09e893c8277011c57840d18b7e114a030c0d11e22011c578839f00c104de1f980971c5213240b989ee81a33c4460240cf877e1764218408b857a0782030c597008e2bc45f78edd18ee1d243a08e470f3e1d346f38960808f346c067806113f6011c0498a7c808f022c04b806101a20d8c0238d2081a3024c53c408d806e028a045c08b0119032e3b38eac8183136c6b140bf909e06ac42d408d8196033c03089fb01262ce4067806113f60344049808d1809024621d8156811b024c067806113f62ebc03080cf03ea0f14048813b026e35dc73b808d0026319c06085cd012627ec0c68303082a0f545f58c03180e302c1ae8cf717aa05d40ab8c9905a602fc6ac81d9033a07ec2a987170f4a37aa181c0cf0182024c03089fb031a2fdc1818c0a84db0284124cd051271088625d815f05ae067437e87ba8183033c03089fb0126030460441a184d606ca060c1f50baa17c40678061078a02447078221018106360c68b2900762d1a0c6c037006a2ef20a0c16304d62604051408181023baa049c08b0196024c067806103ea327a049c0930282011459a4069882e01a2049c093019707d4065409386d603440fa8141167a06341ce80cf0736024409d8137034e024c1b58249034214c413682111b1e1e9c775426d819e06341b581411c9e33520d0c093028201840678a4112d22d820c6c0930282033c0d08417031a08441108223034e0dac1e282490122383c7238a408343024c0a0830b147628fc5b28b2b16ce31dc3a486bb0f3e1d042988407007e0d6c0ce8e4709721b9c0fd8de718e63bcc2d084b705ee0684136866686170c2c1a9c03f1a810c2e0a08093168109462e785cd16d507c602281e88127022c06781f10736024c208893481830d4c060409383e20e6c70d814100c2033c1f88251031a030c1108223061627b40fa828901263b941ca81371c1e1234243855b032628f42ea83f7099226fc20d430b84420fc41cd8e1b019e07d42ea858d130e02446a982050cea129424f830a84a307c41cd8e1b07ae10542ea8d0d130e033c03080c1073607d42ea809104a2343429a41f1819e01dc1d98e1b028201840678493146628c426f8e5f03e2033c09d8e3289bf0f5c20a8e1b00c2033c0fa85d5078a34343e180908927124c0c682230442084406781f50baa0f14048858d1c1e17ec1fb85270e49124e1d985d503ea17c41f880610926) (ReplayFast.packedGroup 6 0x10640368009150101467098047144609741318a2b005a0144007805500da2a041d0808514a61194215878e810b0e841fc8447010a34dc2e486d10daa1d34366838b1a4a154c0ed82d90a862a542e88a9c80a328ac1b180471446025c14682610536098c0148051027a294c2238d370da21b543a686cd01be2a041fc83a10f4631c47398c63080617242a9846d03b614341dd82d906f212aa06fca2b008e288c1b1809704c2098c014805114a6111c69b8d4b0ec610541d383071d7a0e5454783fb01be108c2e78a9c81bf17ec2fe85f30536037a223c15b02ba0fdc530442b822204940ad8db6883b19d4731441b8a6224a2201c035085504e6130826306ca3632021c461008604e43c743f7899239821e4c20503da15141d5832303810df61f88dcf0cde16ca182c1fd0cea0eaa13ac5411b91087669d821998a23baa0f4c291053a0d5a0c2c3a300c504ee1ad8e7881c3381427340df8a1a0d8c1f585db08ba151c2b1838f027a0a346ab85ff0c9e1382051c27506aa0b42034c47901dd00260048e41008e01a400480df15ea396c023806915762bc4201838315da3a3405140df808e01a455d8af100120e0c06f8e3115d9037e746806280ef3bb43cf87670f2101a603b818501c20024078809700d204ec5158a2f01be2d02034c18501c2002404b8068827700b41d0805d08060d7409d406987420174078840306ba01a4016813b9a06028436886d51a961d3436687631bf601ec20f811905761b9c096843f09de1bb464e847080d30e84078840306ba0e0c59b8a2d14522d0459c83f102762cd40f48069165907a66e18de305a6111472e87150bd5061607083a1001206142e681e9167200cc1a98957166a149c0f68df6830b03841d081e916722cdc00480f1030a2cb41d081e90b9a00cc4ab85290a5e28a4516835d16863be43cc879d1d861d142f185ea830b0e840f48b3906a62cd459b80eb1b8605bc69584c90f9a35740c241e9805a3b7a0c2c04f07422cfc2308b4302161394332867d09462842070cc05073e2cf40318c15151a2a240048383012e037c09d80e117dd05362938eea82931cb4260413b87e2175402781ed040236742a28e11075607a41eb83db07ba16440e181131dce37240d1845b0886157c6a840cb873a018a011c04f03fa07b413c8022818f0f5427440238222008c4a340779c620022034c03305ae397438c86bb0e8a1ca42f583f706e101860f681e880130e0c0238077019a0184182800900d22bd41038dad15d22b5c575826b0baa04ec74889a480d30024182806100ee033403480c7176e36b4066820719062ebc2ea83f50156004c0568bad07ea294c52a8031074205cc5d182d71cba1c643a287510bd60dc46fd84450a4e11b42d9866f0ddd031e03b8061060a0024034803100ba0d7406380cb019a0862065c077019a36b403b8061060a0024034805d018e00c41d080cd008e0fcc0568173033a0d741c180cb17fe03a45e985d50836038c26d86b30b661d046e340cb86ba0e0c13580e517ba175409d8912818f00c41d0805d019a100c1ae820704062ffc0728bdd018e30240b98d84818f0fcc0b98e290026061404ec5cf183901a61d080cd17562fcc01783f5040e02ac0568c83001e005c0ad8beb02e62f440718dad17d217545388a6d08060d741c1809705ae053475384b517e2105c034837d018e0f8406181e70b2206041298149059a1be410e809c80130c140308077019a011c0048ae9033a032c1018c8315da0e741a940cb95d22b5c01d8aeb04d60f2429385311b222bb2004c061060a01dc00480cb07420d4c7098bae81970e84004835300620174066835d0196086664183f31b5a02b40b9821881970e840048353019a032a1e4ceeb0e1206ca065c3f3040600c41d0805d0b9a100c1ae83c91b0a02a410c80130992055c64c82d30686397439b86bb0196139a1e4c203006201741ae81731c2608665fb80e517a900265d580091c262faa004c0cd016208641f98dad015a00245f4421984062fa45388a6d07421734066840306ba02c41f980090152004c007818517a2038c0af82d71d4e2fc420b837d018a0a3c116896c830b13240ab8c9906861cdc2748c2b09cd002601783a11d8e14bc2948a6b14de1734201835d02b605cc5e880e307923a9c25e84bf0efe1c0c3c380090f321d8477c85110839002616b86f518fa1d344c180091bf6086408e81848877164c17544318a4e36421fbc5330a5a178a1d9c5e30e5501861828077019a0d740238bb315e22fbc546805d005e01840268c8304062fec0728e2917b103960ce80e487130e6c4d3430580ee0aae066807f87e61e0a03bc07f00ee2cf2077c0ef08a902461cd8d5a80ef01fc023807715e102361eb851308ee1a0a03bc08d012207b403f8047073e1f2460a820100ee15142ea83ab0382044c32f8cd304ca092c11180bb0baa0b6c01c83f11c921bec5fd8159060a2f62093c1ed040215142ea83ab1c9207042c7866f022d023603f8c0501a2024203fc07f008e2aec046809100fe069c59282ab024e2d021bec4171c75049e2e68a29145a00cc1ce89e312b61d8c3b387610eca1d0c3ad874d0d9a17ac1b88c711bf6323422484470a52155c094812703c21c2c3898b43193a1b1c3e084710cc219ec31f830b8a1e1ac2155c03303da0e7410085450baa))) (q (q (ReplayFast.packedGroup 6 0x13be30d82c705090c5608183150c363832097c119025d114e08c843901f611cc660812e86270c4c71f43c38bd2335c2db43c1819a1e0a1dcc1f507690eb629387a285370e7c003428d873e114a028c0510b4104f62058c6a8113081c6d24051877e13bc028808905320a5c146829b124a0f0414b840f081a0f2c1df891d05320a34637813d075a289c06c8207015a093c66e8d62875b17e414b8685053217ec2af891d15020e7c10d89d713aa16f44e9413d800e0e7c6d38a4a80a3014451140898b42022406c891d0a2102260448063145502262d08051027a0eb4511839f0772034c04443b99e0a292a1d6ca21073e28da09ec9270b41022648e806307362e7a039c19d0a6231dc3588c730e920bdc4a6405180a2011c09e83ad005229347828a3c80a3020c2fd85ed0532014470d80730aa2157c48e81f501110ebe10d80370f690eb648e82990be60ee406d83ad075e07ac1e18928875b020c1dc80db123a0a642f985fd156e0f9c1e181f5075a24a672c8d528bfb0ee42cb80830bda036c48e83c303ea39643d843b986f2020e6548082827b247403240838b42020c146829b0279020e2d083b9123a17f414d85190f8e117404184aa8d6f176c6ee8c4a828b034c634400d81c606746c5800d0d6e1b7c38c80b3028a07ea493c91d13d112d623b84b5141d24963e3891d8bb21682487c5610aea0b62486c0cd19051f2601687c9014124260e784028f93353476c47c38746257a3e0c7f10f771a543f6472b98a63a4a283c5070696048c34285f708fd051e19d81150e4d003638b819d0e5600340a381fa854b0e8c15247af87460dc23d3c5d9186d1e8e01c8cfa8f1f0f3427347878cba27c23a7ca6502ba295239ac5d50aa1029605289548e530af431f45df8f7218fa260c7bd0f721e0466c85370bbe112a152c3ff098101ae152806a86730e8c74c42dd86720b7238ecbfb160a0e8461441e38e22078a063c3cb018d148e29183b10abd1c560b08bd48347068c0e1470d879a0f642714709839a24fa045c08b057a181449d470380122bba37ec009167502961e880a48df71a244e246f99aaa2fea37bc1e70b1d063e2a2858e82a7054c0c746ed9d9e05fa0a9c73502a512c609284b08dc7086c371441f87fe1d043a28c570e9a1d9471b8ea509ea107a161c1b9058517a632a8680884f0fd404a84130a26130c2f441b58a26130c23d828919c2109c0378cc8835f06d400181ae875b174c1d646bd81b2321235acc1f05ae2f82358c03f1e051a0e2f385f50aa1047e08f8505032517c671b87a100b1018673f80608103020449c45158a2a103c21645e986ca11ec1f085930d05178e6af844f0da1178622f8c4a85870b0c4c445dd858e264a232c47714321194504413d934204f229fc3630a7e372223bc67908ed16fe01a8ee08b4f0d7476844d181d61772139c61304e510be1f2842e81df1314077406989a201a21d5c201075516860148a888aaf10146b645558132380229dc40712e114d61ee8e26870f1d941c3453387fe015c7298eb08a5b176406c8511877e2e7a277c5d901a63c2a272c35d1d85137e01c839d1c95133e06a807e84eb14ec13a44c1884239446f044bf87460d4a25ec3d70b6112e61db89a6886f034c21b40ed80de03b41c98123193112de75481c2896b119450c849388ca124a23bc4b51432119423b44b58d221a643458a0a89271a9450f44658d561a5423244778d221a2450344658d422872231c39b095d116e0178eb288ab133c04c836513ed11261068918883b025466681790839111e22b8e68885700cc1b8441d8b4e139a20dc115128a24da201c26f0bc2078a139c2b101f609ca1fbc3f70806280434c8a1688071a5c3578a0c87ef1aac354869114050d1e062834701850fb60258c788777015c4cc437f8dfe1c746a1437980522aca183cd1518e10c0e1a0833d0cb90b6603684150729052e37b814a84c70ffc67340938126001a130c3ff00ae31aa0e0c20103da15140e041f187da150c1bf41a1807233bc050815b1cf905c6019830282730fb42a185b080e70254039412993c20c1a028c1ff00a103ce0ce808580760682039c041027101863b08938808705ec20e4029805202140218a9500c236bc53c4061805202140218a95040e01846668a5280c302140148043152a386c5118a4500ae0ffc6c0803307460d6c02b86df0dc21d0c36685eb06e23a54740844901e604a4593404380e605c4529806114f2010c51183a300960d4c536406194f207c40b9817d14c229cc130826300c229b2131c5970bf617b412e81a704d614c42a889a284c329e42cb85fb0bda097c0ff80a714da154416b841a83e30fcc53c85970bf617b412e80af07ee080c0ff8a6114e629b42a8815f04d614c44b34171809205e44d94043808629e404a804102722a041ce80d504ba294c1e2892707e636b43c18a7304d629b2039c363012a01346908299053632a403980df809a26d2042c029010a29e46548029145629146d38a22810b28ac7828a4480a307ac0f84029810a011c511805114f20e8c04b8419052e098414d825d04c6037c51580cd00122a041b28e4f0f8a36a40148211032601240258a5314da391c54a83b107ea081c49380ad04d605c453940df808e288c0288a790746037c5408da9151e0ff4685850f1539037e20c8008810b) (ReplayFast.packedGroup 6 0x1e425645a58de204b20b2c7310e0205920b3c7310e02059c0ae81648a4b03f407c87f689672ebc0ae8b38895b18440d58402889b0cd40e682b51be10eb625984ab0c823afa13dc16f089909e613d8278836b0b9c0da40a58cea029210ac4c70c9e13a2052c955042a02921a2c34505d50e5622283ac872318e431b839086f735d42ed401b87d613142638d7506f6119c1ea83dd1aae156c292801b07291276149828f032d09c607e827088030bb4689895084f709ec4dc8689136d09ee34a868f139509e64e789bb0d4227320f7c675014906862d2810a80b3016400b81a1162e06c6101891880b306c42938059170a0d945bf83cd002e2dec0d085fd162e02ac06a80d9159627ac5c041b180b22e140d881ef16f617f442d41ef8362068458b820310b506c61b18b7d00b22e1429881ef16f101663388059162e0d8c06bc00716f90166103836316fa0d945bf80d7002e0f34055805906c62df41b28b7f07b62e1c70d80d9048e2b2c5c085b500660fe429385cf179905de33585b680b309e4338836316fa01645bc803f06e21d2435d819d18e609940d88177148e29140fd82d305de2dec102866b065106c613c867100b22de41b18b7d170a31dc3a4879f03621672125c2fd10f906c62e4836316fa19c402c8b79170a31dc3a4870704f200fc0d88e4703b601cc10881a116f6092c1018b1684f30d8c5be805916f214c45c285d500b22de41b18b7d0a622e14293867107b60f3435885b480b301640ff81a1162d01660f7852706c62df402c8b17007219c46e9405986c62df41b28b7f00b2035e1ce839f1702035c5654059802e0f34055805901aa2b2a02cc017079a0d8c5be80af02b6149c1b28b7f004e00cc02e83710e8e1d2c37586cf00fa076c0df8265199a2db402c8445020225dc071808680b30d8c5be803306ca2dfc02e852706e21d2c367807b024a1d143b287410e9a21542bc83bf17020fe402c8e730a1a12b20f7c1a103de2c5a136ce2f192d07be013801703fe35f20d0c36316fa19c4003417787b60f341b4836707a6291c52287b502ee2c5c13c8b6d093a06840f7827b0bfe214c18f881109a605760ae8086834312740bb8b170f6a0d8c5be836516fe0f641e6836906ce00945238a450a4e152449485ff088a19b4270826d0a322e0c5c08401073a068224ec27916da1e8c5c2836316fa0d945bf83d9079a0da45bc8531113e154431186250c3a138444c887501f61fec28c849d17020e7444b42798f6a05ec13c41ef86c62df41b28b7f004e005c0f7427982ee2c5c3da836316fa0d945bf8027002e009449382790222111449481ef838a076c0f787c9159524a61b18b7d02ee0eb458b49278f462e141b18b7d06d2005c0128b790a62227c2a886230c4a04420bbc7b50f462e141b18b7d06d2005c012892716f214c444f85510c461894494817716d924a63d18b8506c62df44938b790a62227c1b485510c4a21d431188990f6a03f40be8810924f08243dacb7b0f462e1442985fd86c62df433885fc8f47214c1b18b7d0ce21ac23bfc4a5011d1cae25088968e33246c44e46b1840e001c58b467186c62df41b28b7f002e00741ce839f1702341c565466b8cd619c44f845fd80c62c5c0ff85eb80e62de2285c621050511661d484591d35040e081897289cb144c0da8de91b5111ae1038996801b00ec006441187fe086c3da800300021cac0fb440d82de132465584d1032d0f8e32482dc876b0c641ab438d8e3625d20a5c975030612ec071814b0dbd0aae1ce87410e8a142c3b2850d00b108561ee846b1c1106b61a381928333082c6664087842a2f540438b2d03322b7c0238f0516ed021e0cc8adf03ea010406a83b517ae08545ea808717b20e740d68bd11c360d4c5ee4215833232a456f41ad83322b7c0d68ca917a906b60cc8adf008e2ddc0d68f05165906b60cc84cf15bd066610a8b2d0332384c5ea4199810e2f640d68bdd033212fc5e84199842a2cb40cc82ab16ed06660d68bdd010e2f641d18033042a2cb402b821b1d261b7c37087170e861b3463b83711d022f4429381db009607fc0cc81c2835b085459681ad17a232240668b770436021c5ec8215165a06b45e88c89019a2ddc02b8597074600cc6878e930dbe1b8438b87430d9a17ac1b88e810c1e0aec52d81f6835b0854596820707ea021c5ec83a314ca29842ea826116ee03340048bd7082a393c1088d8f0e4a1c6429387450b6617ac22281ac84cf086c6e58e92842b00b43698763042a2f540438bd9074624bc5ef4215842a27745ee4215805a02840438bd9030a08545ea4087877e021c5e48ade810f3c4c5eb826717ba17640438bd5073e018c59680d9173d021e2ec8f1317ae01741338bdd07c605145bb8405135e103c5ed8087165a34a436c86d10f3e315c3a684e519ce38dc27c838d0bb6149c6f3408781b2021c6c284d70869099e206826715bd10363bf841116ee17f45e8840d17aa277c35845fd8efe0f5c1f38d9c881b1dfc2068bd7073e10445bb85fd165a175c3bf8089040e358c30e80d90d7a2e8c1f380ad034e103c5ed817d17a60a1c5ef83c304d619f44d5477f9c06036c56f80d316ee0364358cda7165917f605880068bf7181421c877e8be7045c0278df484df183417e826e8bdb10e407d84508a2313342844131823204c208bc61b022d)) (q (ReplayFast.packedGroup 6 0x1e3a219ca5d03ad06ce21987d710ba10cc3eb81b28f93009c00b861d0f9125b642c86a910bd25a60f68e20886701d402c836312ce1f5c21945159d820efc28a49678b96173c6194961892e13a24aec3cd002e02a411d80ae92af217c34e885c92a7144c0c94951804a0f640ab881d112220c409f8086929f0da41b381d68faf091c11e87d6929b141439e4947802e00940848499022120de05f8836928b246c064493d904a141c44d493b86d20d9461f493790e215e43fd892d011e01e45844933827e2f8a496c8a700b2107c45185630d462284494c89d124f0e14245889a90e3225c4388579083d23c6438841f0af222d2438c5750ae6033a21bc43711711d0638c89010d36238238cc6a70d1e238a28ec51d11fa1ab447046f185de03ec5e246d391fe1a3c47e41458c66051235cc0590a3a1a84347891b11fd1a1602c88a7114a1a2434f87191151178e1b18bf68b6b0a846de4557999a0a0a2a0c7ef0d421fb228ec6a10d4e237a28bc8070d421fea1acc5170d090c0631a864d13e109be156826e84971bc4432422b83b2212a0dfc57b037d046e08d88f283b320ec3508848823723c435088a0819f225c45b86a1117101d61ed85d51a1a01d204dc4d311f623dc34a88a280eb175402c8363019e01d414a82a10c6618d455a85cf11f623dc34a8357114501d61b180cf06f217541ed83cd06d200841e9807501362d641038300813701d42ea83db079a367402c83630136081c5a985b50b9e046c0d9c23b0fd5046e47c841f114637d4125409b8baa173c42e4075819e016404d836307b60f341bc836900420f4c6de836317f60d9461483f907b60f346ce8c1f006e17542d8852700ea1c7407485e30d7101d60ce803706c60d946148aaf155a0d6403a8047171e017c0508c4d0db21b443838c570d6606cc62f8e3702360abc10982171be1068601683a10aad05161ed83cd0a39026e1b180cf07a60f341bc836907b600846de809b06c6033c1bc85d507b60f346ce805906ce16dc2d8854119d206841438741028a15ec2b1830304560f641e68643092e13a40ec817e84570f641e684e702fe190c0ecc6d3004e00741e980dd045603240ec8d588f6b0f641e687b48e8301641ec83cd002e00740fa8741083e15e404787b5893e1ed23a0c1f5002e007411d8c9e834300743a08059028a0f641e68017004a11840d087b5894a1382181c3db07b20b341818356828b05143da841f883e23e447b86a111451ed600e83d3045208ec062414581ba05143f5474183ea3a7a35cc8af11721a8c45a45e38a1a34222dac363019e0f4c1e6837906d20f6c0108dbc8acf21e434d88828a3b0da401083d31b79134e26986990d5623fa275c4eb0d321a9448044eb91f61a3c47c44d391521a44452443780f2202220fc41f114e1a74452441f8d561a9447e42ab8d56237a0a2c7ed0d3a1fba067c5d5086501661b18c0b019e30742ea805910e20514155839f10a90aae20f8af6828b0aac01c83db00b20f342da85270736374a067c3631816033c20f83d306ca018c78a8b10819f01640678363004e005c5ae81450a4e14c46be8b50828b0d8c0678b5d10e2107c562839f00660dc43a2876506c6033c5ae8871083e2b141cf814513c62da20a2c5d90e820d8c0678b5d10e2107c562839f079a0efc0a288b5089e2c8a20fc3651822107c2698c01019e2d0c21b816102c62f7c69f8bb8886f033c5a18c1706c610dc60544d3819e305c01483d9079a0da41b18367004a2d0c5508c0b0a3a075c5dc843702b6134c66f84e8886f178c0238b8688670f4c3e343198ace15bc314405989d60f4c1e680590b920c641158432863301642e484eb079a0f4c35c801d09d610dc15588710632001c1cf8af68d73036c35c405989d6033c3da89270fd608ec11b822b01b6228c423886d06322d0c0e682b510e2377c3688c570e9a2a6c54f805919262bdc71b811d1359249e2ec84ea8f6b034c3da87ea83a7074c2af45bd8fd216f43f8487186ca3042275c87109d6305a3e4c621038913ae067836306ca2d0c6088c0b0f9213ac02c487186ca002460847b5803a0f4c116823f01890aae5a180cf8556033c60b43018b6a1ed42db426d87b20094408830104da229a067c3cd07a60364067486f9c16226220fc017003a341a18cc36318150aae1b18c0b002e0c640c380cd040e386c1b2841916220f6c1e68af700b200cc1558d3906e10aae1b28c1107b20f4c20f82ab183510ae42982ef109d0c6620c83651822307418c8009170d0c6610d836518220d8c60587c9079a009c00b8c5f1c8e1b7c5fa87430f0607b40ff81c301aa149c2158af681570f3400b80ab063202a23e4c36306ca30441ce8c0a8f6b15046a446d38fba1fbc17e87da8bc70e7420285e31cdd134e1ed83cd07a6058c0ae84d31801155e369855682ef0f6c1e6820502ed0be6408888505f2229a3d1c3eb08ba3ad23b6c0251c5d110e270810709cd0f56007801308f2110c1ea83928997337c26544a98c6612a20d0c10f034237d23afc35b0ebd1d1e3268d4e810701440418a788e630bc417d89da8de321c4350886e8dd7181431f4451822a0cdc393412f887204bc3b684508d9f0ac407b860d060232fa358ccc70e450c4e499823b137905460a8834306250b0e19082c282cb05944c246718c620a2c3be84748bfb) (ReplayFast.packedGroup 6 0x237a2c5c6ad0d3623fa12ac8430d5a212205fc1030de201d402c825509b602fc29587470b1615fc421869b1099162e03a852b0e8e1bc426d810300b20d8c1e985670f8e259a2b3c8fb0d362372295c63306d20d8c1b383d30897075c1bcc92506f102fe12a86150de2136c0a38527020601d402c8363089617e45518677064a02fa225c6150c660da41b1836703ae27c43a386530ace06ac60f82ef11161a6c44a4255828e0954440844b06c61524425444b8c22040c15686f100b20da41b3852b09ae23242bf84eb0916235421c844b0ee61b1432087b5194e202444982ef19d914ae02c870f11c109560a381030de2016412a852b028e162c427823f0fb5162e1b1854983562faa295c6090d4e1a9443e88dd091606ac26b88d104de231421c8ce284ab051c304810300b21a9c35286f104aa21f446e848b09ae2344462843908961dcc3628e4d094a201212ac1470c12040c02c86a70de201d41b18c090cc215fc41c884304aa135c245883f108218c421c844b0ed61dcc36386c50a5609ba0a3c1030de206cc03a805906c6005c01283650a92051c2c5827311d621ec42286a50d4e239c46c856d09ae128424588e5094a230445888cf1006043c2f6458b883e08ac2bb88eb0d4223a22a4c36906c6136c2a48ecd0b07236435688e88a930da41b3863304e62364357869b11ce25ec476414782061bc402c814711d621ec35286a10d4e183447388e911b2135c24588c1119e10e43f3844b047e1dcc05f86c504dd051e0d9807500b209cc20f81470a73217c1d2c23f0fd9051e02c8075020609cc350898510c1040e0d9807500b20f641e6836906c614e408185270aa209cc30e86250c4621c445288a7083e21d427086890d3e30242bb85611aca22a445087bd0b161d5404083a4820706cc44f8549020620ec11c8852820706cc44f8103114e0d8c2a4891d0a721bc41b48367028e0c9436181d7017e2a920a3c1b30de2040c45384dd1132183c26d889d0a72051c43a81ab0b0624a4452458386c614e40d98103114e1bc426d889d028e21d40d58c1f00ea185433b8653110a10ac1b18017041e1ad40538e28828f06cc03a80590c4237d433b88a50c9a1a4c454410380ea0d8c2a48c090a721bc40d9805906ca1824332866110a61664452862b0d121a7c454889d09ae226411c883b045a0af443281cd0b06307c556852b035621d408187fb0c7e1edc3dc81470bf624f22ccc1b300ea0d8c2a48c0900b2199429c86f10b3215fc41d45998b060d8c60f8df5035621d22c1c3630d062faa2a4c5390de206cc03a805906c60d944518549114e107c2cc8c311846160c41d81ab10ea260442945838366160c02c454989b6227434b86a9115222943a3832510a514e63788027002e152433186070a720c8c19281c68c0f1bc42a4866305da06cc44f86c310ea1844303899311491b0e18f88528cc706cc2a4889f034e1bc403a805906c6198c45386090a72302433288530d86229434f889d09ae226430381b9107613043944607913e069c013801710ea0714303856d0e4222843c087938a3614da361c6630a7215241ec83cd004e005c36184e10c3217744c446c386c60d9402c81b30cc6229c03a85391812199461485690afa228449388968a7306cc2a4889f114e18240d386f100b2228c20f86a30b32227424584d71136226421c85390d861e4a331c5490de206cc03a805909b6137444e88990cc6228c34b86a911521d1c452492989823592331c1b3113e183c0d3807500b2198c4528693115213043268d650cee188443a4663913e183c0d38027002e15fc2b481c51142045c28d80f10a6e37e409545498de206cc03a80591252152426d861d0cee227432688a90d2e1a4c4518573114915260d9805906c6005c00e83650a92107c2bd87b5126e20ea2a4c1b3114e01d402c836906c60d9c1b28c090cca198c6148aaf0a9221c42bb85730ac220ec45288a10d121a7c15e81cf070a22a444e889b194e141c2468997110924a60fe81b310a5160e2bf856f0b06228c45088970d4624a2341c1ab10a60c7c43a458b873606cc03a836306ce0d942a983850b16226c3418ce4932f209420d87fa9327009c00b85730afe12da4c4c57f0389261e1c2848b119d261602c81b31307107c11f87ee93030c7c6fa45ed81f60e145e5427386d20d8c4c0412180b20da41b1801706ce007409081bb0af6185c440884b0ae615e427588f9194e1abc44988e105de129421b808f03fa2c12090c1a7004e005c475812111020714308898311c2125c46484a5101209cc3918771091617b446a498380b21c3e357857f11f104860d38059063e06e408b8963109603c40838809056a2324307898311c21abc47c857d0ad210dc4798121196a1c3a4c1c8090942122c21b812f11a9260630b8550903f0da41b185510af63882378c1b3102201641ec836906c60d9c012881f0de2207435686950d56205c410881b0c6a316c326891d02aa075c4f88c430c42203c40682ef17ed1bc60d98811103e01d402c836906ce18cc37888170d5e1a6c40d882112f724740eb87468de306cc408881f0c2a18cc1b48363002e0d9c01284d5094a042c40987f30a320de40eb89f1022e194c40686f1101d207e02c83d9079a139c40f84e90d42125c40e497391ee23ec34488f892e31a4c47b478f87b2))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e045815b01760a061ec83cd12c2139a13ec27d11f21abc470427d8d4a1a9c46e42398c420c02090c58b0f1102ee045815b0366016405d8121114a229c344869f115222740ca8c450116056c0d9812100b202ec45388a50d3e227434488a9032a01d41b18c090cc2199411c826d8d0a209211cc88502cf04fc0b382dc824301640d980bb083e022c0ad83cd002e08e409041b98c4e13a2090c08b02b6016405d851d017e065462281210176022c0ad81b3065609b2090c08b02b6016405d851d017e06540d981b9037609b4196891b083e02fc0dc81bb02b608fc090426f879a056c1ec84e8824304844a8426d8116056c02c80bb0a3a02fc0ca891b06c609b4350889103c620c2136c3631126078c41941bb86d20d9c621827d194d06561ec802502ae25340aa40bf8da61a8434a89008177022c0ad81b300ea01641ec8363004a02ec05f825d0c42040c0ab830109a606540dd869511f612cc0ad83cd002e08e6057823f015106ee12e86210602022c0ad81b300b20f3400b88a90d26227411c80af05860c8441d8287057a13540d381bb1132227c3758605098108e6012808b02b60f6403a810302ae06e61b184b2832b01d4081808b0366016412e8621060200940ad83d902ae005c0ca88a90d26227426a810b03720c8442941b9858a056c1e68017050231e41b185e30e2a2ce20cac25d0c420c041b18695112a0bc45fb825d0c420c041908862817f022c0ad8017004a065405f412f8c6a193448e89f0817f06cc097887500b206cc045808302b60d8c0dc88a90d26227426a889901fa02fc5e282f504da22120dcc64d0c6a056c1ec83cd06d20d8c1b3802503ae27c430f889909c603f462d8bc502aa0bd46218884825f01641b486ad0d2a1aac09784d50b16237431a864d123a337a097c08b02b60f641e6836309c606e45d7815b07b20d8c012812f18b6055462181d903c621cc07e888883c70bc449941d9904603f441341b987b20f340ad84e306d20d8c1b380250ce602fc097863518b6329c0eb8155123a29a4417813f111d04be46580fd110502fe1b4836306ce297c21940bb8116056c0d9805906d20d8c00b8367004a229405d84d5118e02fc43f811105f603f452f8a5d025502fe04581b3114a01d408180be8257075c5e241038c42194c1878676817f0d8c44882f117ee0c8442f40bb82b60f641e6858b11be18d43268599123a27c430f84e2811706cc02c86f1020602fc05d812b0116136c2c586350c9a04bc46f8599123a27c40f687c8825f01640d986f1020602fc05d812b0116136c2c5864d0c6a13740d3836906ce0ae435686ab11ba22fc48e860503ae1c7c2c184c10c7d022e0d38027002e107c28e84d7025e08ac0e28e210ac2046c0e781b90d42022c46441b9874a107a097c41f0aee15b408d812f0f2a1d7436287b9037221fc13788fc83731a846b28880825f04bc35088c911d6146c3028536825f23a447e86090f2504ae095807500b202ec3788103047202fc0dc812e825701d402c80bb03661bc40818239017e04ac0dd812f90c21a8442f412b883e009c00b81c3047e1502090c6a10fdd02ee05f81030de201d402c8363004e005c05d81d9025e30242dd8573038a04ac3a381210cca2fda095c12f0256128408180590de2009c05f81d9002e16ec05d84db02421a3c45d807506c6302433284d7123a18cc1e68369003a0d9430d89631892330c38e412b804e02fc0ec8017025e16ec05d81a702061bc402c8719024213742b981c5022e258c2be856901e208fc095869b0fe104ae45f8843056a200445788db025601e40e781e30edd04be05d81030de201d402c812f09b61d1c17ec5670d5e1a64471412f83b202fc0d381030de206cc02c8027002e04bc0df81c50242158c35287b511de21f4402884711e2073c15682fd0c1a01e4201412f80b2040c0ec80bb017e1bc41ec83cd0c36045c4b185dd01e2110c24584a1061a06ec09086a511ce2014462884711a222d430482b700f204ba186c8610d4a21720ecc1ed017d02ee0ec810300b21bc429580bf017606fc09086a505da069c0d98027002e12dc2b187b5132623c4402887d108e23bc03c82b70c1a24220ecc0bf0de2264c2bd810300b21bc429580bf017606fc09086a70d4a069c43e88dd11ce184413784d709161c8c46288d10ee232920dfc027002e06fc0e340bb8a561bc40be8633017e06cc1ed83d9079a00741e9825d0c360c7c18687b513e2264c3e38c490cba07b477f825303b2037462585130176121437941d983da32b477f40bf8de202fc0ec8df502f613ba0ecc0bf02061bc40d9807500b20764350823904ab260c430423980b2136c191825483b302fc08186f100ea016411c81d909b609563108ccf0b1508e618f885e83b301640d981478a72107a05fc1b300b2051c05f8255083e0ca447e887f10be0d8c11c854903b10ca605f81470a4e095437880590206147426b86290366107c1b483670d421a544408901194e224c17785ed130a0ca22f6c363183e06ac425823910c1095605f81030de2016426d82550557166415588dc8b331abc35688f684ab016408180bf0de2136c0a385990d5a21fc2f681ab04aa08e442f45ed86c62faa2ccc91d00b2162c31a864d13e21804658887911be21a42cc884303561c222ccc23910b1162e2c588e30d2a) (q (ReplayFast.packedGroup 6 0xdb415888eb0af6158c425816911e504c624b825d026106ee02c868b025a051c24b816500ea21f424584a1094a234445a880503660ac42bd8563108e23bc0b4c079070a114a0b2c8c90d1623120a3c1470d161a3446e414791f21a5c470412d8afa15cc09688eb0cf201d41ec8017003a0f4c1b288b906da23240b285690afe127c24288e111e6212c047843711aa14242798385161904b62b9891d010619e402c868d025a236424b8131094a15cc43d84a11162125c4608017003a00941b28803021e03ec2b4857f11ca023c4228079130e2b6a096c57d00b21a3433c862d07b2005c00e83d306ca04b40a38165117e127c24288010afe233428485691086023c08c88db00f20aec1c281cf1286289458687970cfe1cb20b2c91d010619e424b8131094a125c43b8165035605a20b2c497091622f42b9816502d315fc41f41658ffe009c00b801d06ca076c03c81c5011e2bec1c285691185051e4578497115504b6041807506da15a4459807506da04b2098c63307b60f6400b8025094a186c4f8865d067a0c246eb810b022d04b62e1823310cd020e33c808b00ea016445380830d16125c4518899025715cc250889f017f0db444b408b80ea01641a6808b0cf21a3c04180bf09d6128424b857311720446464836d11d5041602c836906ca072c2af811b03a20e14125847509da32b2045c059069a04140458254820f073c0e6811b1276092a082c08b120201641b48367020a15ec30b85630ae6212c65388f304fa0ad40e788930c5e122c25282570666235440481190e4e1c2c0f284a1086d0416045807500b223ac082827d094222e41b684971191041604589010ad223cc475807506d20d9c2bf857d109622e41b688c90c32329c44981cf0c5e0ccc12b849f10120adc03c848511aa046465c813081e31864083408b80b20da41b286a7011603c40888105102e1d0413e8c411b5615cc46d85e70cae23642bf888b10860bcc15a81cf0afa22bc0f1849f100201e42568879020f0b1c083828313260a12082c11101e201d424b812d0256128449d813f09160d246d5891b0d0e191432b84ed094a15fc0a38105066e05a441f88c30ffe22f40b2888882d30db442288e51006233c4468165856a073c08c838504ae19c20a3c83d115622c43fe88ad110e22cc15a81cf0c160464318843904ae0ccc0e4412b825a01643528075036604aa096c0590d4a0d341b483670af6185c2b184a50ae613ac4628847100a23bc2458ca7056a18bc0e788d1111e10e408c825706660a2c3be8473070a23c2088c0f100b201d4088812d092e246c27584a10ae604fe45d88ed06da232a096c0590d4e0d943a0827d10d2141c466857f00b209f442182b5039a15a42b9857d11b6236445781e3070a127c2ac88010f2e1c4c4c7411181e20164353811104fa21a4415857f1086016413e874106d20d9c2b4857d11b622bc31781e3093e18644008ca7022a01e444582570899044608880f100b21a941b4836709d621b4417849709160cd446288d10c6204b4473857b0c2e211c2528ca7056a0734402888f04ae0bcc2288738825b0164352807506da04ae25088b4822303c42508111023f215411f87de8223125c03a81110fc20db42b987e6822301d411f8573092e216c1b68856820b20b41b6882681e301643508059069a051a045c0590d4e1a8400b802502b60bfc04580f10256147405f8195020a042440381bb056e224408886b91061044608a83e30b4a1cba082c15b00b21a9c095851d017e065407882ff0d42047c4188111066e041443f82ad131a32f439d834e822303c417f815b002e009408881bb11220ccc09f8164825704ac24f84a5094e078c457412b81e2056c02c8369002e0d9c0128dd50216125c24d84850e8209f44008cff119a329c2b482b7108618c408c888b11b6073c0968257066632e208fc34b023d02ee1a58c468117022c16e826f00b21a8405d812b10fd02ee02c851d069a02ec17f82ad131a1c8c38080590d4214740ad80bf032a05a41b2851309021b3c2d18bb508de234a140c3d9079a13a20f1c07500b209f445f857303b30db446c41b391ce0db4462408b82b6022c14080590d4204ae0ad80590a3a02fc0ca83d9079a0da41b384e90c4e329c4488087027e246c41840bb8932145a045c15b00b21a9c05d808b0152129443c80fd117d02ee350834d0a3a21fc07b80fd0a2e126446340a98a4a21dc07b87fe8117125c3c740758116056c05d80750501020e3a088a9114e1a3444e4075861a0b1405d86330116056c0d9805907b20f341b48363002e0d9c012861500ea04ac04189f103ae194c0ab81e3015e02a411f819185fa22a434b88a280eb02ec319836906c60d9c1e9844b09aa02ec2528615061a0b0c045815b036601d41ec83cd06c6005c01286770ca6055c0f180a9175e0764066819083c7078c0ae8b5302be2cba0f1cbc5174a0584594412b861a0b0c16280bb0c66022c0ad81b300b20f641e6836906c60d9c271889d10f2127c17e82fb1002247407b812a83b3056c01283d902aa0d8c21281d903c621cc07b87f8861b0b0c05d808b02b6005c012830c85870b0c05d861b04ba18cc045815b07b20f341b4801706ce00940eb81170bba042c187c4a509c50c364c88110858b0b1416142dd82b60a02162c0bb06c60f4c30a83790601) (ReplayFast.packedGroup 6 0xbf444e42438c421f6a11ec0f70fb9078e07b87dd01561abc34d87eb025f04bc3f841d98d5a1fb207bc0ab00ea014412b861f06021fc413e83d304da090c11e807500a202ac12b861f0602078c02c801704960da40138367004a1a4c3f686330ae6127c24285bb0bfe14444c5883702121f3c0ec87db0fa203dc5e0427d83c61f92138c2710d2e1a4446f427192e22372136c27103c6016413687e484e301d402880ab04ae187c18087f083c7078c3f084d5015509be1ed83cd06d200841e985b484db1a5c3f5425783c61f8212ac61f0601092e05581e309ba1f82115c6910d52238a0f1c0ab193601d402c84450fe2078c3f2822b0fd61a443f684a101e2158c2de422b845615843f485c304661f62115c44500ea03c411987d90b8615ac3f441e580ea15cc25080f083c701d402c86930d2e1fb43f585730afa03c20ecc1e309da13cc0ec87e283c713dc3e941d386d20d940e941d986ce0d94091847e8117022c05388a68107029c041890083ab13d446b408d898a02320a0c03b028107361ee8778832314340c841cb8c2e207a0e4c033092106fe30289408377184c13841b9856233b20b4c04715d5059e31385dc817f1a6405f41338a9604ca0b2c1d50a4504c62898468814f197c053412d87ea107201ac03519ed04ae2628e14811b17dc046411b87a214d2082c58d1aa502fe2e48492817700dc76f40ab8fde029e05380ab020a016405d80bf014e1fb2082c0bb00b2029c055869d00b21fac05fc23b12ad02ae3eb80ba814f02ec03a80bf092e029c2b984a1048e03c2053c0bf092e02ec1668633010601d4053830306ae0a5c1a089f10c2e128409f40a7817e128405f84970176020c03a80a702620c4c09f88cb110615ec2b1848b094a213447a88d710160abc0b440a7817e125c05d863300ea0d040288177020a257405580a71bae06fc139811a820b02ec1e68515017602fc319807500a205dc082812b092e04b40b2822901e202fc05d83410c2e207c6eb81c882cb18cc0288177049a07f413980f0825b02ec05f801d07a608c44a280dc8257005c00e877e8237215c42d836d10a9041624b80750af60904078c7e70fbe0db43f040bf81760b3402c8083017e059c1a0878f076a06ea067c1d9117d02fe05d80bf048e15f43ef40bf81760b341cd80bf019e15cc48e86330176020c03a83db07b204fc441861902ca1e1a067c0bb07b20f341a08357048e328c3ed40bf817615cc03a80bf06da03c205fc0bb017e127c11e8856817f02ec04180cf017e08f43fa40cf873615cc48e863300ea0da42f38619027e0eb464740bf817608cc2b9891d0c6615fc4f8856906060bb406780bf01e308f442d40cf848e1f5205fc2b100f212b40e681cf10d502ee041808b00ea01641b48367115202ec43a80bf019e227435188a30ae615a40e5889f11421fec15880f106da226430c8ca70afe221441d82f7039e17f2078c08b017e033c1ec83cd112e126c27040cf817e022c05d88750e56022c067848b1136125c44c807506da227c2bd892d1076129415787fb00f2114a067c497113204ac03a40bf8116020c454836706ca02fc067889b08fe0a7c34340cf81161a14082808b114a016404188a9017621d4306841f05661a7c44e80bf0e7a221417b80f1019e01d4412849911320db444f856102360e143c687750c7d041602c808b010622a405d88750c1a2294159869f113a02fc39e888505ee03c406780750ff637640828898820f060c043410590ea0d9428c84d708c2204419580f7178e0e745fd40f18912226c25184950ff6226407d86b119d902fe0458059114a1a7c44e80bb10ea183404188a909da1404282889b104a0474078888505ee02fc3fd8105019e04b439f8106825b022c45282b30eee32f46768107892a2262082c08b114a0acc0788885020a1df43df8d64820b022c452811d0c56020c4548105083503c604580831c4622a205fc08b010622a402c88a50d3e2274280889b0a0a209408e84ed017621d4159849919a2226205dc08b017e09b41b383690106022c45480f1194e02fc452860300b21a7c44e80bb030204b2078c08b017e229430180590d3e227405d83d9079a06e205dc08b114a016404188a909ae226407880cf0912226c08385e70176209408e84a30ff60afc66884ed0d01041e45280cf0912226c315841f04ba18d41b4836713e2329c322888504ae21c42c0856b113e08ac08d851b057a17ec2ef40f18116135c44c808b010622a403a836906ce0db444f8625194e221407887fb0d863442078c059083e15dc11581070116229415e862b083609b205fc08b00ea01640f180bf11461a8c44e849709161294250889911361fec44b836d0872046444f857b0ac624b441d88a108e60aec0e7877b0e22263a05fc0750ae615f407880bf113d078e04580590392227435188a30afa225c045807507b20f342b9889f06da226424b84e6817f02fc44c41cb8ae6227c03a849f11320db425388968393125c14041bb90b21a8c42e416791f61a8c471412d804a0f640ac808b104a2214324881105f2059a041c083011601640a38689114a19e4096897300b21a2412387ec82cb0b0419e830906ad051e04588a710c208ec3f7412d8d221a2c47e40838cf20164041812d028e125c0b281310376220403a848b0942129446a88b91012))) (q (ReplayFast.packedGroup 6 0xd9c1b281d700b6136c28980830e7a02a407480a70ba22eca053c7311145023e31a83db079a0da401083d300a236f2041c81b103a1aac4084023814e051c04180fb004602ac1b48017003a0f4c1b2861501e2033c166823100a20c741ab86d7053a03241208247011e03742af8589028a155c0e540cf82ce03e407d80cf09ba03ea07cc0fb004615cc07c86150b420c0207cc0f900b103c602c802301560c9411d84dd01e216bc2b9874701f3136c0c840f1804618540288301019f136c082408380b203ec01180f9059e127c04180f1094a04442d785ad023e033c43786af03650446055823b011503c6088808300460b3c07d83db079a03c408fc051063a09bc1ab41118046127c02c808b0c2a12942d08301020a15cc0c84083804603ec08f813f0222059c04141118046127c053863301f20da41b38051062a17fc0e586150221059e01180f7011504fe31980ab06d20d9c11d8051011618542ff411f8046127c05380fb01f202ac2fc85e701060c040458111062a08ec0e540838046129424f805901f602ac0418d6b020a15cc0e5823b0321041602c80f9015604fc06786970d3607640d940fb8b42008c08286150c660da41b385ff0cda008c0b380fb01560da41b2811f059a091c120823b06ae072c14e8b92823f00941ec8105004618cc30a836906ce17fc32981570602059c02c80fb01f2005c00e81770322047c2528497021202a40e9827303ca15ec04741e5879a0d941f686f9073a0e8c56d41d381f221bc0d98699027d05de08281670046185407d80f9015605dc11f840082ef0d945fd839d17f1059e2d08023028a041208fc81b10221a644104105804618cc05581050106022c1a082cd00a2091c0bb8356820b03ec01180f901560da41b380a70106022c1a082cd06ae08ec0e5832f0222186465340fb8156029c07d811f011503ee011825d0c660da400b8367004a03ec0eb811702ce042a07dc02307b20f3424f830e81e316e42b985b6804703ec05580590046026c12080fb0046014407880590136020c1b2858d03a607a408241d38c3a0da41b18027002e0c6c18b866b195d008e07d808303a6136c01280f10b5618740f185770bb2008c38f86531c7a016407c80ab079a0d94123823f07da25a408181e51d1a1be20f2c017003a023c6508e0c8207208440e86951021008e04184db09aa247402c80f901560da41b18367004a0d940eb8209047e008c4b481030a2638f454881e50e9e33520f2c67d1041074e07d81bf80b202ac123812081e303ec0df80f103a506fe3eb81be83ab09c447f822b11f5074e090805881e303c426a81d281fb03f447181d5106903f607e882b09e620a207ec4f709f62332078c05901fa03ec09f80f101f202ac34a81d9848e21ba0e9c0fb010506fe2c781d30b0903f607880f901f604fc07e81b281f706fc07d81d90b1e02ac120808a83b3079426a805903b206fc07d80f903661aac07841e583b20d3407d824b00b1076631a864d047206fc07d80f903ca076443d836d10ee1354117805884730da41b38256845f21f4354887883cb06fc078805104a9076632681bf01f603e40288255036621bc1a080590d52033c32880ab04ca12bc6c182ed0636090441b8cca837f06fc09780fb0c9a0a5c1e683d303b20d6421641d98b4204ba0dfc08b037702ac053811f8476218207dc0ab048e247407c80ab023e022c1808255025e03c443780fb047e215a07dc0f903b20ae4300836d01f618fc3dc8cbd037606fa0ecc62103ca0db40ec887683cb03ec0ecc2fb037f136c409836d1031047e48e811f025e022a08fc1bf01f2247444f836d023e22620dfc91d01f2016428e830104aa18742c1836d117e1ab4463412f8c3a0c0208fc255011503f6348805881f3047c45a80f901fa22dc05580590d56090444b40fd81fa22ec05380f7117103f607c856f1166047c45a80590d32225c11785c310cd03e607c80a7117103e607c88b7023e22d4055805901ee22ec34c88970462170443340f78c2a03da07cc11f0c76163c08f88b500b2029c34888b91176187407bc051060103c607c88c6815703dc0ec80fd01e21f8407b891d0156187c180823d0f82016207ec49703c903e645b836d11d103c6222807501f2076407e84a5025e03c207ec0f903b203f424581bf025e111411e807500b21f9c09f836d0d2a22da0dfc1d901560d9c1b2864d19c904be11e80590f7603dc055861d025d03f607c844501ee07640f284ae81f308f40ec84a10912128c07c82b70572201a07cc0ab01f203f430e87e681fb08f407b805901fa1a542ba88e881fb03dc48e80ab060215d447640fb8c3a188443d40f983b202ac0df80f901fa03ec26d87f281f306fc0ec80ab0472201c07c84db103908e611e80590d2a090c07b891d01561fdc11c880a8487076405580f909b61f420dfc0f7123a02ac0df87ed04da090c180426d80b208f434a87f0837f1fb4307823d03b202ac31f87b9197a33644ca82fb037e136c40a40f780b2076407b80ab002e009413e87dd0fd61f6c13686ab0fda125c30a84a50fc20c043e7810f01f6294a13ec0ab04ba1884180826d80b203dc3ee87eb0d321fc212bc25d0c4217fa0ecc1d900b1078e1b483630b5615420ecc0f703c61f740ec87e484970aac44e88a50d52228a0f1c0ab0c2a078c3f241918322) (q (ReplayFast.packedGroup 6 0x1514100811307563b9c2ea8029060e154c2c38589091e126c1f886ee813700bc047807f074210640538009000e2c5c5a08a2d1452173404d40a7805e023c03f83a10832165c05780090b9e001c5a1402f87e6029c03f80c503fe1e0c66680cd0152302453d8a77175e2df401780c9013502a606281ff009625dc04380a700fe02a42e6809c815300cc02583f907420d743c88307179a25ac05480af0ec618bc297852904b6038c1d940c5814e01fc5f98beb018a00cc5378a6b07f20e843c88307179a25ac4ad87670ec21d940e7852f0a521d6c3a686cd127e39cc0e48bf508720aec08c81e10e163274363873f0cf6198418540c98ba2302a062c5d117e9029e05385c91d3a02f6104804b040e3334044c12703da07042a281c3022e0222053c3f5040e165c03f8029014e33340578a7d17d62ebc3c1804b1bb603344bb815b16fa021c071838d180e17546ce81ed0a8a0df42c985910226132a057c3f907422f344b58e57060e256c28d860f0eca073c366844105760722055cc070a1e302a054c05d07f20e841ae879112b62f343b181db0a4e1b2a053c033005e2fac0cc8bae81370e840428790811f00b40198b388117070c0c7808982ca161a03fc07516fe015c03f826717d901fe0688c03074601fc59d8075000d01fe0688c0300660e8c03f8c0f034e2a0c53f89e300ea2dfc042c05707fe1d843b28c570d9a02d40598e811bc2020e10b8213022a318203fc04b150a00a41fa85450416376c0f685d5038225946ce83c903460b6c2c8855f0b12161c250812d022d01d620c800900fe033403a8c03121a33c41f7820704062fb46078bf90862067477587990f3a31f43828e5d010a0b5c5d88979010d01d603f8419001200cc1d1807503fe081c5f684bf181d01d60668075083200240418c0f1d8e0d4c2938bed0f0607b41e5879b0189020e0668c89030e17545f6800f049a067406281db1362149c044407f88321bf400480831a521b543a286d90f3e149c03f8a4e8107106400480830bb6300a041c3fd0672173c608407f805a149c2a187af180501d603a84190012016c1088083011601fc5f6408b9906300c1d184bf0e4a303c29383f50baa02b42d9815102fa05cc5fc8d1d010d020e20c80091906300c1d1803301062fb46448783181e0f2c76380c30a4e07b43cd4083883200246418c03074612fc3928c0f0a4e061c4b28d8880eb1064004805b042208b4113822900ea1bf40ff820704062fb46078bf91b1e31f43cc8ef9182101d669486d90f3e1aec6c781f903ee2fb40cf820103fa303c5fc85cd1df20b5448883511255016e023870280b30374483405184b2096c359402780660dd2012c01702de13240758e2f09a232ac64283f30092155427380bd0a0612742f7819680470fc46f1867518a9007631c84a8802f01d400b801d0115008601982a4803b06ec00bc01707a63c5200bc02300b6007400b802100b1005e0558025048e005a012c2410155005e0288083063a02ac00e805b00460f641e68027002e0f4c012823b00b207543198615059a123c24d85790dae142437781c301fa2fc40d380f9131620da041c083003a016c01183d9079a016473381d48107008c2be801d00b606fa010c1910afa048200ec01d0046008419084950946005c01280830a16136c085408380b2007401184a10042016c05582c1047e026a010c01d004a136c01184a3002e12540858cd300b6009c02c84a1013600842ba858103850086310825d06d20d9c1438285052a075a00ec4db0046128c02d801d0042023c32984951026203440887f30c26020c0dc8cbd0f72128440e81030c79023e0118025002e042424a80a90042194c00e805b09420164064808f014e19b45d6408f914a21d444287fb0c0a0acc17a86bf03710086028808f003a016c01180ab00420164081809b094612544a385810aea02a411f8327015d032646588c70d2a2262057c027002e071407888371775023e12f808f06d20d9c17582e90542075a047c3d9004a055c04783111c5d023e1ec8e61004a055c329802102aa060400e850d00b6016404d808f0bca02ac1b282451c42078c41b8aa7155217c40048a48811f0f64730836906ce075c1ec876c804318cc30a89f0803b0f64012801d1db6055a00ec0ab04760144011808f0cea02ac1e68017047602bc00e83d30462008406483c501b900861ed83cd06d200841e986d7052a36f2047c0ab00460e6c1e68369002e00741e98365015e091c12082311c4203e441b80cf01920cfc25085870abe0a8c4a9405b80460e6c05583cd004e005c00e83d30c6a193411c805b01ee316c04784db00a202bc09781c7048208c441b80c9019f001c59a408f81ee316c02d86350c9a08e4012808f05da03c462184db1931023e07b864d00b618d411c808f019e065407440cf89b603da047c059011e19340678635047219dc5ff8bfb0c3a1d1c2e888e711ee21f42988cca81ef03dc02c805b019e25b442e40f986d20d8c76640cf80b618d43268239004602ac2c085751c4220dc06787cd048e2fa4078c42b10a103a61a2832680b702ac11f805a819f18d448e894e814f020c40682f110e5020e17d82ef101d016e047802300b61d1c192849b09421c3202dc02300a20f1401286350c9a08e412a801700b202ac11d824b0946043c4f883cd06d2) (ReplayFast.packedGroup 6 0x4746968b81010e025c00484c9021e1054034805500ea37442d4845f1d11010e1f880b904022fbc08e8b810012025c0878415018a010c50a40b987e203fa044c3f10cfa00d45fd80e7040e33341e18bb3017214340448bef023e3b5a044c2070096022205cc3f1040e02e4056c009019a043c056806d02e6050a05cc3f1040e0f0c5c08e1b15e2015c1038ccd17662fec1f8867d043602e404384c902e60fb45f780d71dad039e1f88a8d0b422cf40218931012e002408784150762266c75e855b08f201d40734043951a168402180970012043c036841507620e4c23e848b08f201d41be812f0dee08dc1a3404397023c1459e403586b62a342d08675040a343406880431ac60f7c59e8bb3022e00d40434143882a1f140618381024630ec12985711d79040608085cf028504062e783f10202081c1e1867d040e2722080c5cf02022c5c0a2820100ee2cd20a2c3f1078619f44e440d1812a0fc4068867502fa08341eb812b00ea16ca096c41500da19f41fd850f0259050e33e83fb0a1e00340368415084604b63b0812d0a761d5c1088553191613fc1cc411787e219d46b08175025601d2080c5cf022e040209fc2050072108c715876302b61d0c09f41018b9e19f41f8850f07f6108c3b18d4b1a7604045f541418436048208bc3fb0a1e045a09fcd610e6607ba097c5890b1e156c320805d0bfe19a408a412d8b9e1d62080c20101ff0f0c4e440e79b7e01741be83dd0b52117c2704077843601dc6b3403f84d6058c69d86d50dd21b4437a8c570db21c1c01f80e301fe0404073836d035e05040cd86c082431d64211411f84fe37d416083f6823b086c6b387ab0b8d02e6205818309fa1e1405c41199ba2370208bcd69084503f61fb80fd022e1ab434d8a1a822f03f41fb8a090d262812045c545011504161d88103020903de07b8c950132015208ac3cb097902964f68ed48087010c052411187620442035c29900d502960bd80a482230b9c272401b8752006a035c2a300d5043e0068c0c8217247c4908689124504266758c06820b01c471a82a8820718e474540fd87ee3244509869513fd02fe23b84b508ca02fc34e8a0c80e701cc28585b281f703e4147833d19660cc207cc32f065a0b0465940f78cb60b92078c913122a0bbc48b4005829e001405c40c3835a030a074c52706e5039632084ae81af0fc414386270cde13a2068c20d12a9033e1f885b1072a1382065c3f11a6503260b08bfc818b1a042f484c700a902f60098e2e81772774561409387060032047c1691599014620b85130986349c1f88055006f0fc40288036811b035475b407f9cca138201dc03b01c901de3d58d7080a319bc2f04037811a3742014c675041a11240be802b0879003601b800d167600a45778051180636cc1de8d5b0f66303c5f685270439014601b800d167600a457780471e0a2dfa026c15f010d00de0268ca9009a0344026805100522ba401b80a10db21e7c03b85db0a4e3c342ce407793ba2bd200bc017042901d600b827480e7005c0db405d802e372202dc0170c9d015600b83e080a300a40068abb19520136014804d00a2032c57680cb008e10445be4051801a013420c8cd500522aec023805d162d0136014804d00a22bb40d28c0880a30154026800d00522aec0d28b40809b00a40268aed00b62faa026c00d005201341ce809300a1016e023805b16f901561ce80930052014674884de809b2aec59a804700b62c5a018c37f0ebd003603b8031005201440068ca915dd00360268e29010e0fcc3c18c8519520fe41ae8acb15ae2ba402f800c80a301dc6d683f30f063214018802900a22bbc6018b7f17f22ec45f680411296386c1ad83ff010e303c039800d0736015463240519b5a0fcc3c18c8506ba0fe403f894b1c36021c047805100be01d45d7800d17d501465be8b79073a0142047cb8500b62fca03fcacb00b62ba203dcbaf180e038c38d8db480ef00a406a8aef00622b2c03b838900ba36bc57a407780520354577803115962bb41ce8da30436017436f8af50e2e17546c780bd15d101d61ce805d9b461e844f1405b80be099a018c0290832016a017c3c701e500a6018802f00fe063403f8029005e0e8405d8353167101465bd807316f900c60178029006201fc02e83f907420d7403a83530b9a278c03b89eb12b60c1c3b187610eca06a40ee81df0c5e315c3a686cd1ce601ec08c808f1c8638dc6cb80510d66087c21f814309f2191c0a4408f9c262df2017c02f00fe023c0628b40811f00bc014803100fe0fe41d08075019234a474b86d1089e277404740c980ba099c58b40c5883200246d38b84811f035c58b402f9c2600a403f802f011d02be2878c1c813700c43b187610eca1d0c366837106de01f40d4845a811f10640048b850742026c04740a982be052a053cac9170500be1038ccd0baa00a403f805d00ea099c017409b806201741fc83a106ba1d843b28c570e9a01443668c5f1c6e31c4739807d03a20cec08e862f03be0a2c3be86e7087e13e4238402f87422df467e805d0062069c1d087630eca05c43a186cd09de0dc403e8b870356351a014c02901a200ba047c92f183900be017807f14d629bc59a807503422de2017ce130053026c0148c090192026c0178b39011e25f403f402981362fac53e807f0052173c605402983da)))) (q (q (ReplayFast.packedGroup 6 0x214048804b07da25dc0ad808701c60e3400d8c1881230044010807f199a021402b83a306b6006c5f98c19013602bc750408580362eda041c3f3099205cc4bb801302aa38bc0c084e70a1a14ca040cb850bd62dea03fc02100e30444006402180220e8c0038b170042004400d8b410093175420c836b006f00d45a1402180220e8c0038021083216840248b21012600dc58e40498832024c010801100660e8c2d08071009200de1f8841309860ec401b845503690126521804880e328e451a8261010a24bc5b140498056144c0988da908f60ec41a5818100e21b7432184b0804300440c2803307460ff42e6809306a6278c03f87630eca149c68086cd00362c7458c802103fa29646d4402196363be4591401b8b9a0ff41d189e30ece1ea4771876118ae0d4c02b80e700421da4721808319e9005e1a387c503260a4c08240159b520032008c01100362bb2008c00d01be10642d0801b002a00445658097082a27b4040401195762b2c20a83a7136a003c06e87a30a4e11741ea80111af60fac1bd801702b62bd42e68d1915ad005620c85a100360ffc02480bb0752279c08f854313b207c42ea845908ce003c00a810301ba0452024c01b082204a4560821b0b9a279c55e8d670e2e1e946b88ac4805b364c05a401b801a00b400d8043819a36b420a8137008500b6006801b0832168406f802d07e6012402c84191812302c03dc5d500690126024811116fa015c6048087175e01ec0af8bf700a7175404c402d81be2df402983f302e60fb402b802c80b305cc264806907e6104c23d851308aa37a469385210235014e1ff8111021233d462b8761015624e2024c04902f211ac1f68117172900b61338bea803b02b434586911395006e20c85a100360074006841500da024c0758097005a17541d88ebd08f211f403a8119025e07cc02c402d9672389460483fd005a173453d8a77180e266c050855300a6348c27886d90c12002c1b0835f0f521aec04881fb1bd6171432586668123348c3328c0a803b006c00e40378a26349c01b402b8a2625ba00ecb7d08222ce200dc00d003a10642d0802b003502064da83a70f4611741ea854d0a7d006e1f589ed082a025c1d4801b01720b6475e8e690ab60204016859500b6038422e815b09c2143460e83fd0b9e38aa040c09713da02e45a0402b87d627b420a8097083216841d4801b1d7a00ac22e847906f6016c00b84e102b614341248d36805727940154059846e35da00ec01d0166024402c80930101016602c80d1012302446d3809300ae2d842a78267169102461f58091005a028436c879f08ba1ada048c09300ae173410d82671c8602445a440b38252007600e800c80b301642ed408193ba2e6200ec4190b420074064802a80b3149c029c2191a5100ae3d185270242020200ec3fd003a172402983eb016611744da83a70f460944009800f00560f5402c80570a7a151c09c80dd03ae031c0ad8c59020e306206ec63901f102ce6868d6107ae153407a89b5074e0f541c88dd080a700741fe89dd04a2014c02cc5cf1741014e5ff89b500a635ec09586d118ae004c2e4841900ae098c059821103020374214820f00b2093c12686ed05920cf41ab412b9a6e34ec0b18bc2823336941c8837c81eb04ac22b401d87fa04cc07a83eb08ba35ec4da83a70f46004c00783d5023204e409f850d003a050a09cc4c902ea30b40aa8e3d0686065c153812303ae147c1cb413387fa10644ee8bff07d604641d481331af6083c6948d4b0ec6108c286845d136a1e8c00e801307aa35d42a3801b050e34c4270865302fe056406e849d0dae03c208ccb2100ae099c4f38b4e822b19a408c41038a8627641d48139022a0e4422b40c789d2031c0818d56828735d400d866d09c104fe0168e2b084605743b08c5717522f3c4ba8b7282570ddc1c84121967e143c5a1411f875e2c0207bc2e50cb203da08ec26717e504061ae803a80870404021411784c2308a080c41500da11f423d80c2800b12ec0c1800481ff143c09040fb87fe0fec58f40f98c6e0e5a075c9ed1561033e0ba84c9019d039e01987c281af021c0ad8eaa81a3024c58e40cf9956134469e816c819334a436c879f029a1e8a062c6370c66161205cc01b13b2105422340ad8df6271a01fc9dd006b00d401f8c128133081c66686751a1a3584104817d01f203ec21d403f807e081c6668e1b07e2168401a8c07152200345798bb507fa173c1ad80d100660e8c0568b8300ae257c03f84211d0e026c0ed8527088a2fc408982db1b8a0df201fc035007e304a03fc03300fd00fe01f85a1006a2cfc6038a9100720ff42e780b917fa02640ad8163176a03ac7788527179a0e8c6f68af28133173c1fe8039001a2a4426480991cde38ac6a5850d0ec624bc034839b07462bcc0fa812f00ea33a41eb8669019d02e62d08205017100fe2d08035007d01fe1d18bcc807f2cfc6038a91001a021c1fe85cf018a143403f8bfd02c239bc6a58763125e0e8c579804703ea06945c18e5517e200fc5da407f87e219d41028d0d079e01fa062c039027e032471540b987e219d4065817512aa16cc09586231ba102264a4831880870ec475e4035820230141f8867d011200d40218e1b040e2bc40568b8100ae1b8a021c67d011200d45fd83f1080e2a342d08b3d0086143405c820117de) (q (ReplayFast.packedGroup 6 0x3459a40af8956076c22280e90b1100365f983bf001902b60e685090157133432a8054815335bc043406f85260a7c037810481370efc04d40a7827a007a050c05b12b1027e2078f14813b172c6b8409b87ce367c2e985451ae50026004810e8133011405480608127320409a840c81230e7c202803319ea33e436486e10a4e076c3a880910b11000e06780031b8502462a9828c805b075c6f7400385a6397400c40018816086c7388003000200b2039c1ed0baa15140e083ab07921e6c089807319a60892047c13d169901ae148806a8117060465581068113041c03040858f3e3652040c0d91b59004602b8010801b0364103800d07d100ee02084cf01aa06c400f894b190a01ec043803b008901fe0088086800b00140de407b800a2fea03cc005167901c60028b3280cf00145464063800a3052030c005182501660028c2e80a7001461a4051800a3012022c0051765010e0028c16807f00145f24039800a2c2a01bc005184900c60028c38805f00145784029800a3082012c005184d008e0028afc803f00145f7401b800a2efa00cc005169500560028b58802700145c040118816086c16b8ed30169003e20984c300a900362eb8935018210d2002c005008e106400684ed0026175401f800f170d0036002800d00ce003c00a8b82801f0034002800f008a004c0f582010a8a17544b28c6d0115003e0078f05001e0ffc00883af17d5003e00780050026386c20c8011006d004e002804700262e1400683ff1c5a306410d8c1d0b9e03fa009c0050026006c0068039008e006471683fd0b9a02846a58763014e108a00dc005008e00445be80198822004e009800501aa01041dc800c8027003c002804701f62cfc58b85cd024205045a1400f801e0032008cca90009003e7168004800f01e448140058022001400382030832168400d80930046082448c817d199a004c0078019193238f40c082df05c2007c24e819716260a9c091802901de010c0124029959e01a4021401f80460014003820902fa00641018919002632640c080930832168400d801f00b2009605b8afa803f04445674019804a006c00f835b010e2bcc25d801900c100960388006804700140038021819a36b2003c0070019007e0068007000a1124106800f003e032c13484810cea1f2c2ea8d630ac9007e0038053000900662878af6800f001400d8011083216840038abb003210445654019803200e41ad8af515e6018c1cd82d90aa613c200cc36b0832008c20c836b0032008403f8305003d006620a89ed012e19d4102801907363af423c80750f95006657983fb013e1d8c7488420800f001400d80111c4a2aec098802b0696104c003839b036a0a240ba80ed0032388c0a9402187fe0fec569401f80f60202002c01b00220dac049800500420fcc0b983ed005e2c1c57d8025003e2b6c5878531005100be01083f3000a05cc1f6801b00220dac017808f15f2007c10d8bff1b1e17342988d86805f00c41f9817307da0dac012801f00a100a6014802f0e0e197c3a48ec91d45020e63e8d6680a32b2c5748ad715ea359c4fa8028803f0fcc0b983ed0992081c00f81551c5e38f41a182e501ee179c2fa8e1d0e6a358a021c3b1072e156c66f80e50bfd00c60668415026d00a629880f28043003400d801100420dac20c8abb15d600a457a807b15ed00a601c85cd1d76348a010c0050036004455d802101090016008801b00860014018800c800b2bac04380291596001457940318222010a014c0cd190a0fcc1e08169012600a40188ae3161a2bec1108ada8063033464283f3078205a420a806d0f8a030c1718293024609fc75e839b0062081c1c080f08087010c049801b0022014455f8f05159d014600d801106b60144008801b00862aec0418006810b3c1456540438022006c014804280a32aec575808715e60ff4643404395762bac0438af300a2010a041c39b036901860308af481030ebc581407f80f62b52002c2d7000900c60188ae706a62b82018c07f06a60ff457f8ad905ae12ec0af803080ff2c54580822115b9001625d83fb04361d7c37286ff0009010e1fd804280a30584043404389760b5c01840238baa00d4562401b8036010c011404987e613240b98e29017a139a021c0430019008e00d80110832168403f800d00a2012420a89ed07e2106404b836b06b6175401a8c1b00462ee40418087099201a44cd83b100aa01d42ad81270b2637443e5812f19be19bc044402398360d6c2308023010e39ec3688dde8093014402440378baa00da028c09700a101fe00d801100fe0204006408387f612ec6dd85be810302041d18c19013a0fec210812d183902060c283a3167e278c2e6812d168501fe00d8029801a01b400a4021831604c200dc01100fe006c010841906d6175401a8b868043006c03f802100220e8c014820303fe0202014c3f306b62e0c1fd8029009608241f6897701ae2dea014cb8507462de463b87450eca2e6a00dc07f0042004400d8207199a10641f9836b0052012c1f6897702b6021c04180e3071a01ec60d4083810e015c1ad8d6f176900a61038ccd074602140488083005209a43a2850d0eca3a82048c3ff0746024401480990e8a0e1a048c08704c22fc40548be8810b09845d5401b80ae0084008808503fe006c08e40858022008403f83f3199a) (ReplayFast.packedGroup 5 0x341f28011001e14643c584b908ba0edc00980011d36149c0c485470a7a007c6ab8d3b09c2021436c40158032003400a852d00010056017800d0a320054039829b003500be789800c8057379403d402980b631d200dc02f0052317400d4029805e034c00d402580ea175437b402387e62d5a000c001162d007e0008b8480370004565401980022df200ac00116fd004e0008b7880230004523400f80022912006c0010025000e06987a680030004296800d00060182006c00107e6025400685970a26130c007840f00aa020406c8015085d003e0008011009607fc4bb820900f6003c02f807e802300340158011003e000429885130986014c00c80830f32167a008c02b0022003c2618513000233cc0068031003600940118029007a00641cf859a8063385c007402b9c260002008c00f00be0d7401d8000801f0004007852d0062003c000852d1c2601642618513001a0064000800d12fe00dc025820903fe133c4bb807b0072004401f401987e6197c33284e702fa01ea00ac015090602846ff4015815a0152007c51300020fcc04a841308f600ac00780ab0399000600080790006000404f80151e262d7a00ac05f0006000404f801516b61e2c0474015813e14640018001077e176403280331581000e01a800100ee000c0208e310029000e1ad804d00ae35bc0018077009a00d4000827b0116176478983bf01222cc2001c077009a00d4276800d000202c4038846101160eec206816f1956024c36f81350246013c38b8743021a006400185f308c631da03bc0350d7a00d403b8df300a101de01a846102d6013402b835b0151013603b8035009a321406a802e80ef013435e8034809b026c0008abb1a2e00d601a80418a5a01f201ac09900fa0fcc01a8077008201ec02681730119010602081b080ef00bc02b800d013201f41f980350086172c044807b009a05cc1f68077003d022610480a6809b0d6c20484ed0112021c0268d9a813301f4709805080fb026c5e4800d000202cc2e5867d1e263a3c3714035800200d4592407381b61e9a01ac52d00890036006852d006a00045a04035801a175c4f480011676003428c85d700ca0efc4ee800115762ce4019c0331b45003604d800d00c600d40b9808702fa01ec70d802f00ae081c66680450132109c080810e806b081c2d0804300ce025466d85d5006a144c69a8db91b490036006807d00c601cc04dc00100f101ce6ed820b012a02c4666807280fb00343a9809a80671b843a8805f080a0e7c1c589ad0aa611b401986df0dc21d0c3668de100fa0494057409b8002026c5a040b380022d0a04dc5190402026a006c01f0002))) (q (q (ReplayFast.packedGroup 4 0x54082864300ce01bc0028e250d0e3af42ad8007002608cc1658229001e0e3c0068231021500360068018802700041d880030b4201a44cd855d00da105400a81050c86019c03780071c4a1a1c2ad8013001e008600680bf01fa006626c802880270034000800307621684034899b0aba01b420a8015020a190c033806f004a08447128687121e08b411a87a3004601440308079000e09e439b8dc3008a00ac36c87a9013a018a003c003008500160068001000616844cd855d00da105400a81050c86019c03781e71c4a1a1c1d88ebd0ab601a4023801b088a1174230848119be121c22f801300ba01e400c801f004208b411a8027000a001c26e82790085008600680010006105403483b11336157400a85a100de01b4082844508ba118475e848708be120400980670ab6017400c801f19be393c11f8021004f05d4170866d065900860068001000616844cd841500ce0ec475e806908ba118422f84810026156c02e804500a201e403d802b0db21e7c0218ef900c5007e0008233048e393a00cc001008a014403c864300ce16840f380470036003c3d88527004e1d2c36d80a30055005600080030b420a3c11180a48027000406680210091004600080691afe266a007c0c51bf9001e48580071209000e28c80030001003604b8001802a) (ReplayFast.packedGroup 3 0x16840368016800f001c006c0090001001e7128000800b00040018009000e00040088e4f000a000c2d0899b0aba01b420a8015020a190c712868700de0ec475e855b00d2019c009800f00420b2c11d838f001a00744e689cf0d3a2722009c0010022393c06680030baa243c03c87a300a2004c32f8ddf0db21e7c2cf80628027000400180111c9e08fc00f85a1133615740368415002a04143218e250d0e09e2008c001000a000c2d0899b0aba01b420a8015020a190c033806f03ce389434383b11d7a156c0348013005a075c1aa8007091a02fc168822d04ee009c008401380020ec400185a100d2266c2ae806d082a)) (q (ReplayFast.packedGroup 1 0xc023801b1a521b6436886bb0b4e043c2038ec50276002c02881f70422322c0c087ad1af60112003c0011e2201e400080cd001a0014003841500d6) (ReplayFast.packedGroup 0 0x8003000a01847128008800b00040038005010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23942 : (runProg 6 (evenMask 217) (s23942,get4 s23942 0) p23942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h55 h80 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1134 88),Z5735,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1969 37),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2946⟩,⟨⟨(R Z167 u8 8),Z4464,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1355,(R (R Z6314 u16 16) u80 80),Z1355,Z1355⟩,(R u108 Z2250 108),(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z484,Z4732,Z484,Z484⟩,⟨Z1519,Z6803,Z1519,Z1519⟩,Z2414,Z3456⟩,⟨⟨Z724,Z5172,Z724,Z724⟩,⟨Z1763,(R (R Z7074 u16 16) u80 80),Z1763,Z1763⟩,(R u116 Z2692 116),Z3750⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4188,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1180 88),Z5954,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7523,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4536,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u108 Z2266 108),Z3277⟩,⟨⟨(R u91 Z548 91),(R (R Z4811 u8 8) u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1544,Z6898,Z1544,Z1544⟩,(R u121 Z2525 121),Z3568⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5436 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1825,(R Z7171 u128 128),Z1825,Z1825⟩,(R (R (R Z2778 u22 22) u38 38) u53 53),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1244 88),Z6090,(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u57 Z2080 57),(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z347,Z4600,Z347,Z347⟩,⟨(R u91 Z1421 91),Z6726,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2299 u46 46),Z3335⟩,⟨⟨Z628,Z4980,Z628,Z628⟩,⟨(R u91 Z1586 91),(R (R Z6943 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2578 116),Z3632⟩,⟨⟨Z931,(R Z5491 u22 22),Z931,Z931⟩,⟨(R u108 Z1862 108),Z7210,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u55 Z2815 55),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4364 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6234 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u110 (R u108 Z2156 108) 110),Z3160⟩,⟨⟨(R u1 Z408 1),Z4668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1483,Z6765,Z1483,Z1483⟩,(R u110 Z2376 110),Z3385⟩,⟨⟨Z679,Z5117,Z679,Z679⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7006,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u116 Z2674 116),Z3689⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z5605,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1904 101),Z7310,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2928 57),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,Z5749,Z1138,Z1138⟩,⟨(R u37 Z1973 37),(R (R Z7450 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z188,Z4480,Z188,Z188⟩,⟨(R u27 Z1365 27),(R (R Z6318 u16 16) u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2254 108),Z3265⟩,⟨⟨Z506,(R Z4755 u8 8),Z506,Z506⟩,⟨Z1527,Z6839,Z1527,Z1527⟩,Z2429,Z3496⟩,⟨⟨Z764,Z5187,Z764,Z764⟩,⟨Z1787,Z7086,Z1787,Z1787⟩,(R u116 Z2696 116),Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1229 88),(R (R Z6041 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2055,Z7688,Z2055,Z2055⟩,Z2998⟩,⟨⟨Z295,Z4552,Z295,Z295⟩,⟨(R u91 Z1393 91),Z6372,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2270 108),Z3281⟩,⟨⟨Z579,(R Z4843 u8 8),Z579,Z579⟩,⟨Z1548,Z6907,Z1548,Z1548⟩,Z2547,Z3574⟩,⟨⟨Z887,(R Z5441 u22 22),Z887,Z887⟩,⟨(R u116 Z1847 116),Z7185,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2788,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4304,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1248 88),Z6116,(R u88 Z1248 88),(R u88 Z1248 88)⟩,Z2137,(R u57 Z3112 57)⟩,⟨⟨Z352,Z4616,Z352,Z352⟩,⟨(R u91 Z1425 91),Z6732,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u110 (R u101 Z2311 101) 110),Z3351⟩,⟨⟨(R Z639 u5 5),Z5039,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1597 91),Z6950,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2582 116),Z3639⟩,⟨⟨Z935,(R Z5505 u22 22),Z935,Z935⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z7245,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,Z2859,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4396,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z6254,Z1321,Z1321⟩,(R u110 Z2161 110),(R u110 Z3192 110)⟩,⟨⟨Z429,Z4684,Z429,Z429⟩,⟨(R Z1498 u85 85),(R (R Z6779 u16 16) u80 80),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u110 Z2380 110),Z3415⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z5123,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7015 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2678 116),Z3696⟩,⟨⟨(R u88 Z1026 88),Z5637,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1935 101),(R (R Z7400 u16 16) u80 80),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2932 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,Z5788,Z1148,Z1148⟩,⟨(R u101 Z1988 101),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z192,Z4504,Z192,Z192⟩,⟨(R u91 Z1380 91),(R (R Z6332 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2258 108),Z3269⟩,⟨⟨Z510,(R Z4795 u8 8),Z510,Z510⟩,⟨Z1535,(R Z6855 u128 128),Z1535,Z1535⟩,(R (R (R Z2458 u16 16) u44 44) u46 46),Z3512⟩,⟨⟨(R Z772 u80 80),(R Z5320 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1812,Z7119,Z1812,Z1812⟩,(R u101 Z2732 101),Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1235 88),Z6046,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2060,Z7738,Z2060,Z2060⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z300,Z4568,Z300,Z300⟩,⟨(R u27 Z1397 27),Z6536,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u108 Z2274 108),Z3285⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4866 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1552,Z6923,Z1552,Z1552⟩,Z2560,Z3595⟩,⟨⟨(R Z906 u22 22),(R Z5451 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7193 u16 16) u80 80),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2800,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4324 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1252 88),(R Z6167 u128 128),(R u88 Z1252 88),(R u88 Z1252 88)⟩,(R Z2141 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z386,Z4636,Z386,Z386⟩,⟨Z1446,Z6740,Z1446,Z1446⟩,(R u101 Z2320 101),Z3372⟩,⟨⟨Z647,(R Z5090 u22 22),Z647,Z647⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6958 u128 128),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,Z2592,Z3645⟩,⟨⟨(R u27 Z954 27),Z5535,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1892 101),(R (R Z7293 u16 16) u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2873,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4416,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R (R Z6296 u16 16) u80 80),Z1330,Z1330⟩,(R Z2193 u44 44),Z3202⟩,⟨⟨Z459,Z4700,Z459,Z459⟩,⟨Z1503,(R (R Z6785 u16 16) u80 80),Z1503,Z1503⟩,Z2385,Z3434⟩,⟨⟨Z705,Z5139,Z705,Z705⟩,⟨(R Z1735 u38 38),Z7045,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2683 116),Z3713⟩,⟨⟨(R u88 Z1032 88),Z5659,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z7406 u16 16) u80 80),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z2936 121),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5869,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2011,(R (R Z7480 u16 16) u80 80),Z2011,Z2011⟩,(R u121 Z2975 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4520,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1384 91),(R (R Z6340 u16 16) u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2262 108),Z3273⟩,⟨⟨(R u27 Z522 27),(R (R Z4803 u8 8) u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1540,Z6887,Z1540,Z1540⟩,(R u110 (R u108 Z2472 108) 110),Z3521⟩,⟨⟨Z830,(R Z5424 u22 22),Z830,Z830⟩,⟨Z1817,Z7142,Z1817,Z1817⟩,Z2764,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4264,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1240 88),Z6067,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u57 Z2067 57),(R Z7775 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z326 u5 5),Z4584,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1401 27),Z6590,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 Z2290 37),Z3322⟩,⟨⟨(R u108 Z606 108),Z4912,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1565 27),(R (R Z6936 u16 16) u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2567 u52 52),Z3614⟩,⟨⟨Z920,(R Z5462 u22 22),Z920,Z920⟩,⟨(R u116 Z1856 116),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2804,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4344 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6190,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u110 Z2148 110),(R u121 Z3149 121)⟩,⟨⟨(R u88 Z395 88),Z4652,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u21 Z1456 21),Z6750,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u110 Z2369 110),Z3378⟩,⟨⟨Z670,(R Z5095 u22 22),Z670,Z670⟩,⟨Z1659,Z6993,Z1659,Z1659⟩,(R Z2618 u52 52),Z3663⟩,⟨⟨Z985,Z5587,Z985,Z985⟩,⟨(R u101 Z1898 101),(R (R Z7299 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u116 (R u88 Z2904 88) 116),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z161,Z4444,Z161,Z161⟩,⟨Z1350,(R (R Z6310 u16 16) u80 80),Z1350,Z1350⟩,(R u108 Z2198 108),Z3211⟩,⟨⟨Z472,Z4716,Z472,Z472⟩,⟨Z1510,Z6795,Z1510,Z1510⟩,Z2395,Z3445⟩,⟨⟨(R u110 Z715 110),Z5150,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1758,(R (R Z7068 u16 16) u80 80),Z1758,Z1758⟩,(R u116 Z2687 116),Z3719⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5718,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1959 37),(R (R Z7435 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2941 121),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1135 88),Z5737,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z7444 u16 16) u80 80),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u57 Z2947 57)⟩,⟨⟨Z178,Z4468,Z178,Z178⟩,⟨Z1356,(R (R Z6315 u16 16) u80 80),Z1356,Z1356⟩,(R u108 Z2251 108),(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z497,(R Z4733 u8 8),Z497,Z497⟩,⟨(R Z1524 u22 22),(R Z6805 u128 128),(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2417,Z3462⟩,⟨⟨Z739,Z5175,Z739,Z739⟩,⟨Z1765,(R (R Z7077 u16 16) u80 80),Z1765,Z1765⟩,(R u116 Z2693 116),Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1182 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7528,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4540,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),Z6362,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2267 108),Z3278⟩,⟨⟨(R u91 Z557 91),(R (R Z4812 u8 8) u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1545,(R Z6900 u128 128),Z1545,Z1545⟩,(R u121 Z2529 121),Z3569⟩,⟨⟨(R u65 Z859 65),(R Z5437 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1831,(R (R Z7173 u16 16) u80 80),Z1831,Z1831⟩,(R (R Z2779 u22 22) u38 38),Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4288,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1245 88),Z6092,(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2112,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z348,Z4604,Z348,Z348⟩,⟨(R u91 Z1422 91),Z6728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u110 (R u101 Z2304 101) 110),Z3337⟩,⟨⟨Z631,Z5003,Z631,Z631⟩,⟨(R u91 Z1591 91),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2579 116),Z3633⟩,⟨⟨Z932,(R Z5493 u22 22),Z932,Z932⟩,⟨(R u116 Z1863 116),Z7212,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u55 Z2824 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4368 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6235 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2157 108),Z3169⟩,⟨⟨(R u1 Z411 1),Z4672,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1494 u85 85),Z6770,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u110 Z2377 110),Z3388⟩,⟨⟨Z688,Z5118,Z688,Z688⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7008 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2675 116),Z3690⟩,⟨⟨(R Z1013 u52 52),Z5607,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1932 101),Z7343,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2929 57),(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4120,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1140,Z5750,Z1140,Z1140⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u57 Z2952 57)⟩,⟨⟨Z189,Z4488,Z189,Z189⟩,⟨(R u27 Z1377 27),(R (R Z6319 u16 16) u80 80),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2255 108),Z3266⟩,⟨⟨Z507,(R Z4758 u8 8),Z507,Z507⟩,⟨Z1530,Z6848,Z1530,Z1530⟩,Z2430,Z3508⟩,⟨⟨Z765,Z5236,Z765,Z765⟩,⟨Z1788,Z7087,Z1788,Z1788⟩,(R u116 Z2697 116),Z3763⟩⟩,⟨⟨⟨Z35,Z4228,Z35,Z35⟩,⟨(R u88 Z1230 88),(R (R Z6042 u16 16) u80 80),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2057,Z7694,Z2057,Z2057⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z296,Z4556,Z296,Z296⟩,⟨Z1394,Z6390,Z1394,Z1394⟩,(R u108 Z2271 108),Z3282⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4855 u8 8),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1549,Z6909,Z1549,Z1549⟩,Z2548,Z3578⟩,⟨⟨Z898,(R Z5442 u22 22),Z898,Z898⟩,⟨(R u108 Z1849 108),(R (R Z7188 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2790,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4308,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1249 88),Z6134,(R u88 Z1249 88),(R u88 Z1249 88)⟩,(R (R Z2138 u44 44) u46 46),(R u57 Z3118 57)⟩,⟨⟨Z380,Z4620,Z380,Z380⟩,⟨(R u91 Z1426 91),(R (R Z6733 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2313 101),Z3352⟩,⟨⟨(R Z640 u5 5),Z5080,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1598 91),Z6951,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2583 116),Z3641⟩,⟨⟨Z936,(R Z5506 u22 22),Z936,Z936⟩,⟨(R u101 Z1889 101),Z7248,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u55 Z2861 55),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4404,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,(R (R Z6293 u16 16) u80 80),Z1324,Z1324⟩,(R u110 Z2162 110),Z3193⟩,⟨⟨(R u65 Z437 65),Z4688,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u85 85),(R (R Z6782 u16 16) u80 80),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u110 Z2381 110),Z3417⟩,⟨⟨Z702,Z5124,Z702,Z702⟩,⟨Z1712,(R Z7035 u128 128),Z1712,Z1712⟩,(R u116 Z2679 116),Z3707⟩,⟨⟨(R u88 Z1027 88),Z5647,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z7401 u16 16) u80 80),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2933 121),(R Z4036 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1160 21),Z5847,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1995 101),(R (R Z7463 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z193,Z4508,Z193,Z193⟩,⟨(R u91 Z1381 91),(R (R Z6337 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2259 108),Z3270⟩,⟨⟨Z511,(R (R Z4800 u8 8) u22 22),Z511,Z511⟩,⟨Z1536,(R Z6862 u128 128),Z1536,Z1536⟩,(R u110 (R u108 Z2462 108) 110),Z3515⟩,⟨⟨(R Z773 u80 80),Z5366,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1813,Z7125,Z1813,Z1813⟩,(R u101 Z2734 101),Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1236 88),Z6048,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2061,Z7745,Z2061,Z2061⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4572,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z6538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2275 108),Z3317⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4867 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1554 27),Z6924,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2561,Z3602⟩,⟨⟨(R Z908 u22 22),(R Z5452 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u108 Z1853 108),(R (R Z7194 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2801,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4328 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1253 88),(R (R Z6174 u16 16) u80 80),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R (R Z2143 u44 44) u46 46),(R u121 Z3138 121)⟩,⟨⟨(R u88 Z389 88),Z4640,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1447,Z6743,Z1447,Z1447⟩,(R u101 Z2322 101),Z3373⟩,⟨⟨Z665,(R Z5091 u22 22),Z665,Z665⟩,⟨(R u88 Z1634 88),Z6982,(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2594,Z3651⟩,⟨⟨(R u91 Z971 91),Z5546,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R (R Z7296 u16 16) u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u116 Z2897 116),(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z139,Z4424,Z139,Z139⟩,⟨Z1331,(R (R Z6306 u16 16) u80 80),Z1331,Z1331⟩,(R Z2194 u44 44),(R u110 Z3203 110)⟩,⟨⟨Z463,Z4704,Z463,Z463⟩,⟨Z1504,(R (R Z6788 u16 16) u80 80),Z1504,Z1504⟩,Z2388,Z3436⟩,⟨⟨(R u110 Z706 110),Z5140,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1736,Z7050,Z1736,Z1736⟩,(R u116 Z2684 116),Z3715⟩,⟨⟨(R u116 (R u88 Z1033 88) 116),Z5660,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z7408 u16 16) u80 80),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u121 Z2938 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4176,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5870,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2028,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2028,Z2028⟩,(R u121 Z2976 121)⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u91 Z1385 91),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u108 Z2263 108),Z3274⟩,⟨⟨(R u27 Z524 27),(R (R Z4806 u8 8) u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1541,Z6890,Z1541,Z1541⟩,(R u57 Z2490 57),Z3524⟩,⟨⟨(R u1 Z833 1),(R Z5431 u22 22),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1818,Z7149,Z1818,Z1818⟩,(R (R Z2774 u38 38) u53 53),Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4272,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1241 88),Z6069,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u57 Z2070 57),Z3052⟩,⟨⟨Z334,Z4588,Z334,Z334⟩,⟨(R u27 Z1402 27),(R (R Z6716 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u37 Z2291 37),Z3326⟩,⟨⟨(R u108 Z611 108),Z4915,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1570 27),(R (R Z6937 u16 16) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2568 116),Z3615⟩,⟨⟨Z927,(R Z5463 u22 22),Z927,Z927⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7204,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2805,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4348 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6191,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u110 Z2150 110),(R u121 Z3150 121)⟩,⟨⟨(R u88 Z398 88),Z4656,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u21 Z1461 21),Z6755,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u110 Z2371 110),Z3380⟩,⟨⟨Z671,(R Z5099 u22 22),Z671,Z671⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6996,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2623 116),Z3666⟩,⟨⟨Z989,Z5594,Z989,Z989⟩,⟨(R u101 Z1899 101),(R (R Z7302 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2917 57),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4448,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1351,(R (R Z6311 u16 16) u80 80),Z1351,Z1351⟩,(R u108 Z2201 108),(R u55 Z3213 55)⟩,⟨⟨Z475,Z4720,Z475,Z475⟩,⟨Z1512,Z6797,Z1512,Z1512⟩,Z2401,Z3446⟩,⟨⟨(R u110 Z716 110),Z5158,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1759,(R (R Z7071 u16 16) u80 80),Z1759,Z1759⟩,(R u116 Z2688 116),Z3721⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5725,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1960 37),(R (R Z7436 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2943 121),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4108,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1136 88),Z5747,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1971 37),(R (R Z7445 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z184,Z4472,Z184,Z184⟩,⟨Z1357,(R (R Z6316 u16 16) u80 80),Z1357,Z1357⟩,(R u108 Z2252 108),(R Z3260 u128 128)⟩,⟨⟨Z501,(R Z4752 u8 8),Z501,Z501⟩,⟨(R Z1525 u22 22),Z6829,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2418,Z3491⟩,⟨⟨(R Z749 u16 16),Z5179,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1773,(R (R Z7079 u16 16) u80 80),Z1773,Z1773⟩,(R u116 Z2694 116),Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5993,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7531,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z284,Z4544,Z284,Z284⟩,⟨(R u91 Z1391 91),Z6364,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2268 108),Z3279⟩,⟨⟨Z565,(R Z4816 u8 8),Z565,Z565⟩,⟨Z1546,(R (R Z6902 u16 16) u80 80),Z1546,Z1546⟩,Z2537,Z3570⟩,⟨⟨(R u65 Z866 65),(R Z5439 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7178,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2781,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1246 88),(R (R Z6110 u16 16) u80 80),(R u88 Z1246 88),(R u88 Z1246 88)⟩,Z2117,Z3105⟩,⟨⟨Z349,Z4608,Z349,Z349⟩,⟨(R u91 Z1423 91),(R Z6730 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u110 (R u101 Z2307 101) 110),Z3339⟩,⟨⟨Z634,Z5005,Z634,Z634⟩,⟨(R u91 Z1592 91),Z6948,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2580 116),Z3635⟩,⟨⟨Z933,(R Z5503 u22 22),Z933,Z933⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7238,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u55 (R Z2827 u53 53) 55),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4380,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R (R Z6236 u16 16) u80 80),Z1307,Z1307⟩,(R u108 Z2158 108),Z3173⟩,⟨⟨(R u1 Z415 1),Z4676,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1495 u85 85),Z6771,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u110 Z2378 110),Z3390⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5120,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7011,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2676 116),Z3691⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5634,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z7362,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u121 Z2930 121),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4140,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1141,Z5751,Z1141,Z1141⟩,⟨(R u101 Z1985 101),(R (R Z7453 u16 16) u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z190,Z4492,Z190,Z190⟩,⟨(R u91 Z1378 91),(R (R Z6320 u16 16) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2256 108),Z3267⟩,⟨⟨Z508,(R Z4765 u8 8),Z508,Z508⟩,⟨Z1532,Z6851,Z1532,Z1532⟩,Z2435,Z3509⟩,⟨⟨Z768,Z5261,Z768,Z768⟩,⟨Z1791,(R Z7094 u128 128),Z1791,Z1791⟩,(R u116 Z2698 116),Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4232,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1231 88),(R (R Z6043 u16 16) u80 80),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2058,Z7702,Z2058,Z2058⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z297,Z4560,Z297,Z297⟩,⟨(R u27 Z1395 27),Z6493,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2272 108),Z3283⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4862 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1550,(R (R Z6917 u16 16) u80 80),Z1550,Z1550⟩,Z2551,Z3579⟩,⟨⟨(R Z904 u22 22),(R Z5443 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u116 Z1850 116),(R (R Z7191 u16 16) u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2794,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1250 88),Z6138,(R u88 Z1250 88),(R u88 Z1250 88)⟩,(R (R Z2139 u44 44) u46 46),(R u121 Z3132 121)⟩,⟨⟨(R u88 Z382 88),Z4624,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u91 Z1427 91),Z6737,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2316 101),Z3353⟩,⟨⟨(R Z643 u5 5),Z5085,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1606,Z6954,Z1606,Z1606⟩,Z2584,Z3642⟩,⟨⟨(R u27 Z941 27),(R Z5507 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),Z7254,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u55 Z2862 55),Z3891⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4408,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R (R Z6294 u16 16) u80 80),Z1327,Z1327⟩,Z2170,(R u110 Z3194 110)⟩,⟨⟨(R u65 Z443 65),Z4692,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1500,(R (R Z6783 u16 16) u80 80),Z1500,Z1500⟩,Z2382,Z3432⟩,⟨⟨Z703,Z5134,Z703,Z703⟩,⟨Z1726,(R (R Z7038 u16 16) u80 80),Z1726,Z1726⟩,(R u116 Z2680 116),Z3708⟩,⟨⟨(R u116 (R u88 Z1028 88) 116),Z5649,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u101 Z1937 101),(R (R Z7402 u16 16) u80 80),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2934 121),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5849,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1997 101),(R (R Z7465 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4512,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1382 91),(R (R Z6338 u16 16) u80 80),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2260 108),Z3271⟩,⟨⟨(R u27 Z518 27),(R (R Z4801 u8 8) u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1538,Z6875,Z1538,Z1538⟩,(R u110 Z2463 110),Z3517⟩,⟨⟨(R Z774 u80 80),Z5399,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1814,Z7134,Z1814,Z1814⟩,(R (R Z2748 u85 85) u119 119),Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4252,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1237 88),Z6065,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2062,(R Z7747 u128 128),Z2062,Z2062⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4576,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),Z6540,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2276,Z3319⟩,⟨⟨(R u108 Z595 108),Z4910,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1558 27),(R (R Z6932 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2563 u52 52),Z3603⟩,⟨⟨(R Z909 u22 22),(R Z5457 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u116 Z1854 116),(R (R Z7197 u16 16) u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2802,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4332 u22 22),Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6176 u16 16) u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u110 (R u108 Z2144 108) 110),(R u121 Z3142 121)⟩,⟨⟨(R u88 Z391 88),Z4644,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u21 Z1449 21),(R Z6747 u128 128),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u110 Z2367 110),Z3375⟩,⟨⟨Z666,(R Z5092 u22 22),Z666,Z666⟩,⟨(R u88 Z1643 88),Z6989,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u55 Z2606 55),Z3656⟩,⟨⟨(R u91 Z977 91),Z5547,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R (R Z7297 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u116 (R u88 Z2898 88) 116),(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z141,Z4428,Z141,Z141⟩,⟨Z1344,(R (R Z6307 u16 16) u80 80),Z1344,Z1344⟩,(R Z2195 u44 44),(R u110 Z3204 110)⟩,⟨⟨Z465,Z4708,Z465,Z465⟩,⟨Z1506,(R (R Z6790 u16 16) u80 80),Z1506,Z1506⟩,Z2389,Z3441⟩,⟨⟨(R u110 Z707 110),Z5142,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1737 u38 38),(R Z7052 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2685 116),Z3716⟩,⟨⟨(R u116 (R u88 Z1034 88) 116),Z5704,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u101 Z1941 101),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2939 121),(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4180,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u55 Z1167 55),Z5871,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2032 u38 38),(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),Z4528,(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨(R u91 Z1387 91),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2264 108),Z3275⟩,⟨⟨(R u27 Z531 27),(R (R Z4809 u8 8) u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1542,Z6892,Z1542,Z1542⟩,(R Z2511 u53 53),Z3525⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5432 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1819,(R Z7151 u128 128),Z1819,Z1819⟩,(R (R (R Z2776 u22 22) u38 38) u53 53),Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4276,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1242 88),Z6070,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u57 Z2074 57),(R Z3074 u52 52)⟩,⟨⟨Z335,Z4592,Z335,Z335⟩,⟨(R u27 Z1403 27),Z6717,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 Z2294 37),Z3327⟩,⟨⟨(R Z612 u80 80),Z4939,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1580 91),(R (R Z6938 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2570 116),Z3616⟩,⟨⟨Z929,(R Z5472 u22 22),Z929,Z929⟩,⟨(R u116 Z1860 116),Z7205,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u55 Z2811 55),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4356 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6194,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u110 (R u108 Z2154 108) 110),Z3155⟩,⟨⟨(R Z401 u80 80),Z4660,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1470,Z6761,Z1470,Z1470⟩,(R u110 Z2374 110),Z3382⟩,⟨⟨Z676,(R Z5100 u22 22),Z676,Z676⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7000 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2630 116),Z3668⟩,⟨⟨Z992,Z5599,Z992,Z992⟩,⟨(R u101 Z1901 101),(R (R Z7304 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2918 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4456,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1352,(R (R Z6312 u16 16) u80 80),Z1352,Z1352⟩,(R u108 Z2205 108),(R u55 Z3219 55)⟩,⟨⟨Z478,Z4724,Z478,Z478⟩,⟨Z1513,Z6798,Z1513,Z1513⟩,Z2406,Z3447⟩,⟨⟨(R u110 Z717 110),Z5165,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1760,(R (R Z7072 u16 16) u80 80),Z1760,Z1760⟩,(R u116 Z2690 116),Z3722⟩,⟨⟨(R u88 Z1132 88),Z5732,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R (R Z7439 u16 16) u80 80),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 Z2944 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4112,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1137 88),Z5748,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z7448 u16 16) u80 80),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u57 Z2950 57)⟩,⟨⟨Z185,Z4476,Z185,Z185⟩,⟨Z1358,(R (R Z6317 u16 16) u80 80),Z1358,Z1358⟩,(R u108 Z2253 108),(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z504,(R (R Z4753 u8 8) u22 22),Z504,Z504⟩,⟨(R Z1526 u22 22),Z6830,(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2427,Z3495⟩,⟨⟨Z761,Z5180,Z761,Z761⟩,⟨Z1786,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1786,Z1786⟩,(R u116 Z2695 116),Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1228 88),Z6030,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2044,(R Z7545 u128 128),Z2044,Z2044⟩,(R u121 Z2982 121)⟩,⟨⟨Z287,Z4548,Z287,Z287⟩,⟨(R u91 Z1392 91),Z6368,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2269 108),Z3280⟩,⟨⟨Z567,(R Z4828 u8 8),Z567,Z567⟩,⟨Z1547,Z6906,Z1547,Z1547⟩,Z2541,Z3572⟩,⟨⟨Z883,(R Z5440 u22 22),Z883,Z883⟩,⟨(R u108 Z1846 108),Z7180,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2784,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4300,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1247 88),(R (R Z6112 u16 16) u80 80),(R u88 Z1247 88),(R u88 Z1247 88)⟩,Z2126,(R u57 Z3111 57)⟩,⟨⟨Z350,Z4612,Z350,Z350⟩,⟨(R u91 Z1424 91),Z6731,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u110 (R u101 Z2310 101) 110),Z3341⟩,⟨⟨Z637,Z5038,Z637,Z637⟩,⟨(R u91 Z1596 91),Z6949,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2581 116),Z3637⟩,⟨⟨Z934,(R Z5504 u22 22),Z934,Z934⟩,⟨(R u37 Z1879 37),Z7239,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u55 (R Z2830 u53 53) 55),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4384,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1318,Z6250,Z1318,Z1318⟩,(R u110 Z2160 110),(R Z3181 u46 46)⟩,⟨⟨(R u1 Z417 1),Z4680,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1496,Z6776,Z1496,Z1496⟩,(R u110 Z2379 110),Z3401⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5121,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7013,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2677 116),Z3694⟩,⟨⟨(R u116 (R u88 Z1022 88) 116),Z5635,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1934 101),Z7374,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2931 121),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1146 u85 85),Z5752,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1986 101),(R (R Z7458 u16 16) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z191,Z4500,Z191,Z191⟩,⟨(R u91 Z1379 91),(R (R Z6330 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2257 108),Z3268⟩,⟨⟨Z509,(R Z4789 u8 8),Z509,Z509⟩,⟨Z1533,Z6853,Z1533,Z1533⟩,Z2443,Z3510⟩,⟨⟨(R Z771 u80 80),Z5265,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1799,Z7118,Z1799,Z1799⟩,(R u116 Z2699 116),Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4240,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1232 88),(R (R Z6044 u16 16) u80 80),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2059,Z7733,Z2059,Z2059⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z298,Z4564,Z298,Z298⟩,⟨(R u27 Z1396 27),Z6495,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u108 Z2273 108),Z3284⟩,⟨⟨(R Z589 u44 44),(R Z4864 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1551,Z6922,Z1551,Z1551⟩,Z2558,Z3593⟩,⟨⟨(R Z905 u22 22),(R Z5447 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1851,(R (R Z7192 u16 16) u80 80),Z1851,Z1851⟩,Z2797,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4320 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1251 88),Z6140,(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R (R Z2140 u44 44) u46 46),(R u121 Z3136 121)⟩,⟨⟨(R u88 Z385 88),Z4628,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u91 Z1430 91),Z6739,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z2317 101),Z3359⟩,⟨⟨(R Z644 u5 5),(R Z5089 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6956,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2586,Z3644⟩,⟨⟨(R u27 Z945 27),(R Z5508 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z7284,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u55 Z2867 55),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R (R Z6295 u16 16) u80 80),Z1329,Z1329⟩,Z2188,(R u110 Z3201 110)⟩,⟨⟨(R u65 Z450 65),Z4696,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R Z6784 u16 16) u80 80),Z1501,Z1501⟩,Z2383,Z3433⟩,⟨⟨(R u110 Z704 110),Z5138,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1734 u38 38),Z7044,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2682 116),Z3712⟩,⟨⟨(R u116 Z1031 116),Z5656,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1938 101),(R (R Z7403 u16 16) u80 80),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2935 121),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1162 21),Z5851,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1999 101),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4516,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1383 91),(R (R Z6339 u16 16) u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2261 108),Z3272⟩,⟨⟨(R u27 Z520 27),(R (R Z4802 u8 8) u22 22),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1539,(R (R Z6886 u16 16) u80 80),Z1539,Z1539⟩,(R u108 Z2466 108),Z3519⟩,⟨⟨(R Z775 u80 80),Z5400,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1815,Z7137,Z1815,Z1815⟩,Z2753,Z3792⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4256 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1239 88),Z6066,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2063,Z7771,Z2063,Z2063⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4580,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),Z6558,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 Z2287 37),Z3321⟩,⟨⟨(R u108 Z600 108),Z4911,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1559 27),(R (R Z6935 u16 16) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2565 u52 52),Z3613⟩,⟨⟨Z918,(R Z5461 u22 22),Z918,Z918⟩,⟨(R u108 Z1855 108),(R (R Z7199 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2803,Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4336 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6189,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2145 108),(R u121 Z3144 121)⟩,⟨⟨Z392,Z4648,Z392,Z392⟩,⟨(R u21 Z1455 21),(R (R Z6749 u16 16) u80 80),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u110 Z2368 110),Z3376⟩,⟨⟨Z669,(R Z5093 u22 22),Z669,Z669⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6991 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u55 Z2613 55),Z3661⟩,⟨⟨(R u91 Z980 91),Z5550,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z7298 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u88 Z2901 88),(R (R Z3992 u8 8) u22 22)⟩⟩,⟨⟨⟨Z149,Z4436,Z149,Z149⟩,⟨Z1346,(R (R Z6309 u16 16) u80 80),Z1346,Z1346⟩,(R u108 Z2197 108),(R Z3206 u128 128)⟩,⟨⟨Z471,Z4712,Z471,Z471⟩,⟨Z1507,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1507,Z1507⟩,Z2392,Z3443⟩,⟨⟨Z714,Z5145,Z714,Z714⟩,⟨Z1752,(R (R Z7053 u16 16) u80 80),Z1752,Z1752⟩,(R u116 Z2686 116),Z3718⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5710,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1958,(R (R Z7434 u16 16) u80 80),Z1958,Z1958⟩,(R u121 Z2940 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4184,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u55 Z1168 55),Z5872,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7512,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4532,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2265 108),Z3276⟩,⟨⟨(R u91 Z544 91),(R (R Z4810 u8 8) u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1543,Z6896,Z1543,Z1543⟩,(R u121 Z2516 121),Z3564⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5433 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1822,Z7164,Z1822,Z1822⟩,(R (R (R Z2777 u22 22) u38 38) u53 53),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4280,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1243 88),Z6071,(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u57 Z2076 57),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z346,Z4596,Z346,Z346⟩,⟨(R u27 Z1404 27),Z6722,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 Z2296 37),Z3331⟩,⟨⟨Z621,(R Z4959 u22 22),Z621,Z621⟩,⟨(R u91 Z1585 91),(R (R Z6941 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2573,Z3620⟩,⟨⟨Z930,(R Z5488 u22 22),Z930,Z930⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7207,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u55 Z2813 55),Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4360 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6196,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u110 (R u108 Z2155 108) 110),Z3158⟩,⟨⟨Z406,Z4664,Z406,Z406⟩,⟨Z1476,(R (R Z6764 u16 16) u80 80),Z1476,Z1476⟩,(R u110 Z2375 110),Z3384⟩,⟨⟨Z677,Z5116,Z677,Z677⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7004,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2646 u119 119),Z3670⟩,⟨⟨Z1003,Z5601,Z1003,Z1003⟩,⟨(R u101 Z1903 101),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2926 57),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4460,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1354,(R (R Z6313 u16 16) u80 80),Z1354,Z1354⟩,Z2222,Z3221⟩,⟨⟨Z480,Z4728,Z480,Z480⟩,⟨Z1516,Z6801,Z1516,Z1516⟩,Z2407,Z3449⟩,⟨⟨(R Z718 u80 80),Z5168,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1761,(R (R Z7073 u16 16) u80 80),Z1761,Z1761⟩,(R u116 Z2691 116),Z3741⟩,⟨⟨(R u88 Z1133 88),Z5734,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1962 37),(R (R Z7441 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121),Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23942 ok23942)
