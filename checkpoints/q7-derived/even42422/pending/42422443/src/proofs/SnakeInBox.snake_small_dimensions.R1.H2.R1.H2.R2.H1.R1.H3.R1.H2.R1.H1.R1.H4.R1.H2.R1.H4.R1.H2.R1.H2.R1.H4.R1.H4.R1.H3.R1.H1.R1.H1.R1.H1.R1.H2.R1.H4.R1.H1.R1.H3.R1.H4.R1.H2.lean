import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s18902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 999897532694511624) (lf 57349) (lf 57349)) (lf 1342130966160048162) (lf 14832853147) (lf 16712081601)) (node (node (lf 147336437276676) (lf 6051162634893771505672) (lf 147336437276676) (lf 147336437276676)) (lf 103915996881045) (lf 134706081112293) (lf 3408183)) (node (node (lf 1677893641) (lf 120955675049996) (lf 1677893641) (lf 1677893641)) (lf 106115557138605) (lf 1639378441399517228) (lf 6641530511643681980440)) (node (node (lf 999886538786652302) (lf 129753378816036) (lf 999886538786652302) (lf 999886538786652302)) (lf 876623) (lf 16443547861) (lf 8265006123018195828766))) (node (node (node (lf 1335443) (lf 806234502782550030) (lf 1335443) (lf 1335443)) (lf 4094009357) (lf 139103053766869) (lf 3227913)) (node (node (lf 1171597) (lf 8117233999950018412552) (lf 1171597) (lf 1171597)) (lf 2023615) (lf 131407143297191) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 7305604285601620901902) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12953575583) (lf 13503516619794991923246) (lf 7084324427007554584600)) (node (node (lf 1335331) (lf 127558113624156) (lf 1335331) (lf 1335331)) (lf 1695943) (lf 8389615675) (lf 8265006128515753967656))) (node (node (node (lf 1351813) (lf 12013748250) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 123710025097375) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 8117414143935113560072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711622809) (lf 66527500509225) (lf 3195245)) (node (node (lf 6241361933) (lf 130851414065166) (lf 6241361933) (lf 6241361933)) (lf 14295834757) (lf 1974511) (lf 7084261378811794538524)) (node (lf 125906229502117) (lf 14698586323) (lf 14020088513050675216444) (lf 9297996777246626889772))) (node (node (node (lf 1122313) (lf 14899634270) (lf 1122313) (lf 1122313)) (lf 167130062766124) (lf 6913040483) (lf 3326245)) (node (node (lf 7822230220957683957892) (lf 8781713103371979554824) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311931) (lf 9150666052579047833768) (lf 3187075)) (node (node (lf 990878240020267148) (lf 7305757414586021543962) (lf 990878240020267148) (lf 990878240020267148)) (lf 1035941177416278150) (lf 2056371) (lf 7084333436405832597532)) (node (lf 15503515783) (lf 1761367) (lf 17114718431) (lf 1080973874617188416)))) (node (node (node (node (lf 548871) (lf 1112516660436992008) (lf 548871) (lf 548871)) (lf 368677) (lf 14698569883) (lf 1144052860462039232)) (node (node (lf 10537246853) (lf 5682236760618164142088) (lf 10537246853) (lf 10537246853)) (lf 9002857884217955877012) (lf 15638241445) (lf 3391803)) (node (node (lf 101165338624136) (lf 130851279847436) (lf 101165338624136) (lf 101165338624136)) (lf 139100905971869) (lf 139104396091627) (lf 8264852997332330070040)) (node (node (lf 2080612377) (lf 120958896275516) (lf 2080612377) (lf 2080612377)) (lf 1925327) (lf 1040503) (lf 7822194198753371848744))) (node (node (node (lf 1409359877) (lf 891811142040076302) (lf 1409359877) (lf 1409359877)) (lf 59927477723149) (lf 123709890928797) (lf 3195149)) (node (node (lf 1204243) (lf 84671522357256) (lf 1204243) (lf 1204243)) (lf 9076653869361316282518) (lf 9076870068535266164902) (lf 3178845)) (node (node (lf 1946378253) (lf 7305649321597894688782) (lf 1946378253) (lf 1946378253)) (lf 17114325179) (lf 140203773485231) (lf 7084333434206809341976)) (node (node (lf 15235063971) (lf 129757271130206) (lf 15235063971) (lf 15235063971)) (lf 14966972615) (lf 16980599003) (lf 1080980470076440616))) (node (node (node (lf 4764803079) (lf 1071955128611618852) (lf 4764803079) (lf 4764803079)) (lf 131404458745999) (lf 140202699579551) (lf 3195163)) (node (node (lf 99516339626131) (lf 8560181037701221892104) (lf 99516339626131) (lf 99516339626131)) (lf 8254873627) (lf 136904835916005) (lf 3162479)) (node (node (lf 51131384569869) (lf 90169885884436) (lf 51131384569869) (lf 51131384569869)) (lf 15302459524) (lf 1974505) (lf 6641584557038233780252)) (node (lf 8412526037914533249156) (lf 14698569875) (lf 16980549869) (lf 9298023798844391161900))) (node (node (node (lf 9740205152082650513412) (lf 16577790056) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 483379) (lf 15772475619) (lf 3195179)) (node (node (lf 10268893331) (lf 8117234002149041668108) (lf 10268893331) (lf 10268893331)) (lf 68723570860077) (lf 893035) (lf 3359103)) (node (node (lf 1302559) (lf 120956614574106) (lf 1302559) (lf 1302559)) (lf 57729259986953) (lf 9224480056518695862450) (lf 1080959578549895196)) (node (lf 7046766629) (lf 1108007568553951382) (lf 140203773386943) (lf 1117024662405972040)))) (node (node (node (node (lf 9518817198302440767492) (lf 806222408020246540) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 68725987057749) (lf 3162371)) (node (node (lf 1215997190170861574) (lf 78074452492296) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1515687) (lf 16443547813) (lf 3162439)) (node (node (lf 10404369013426501156891) (lf 6936642382528994508814) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9298023808194401632412) (lf 1135039063399416036) (lf 7379454317788934766616)) (node (node (lf 6509813785) (lf 130854501072956) (lf 6509813785) (lf 6509813785)) (lf 1925259) (lf 2023655) (lf 6641611585233067819048))) (node (node (node (lf 2483200005) (lf 990890333842407438) (lf 2483200005) (lf 2483200005)) (lf 130304812884109) (lf 1135030266232520860) (lf 3326221)) (node (node (lf 10134659219) (lf 6936714436824497684488) (lf 10134659219) (lf 10134659219)) (lf 12416622761) (lf 57731273498697) (lf 3162463)) (node (node (lf 33537051025429) (lf 108861181181966) (lf 33537051025429) (lf 33537051025429)) (lf 1581121) (lf 8855513644349823500462) (lf 1080987066072563736)) (node (node (lf 88255274378863047984037892) (lf 130857722298476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14966972559) (lf 17114816699) (lf 1117024660258488360))) (node (node (node (lf 11208302727) (lf 13289021510) (lf 11208302727) (lf 11208302727)) (lf 130854635823246) (lf 9371954918371161129118) (lf 3326235)) (node (node (lf 99516071190661) (lf 129751499767816) (lf 99516071190661) (lf 99516071190661)) (lf 1126004373065261234) (lf 136904835915945) (lf 3309935)) (node (node (lf 103914386186381) (lf 108861583835156) (lf 103914386186381) (lf 103914386186381)) (lf 98531217821735768226848834) (lf 2007251) (lf 1080956280014962716)) (node (lf 11342766243) (lf 14832804051) (lf 16980353213) (lf 7084387489496965791790))) (node (node (node (lf 11342520455) (lf 16577839214) (lf 11342520455) (lf 11342520455)) (lf 1466531) (lf 59930162520101) (lf 3326251)) (node (node (lf 10671546515) (lf 6936714439023520940044) (lf 10671546515) (lf 10671546515)) (lf 68723839311917) (lf 15906726115) (lf 711654512359882780)) (node (node (lf 6375596047) (lf 130852219371546) (lf 6375596047) (lf 6375596047)) (lf 13490512009) (lf 8389566549) (lf 1080969474154692636)) (node (lf 89464347826474012186542088) (lf 6376104027) (lf 17114833121) (lf 806221308240166920)))) (node (node (node (node (lf 1335429) (lf 1044933529236733964) (lf 1335429) (lf 1335429)) (lf 7315234829) (lf 12839492374438441811996) (lf 3318163)) (node (node (lf 10671480967) (lf 6051198663690790535176) (lf 10671480967) (lf 10671480967)) (lf 1466535) (lf 108203214755541699262988326) (lf 3342663)) (node (node (lf 120409073885339) (lf 8707529813608332689422) (lf 120409073885339) (lf 120409073885339)) (lf 8523341883) (lf 1135039063399366828) (lf 1080956279746527256)) (node (node (lf 6510092313) (lf 129755660517446) (lf 6510092313) (lf 6510092313)) (lf 5302181903) (lf 16712114409) (lf 8412499016312405999656))) (node (node (node (lf 11074117765) (lf 1062947927880466446) (lf 11074117765) (lf 11074117765)) (lf 1062952877763625100) (lf 53332690001951) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 8191093033839028895752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526425) (lf 57731273269289) (lf 3359079)) (node (node (lf 1946329101) (lf 120955809267726) (lf 1946329101) (lf 1946329101)) (lf 12953559225) (lf 16175194349) (lf 1117024659184746520)) (node (lf 125906229436579) (lf 1974473) (lf 68727732019293) (lf 6862999537914772619308))) (node (node (node (lf 13355835527) (lf 1112516664597741638) (lf 13355835527) (lf 13355835527)) (lf 4362461225) (lf 15101321437) (lf 3178789)) (node (node (lf 6641530511650192507012) (lf 8707863076682223829000) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548349) (lf 9150666052579048063176) (lf 3391859)) (node (node (lf 121506572181645) (lf 129752305074196) (lf 121506572181645) (lf 121506572181645)) (lf 127008023060679) (lf 2023635) (lf 7379472334386467536924)) (node (lf 11745419427) (lf 14832803989) (lf 2089087) (lf 7084387492795500675124))) (node (node (node (lf 1155211) (lf 1062977067421630568) (lf 1155211) (lf 1155211)) (lf 93091568025198314593337364) (lf 15638241507) (lf 3309873)) (node (node (lf 14429642887) (lf 103363488743436) (lf 14429642887) (lf 14429642887)) (lf 103916399665325) (lf 1126030764565946594) (lf 5829873772398985314328)) (node (node (lf 122608365592731) (lf 108862657576996) (lf 122608365592731) (lf 122608365592731)) (lf 1646729) (lf 16712114357) (lf 1117024659453181980)) (node (lf 1044928033423917192) (lf 6107586587) (lf 17114603713) (lf 846775145363636232))))) (node (node (node (node (node (lf 286725) (lf 1044909887320383496) (lf 286725) (lf 286725)) (lf 1342130966965370924) (lf 14967070931) (lf 16711950529)) (node (node (lf 147337511018500) (lf 76974940848136) (lf 147337511018500) (lf 147337511018500)) (lf 9002857885867424759972) (lf 15906709733) (lf 3424567)) (node (node (lf 84122707067016) (lf 122055186694156) (lf 84122707067016) (lf 84122707067016)) (lf 139101174472885) (lf 13429788191944845590572) (lf 7084252369413516525592)) (node (node (lf 999903581552459926) (lf 130852890460196) (lf 999903581552459926) (lf 999903581552459926)) (lf 876635) (lf 16443547829) (lf 6420241649148895789096))) (node (node (node (lf 729663413244969092) (lf 1112479277443743758) (lf 729663413244969092) (lf 729663413244969092)) (lf 7315365933) (lf 121510733455517) (lf 3260681)) (node (node (lf 1171593) (lf 8191020976244990836744) (lf 1171593) (lf 1171593)) (lf 1368215) (lf 9076870068535266394310) (lf 3260747)) (node (node (lf 8043618172539877081226) (lf 84671925010446) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 17114341567) (lf 13503584176538449985582) (lf 7379472332187444281368)) (node (node (lf 303139) (lf 129757136912476) (lf 303139) (lf 303139)) (lf 1827023) (lf 8523833403) (lf 9298023796645367906344))) (node (node (node (lf 1105927) (lf 12013830180) (lf 1105927) (lf 1105927)) (lf 7449468943) (lf 140202833862815) (lf 3227925)) (node (node (lf 83418980732527781374738436) (lf 8560136001704948105224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1531963) (lf 13282128667113555558440) (lf 3244397)) (node (node (lf 6241624093) (lf 8781695092272004923406) (lf 6241624093) (lf 6241624093)) (lf 15369576581) (lf 16175177961) (lf 8264852999531353325596)) (node (lf 6641602578041397330052) (lf 14295916691) (lf 16980599021) (lf 8265006130714777223212))) (node (node (node (lf 40134926082057) (lf 15570108467) (lf 40134926082057) (lf 40134926082057)) (lf 167130062766120) (lf 15504023779) (lf 3375401)) (node (node (lf 7822230220957885309060) (lf 78074720927756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33539064504365) (lf 9150666052578913616040) (lf 3219847)) (node (node (lf 990895282651873428) (lf 103364428267546) (lf 990895282651873428) (lf 990895282651873428)) (lf 1035945575462789254) (lf 1859795) (lf 7379481341585722294300)) (node (lf 1384489) (lf 47834326425623) (lf 17114718399) (lf 1080987068756918336)))) (node (node (node (node (lf 286739) (lf 1062947927477813256) (lf 286739) (lf 286739)) (lf 499757) (lf 16846119067) (lf 1144052859925168320)) (node (node (lf 11611119757) (lf 6051171642093026263048) (lf 11611119757) (lf 11611119757)) (lf 93696104730989123072213014) (lf 16443613413) (lf 3309885)) (node (node (lf 1269787) (lf 8560280119092047478796) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 139104127639781) (lf 1080950782188306456)) (node (node (lf 4362330141) (lf 122058407919676) (lf 4362330141) (lf 4362330141)) (lf 1695883) (lf 974951) (lf 7895981175048344272936))) (node (node (node (lf 2483101701) (lf 1112497969141694478) (lf 2483101701) (lf 2483101701)) (lf 103915460010125) (lf 139103053717661) (lf 3244301)) (node (node (lf 1812111379) (lf 8117261021547782684680) (lf 1812111379) (lf 1812111379)) (lf 8120639541) (lf 9076870067985174806694) (lf 3277149)) (node (node (lf 4093878299) (lf 90169483231246) (lf 4093878299) (lf 4093878299)) (lf 12819226783) (lf 140203773255855) (lf 8265006119719660945432)) (node (node (lf 1017911383462019235) (lf 130856782774366) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 16040714439) (lf 16980598971) (lf 1080987067146305576))) (node (node (node (lf 1543626759) (lf 12617932860) (lf 1543626759) (lf 1543626759)) (lf 104465350049934) (lf 9371954918371161194702) (lf 3244315)) (node (node (lf 117108525670547) (lf 120955406614536) (lf 117108525670547) (lf 117108525670547)) (lf 94905178124558541550665754) (lf 128108608659657) (lf 3211631)) (node (node (lf 86322065875085) (lf 8117306064141126238228) (lf 86322065875085) (lf 86322065875085)) (lf 15302557828) (lf 111830139851395718072385586) (lf 7084306414808068325404)) (node (lf 8412526040113556504708) (lf 981902380739747986) (lf 16980549853) (lf 1080973873275011116))) (node (node (node (lf 79791760605869319544422404) (lf 15839158380) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 417811) (lf 15504007331) (lf 3244331)) (node (node (lf 10671562903) (lf 8559955859918876213260) (lf 10671562903) (lf 10671562903)) (lf 35738221977645) (lf 909419) (lf 3383707)) (node (node (lf 2080595991) (lf 122056126218266) (lf 2080595991) (lf 2080595991)) (lf 180326886875206) (lf 8389599349) (lf 7084360458003596869660)) (node (lf 57727112224777) (lf 1108003719927611542) (lf 9408965512754617893054) (lf 1080990369707769956)))) (node (node (node (node (lf 1106053) (lf 891811141905858572) (lf 1106053) (lf 1106053)) (lf 3020201997) (lf 12839366271999406669852) (lf 3187075)) (node (node (lf 1216014782356905990) (lf 8190993954647226564616) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1515671) (lf 9003074085041039229092) (lf 3211591)) (node (node (lf 10404369013426366930962) (lf 7305577264003856629774) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298023808193998979228) (lf 1080994218402152620) (lf 8264898033328603856920)) (node (node (lf 6510092319) (lf 120959567364166) (lf 6510092319) (lf 6510092319)) (lf 128657491869834) (lf 2023639) (lf 6862972514117985091624))) (node (node (node (lf 11074084997) (lf 999897533097164814) (lf 11074084997) (lf 11074084997)) (lf 103365704188044) (lf 1135028616763703452) (lf 3162383)) (node (node (lf 10403094675) (lf 7305649318299359805448) (lf 10403094675) (lf 10403094675)) (lf 12416622745) (lf 57731273498665) (lf 3318163)) (node (node (lf 33537051025421) (lf 8191246159524894654478) (lf 33537051025421) (lf 33537051025421)) (lf 532543) (lf 9372026984762365821102) (lf 1080989265095852056)) (node (lf 125905424130211) (lf 16040714383) (lf 16846250171) (lf 7084333445201925619756))) (node (node (node (lf 13355786375) (lf 13288529990) (lf 13355786375) (lf 13355786375)) (lf 1071961176664227982) (lf 9371954918370892693662) (lf 3178785)) (node (node (lf 117110136316053) (lf 130851011411976) (lf 117110136316053) (lf 117110136316053)) (lf 9224227824150620029082) (lf 132506789388457) (lf 3342703)) (node (node (lf 121506572230797) (lf 120956211920916) (lf 121506572230797) (lf 121506572230797)) (lf 98530627489893313900199942) (lf 2007219) (lf 6641602571436743295004)) (node (lf 11745435815) (lf 121510330785941) (lf 139104664395965) (lf 8265006131814288850990))) (node (node (node (lf 13490135177) (lf 1044956071842349148) (lf 13490135177) (lf 13490135177)) (lf 1466515) (lf 59930430971941) (lf 3178801)) (node (node (lf 14429642899) (lf 90169349013516) (lf 14429642899) (lf 14429642899)) (lf 68723570810925) (lf 16846266603) (lf 131952670171176)) (node (node (lf 52228882915343) (lf 8707854079378573721626) (lf 52228882915343) (lf 52228882915343)) (lf 13490512009) (lf 16980582645) (lf 1080973872201269276)) (node (lf 128104447385737) (lf 6241869907) (lf 17114833089) (lf 806222407751811080)))) (node (node (node (node (lf 1138823) (lf 1112516660705427468) (lf 1138823) (lf 1138823)) (lf 4094009381) (lf 123709890978005) (lf 3383707)) (node (node (lf 11745222791) (lf 6936642379230459625480) (lf 11745222791) (lf 11745222791)) (lf 1466519) (lf 131407277777095) (lf 3539273)) (node (node (lf 6862900449933387776138) (lf 8781316789903305113614) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8523341855) (lf 1957999) (lf 9150341748868272947224)) (node (node (lf 1297071879068287000) (lf 130855172161606) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 7449862223) (lf 16712016057) (lf 8486285992607378423848))) (node (node (node (lf 1155205) (lf 1071955127135223822) (lf 1155205) (lf 1155205)) (lf 1433647) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 1220629) (lf 8781388844198808289288) (lf 1220629) (lf 1220629)) (lf 16711688377) (lf 66527500738633) (lf 3457383)) (node (node (lf 4093878293) (lf 122055320911886) (lf 4093878293) (lf 4093878293)) (lf 106115624304824) (lf 16175194349) (lf 6198817663272125448220)) (node (lf 125905692598437) (lf 1974497) (lf 68727329366109) (lf 7084360466799689891884))) (node (node (node (lf 13355901063) (lf 1071965574978715718) (lf 13355901063) (lf 13355901063)) (lf 4362444841) (lf 15101321437) (lf 3195173)) (node (node (lf 7822122132367603810436) (lf 8781650052977196253192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738222026805) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 121508719730837) (lf 130851816718356) (lf 121508719730837) (lf 121508719730837)) (lf 127008023044231) (lf 2023603) (lf 8264916049926136627228)) (node (lf 15503515811) (lf 134705007206549) (lf 14093884496544902398014) (lf 9297996781644673400884))) (node (node (node (lf 1171595) (lf 1071984266676387944) (lf 1171595) (lf 1171595)) (lf 93091568007182266614972436) (lf 15906676963) (lf 3326257)) (node (node (lf 7895918115861830975622) (lf 8117414146134136815628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021045) (lf 1941613) (lf 6198808653873847435288)) (node (node (lf 122606218043535) (lf 120957285662756) (lf 122606218043535) (lf 122606218043535)) (lf 15638012041) (lf 16980549861) (lf 6346436652957855711262)) (node (lf 1044936279962468488) (lf 14967087323) (lf 16980582641) (lf 891811141637423112))))) (node (node (node (node (node (lf 155655) (lf 1044933528968298504) (lf 155655) (lf 155655)) (lf 1342130966965354530) (lf 16846151899) (lf 1144052860462170336)) (node (node (lf 147337511141389) (lf 8190984947447971807240) (lf 147337511141389) (lf 147337511141389)) (lf 9002857885867424759956) (lf 130307766132901) (lf 3473719)) (node (node (lf 101165338640532) (lf 127552744914956) (lf 101165338640532) (lf 101165338640532)) (lf 106115557073053) (lf 1639378441399468076) (lf 8264843990133075312664)) (node (node (lf 999903581552459918) (lf 108864268189756) (lf 999903581552459918) (lf 999903581552459918)) (lf 1486246157188972610) (lf 16443416757) (lf 6641602578033813061672))) (node (node (node (lf 1089541) (lf 846775145766289422) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 139103053766813) (lf 3293449)) (node (node (lf 1155209) (lf 8559955857719852957704) (lf 1155209) (lf 1155209)) (lf 2023591) (lf 9076870068535266394278) (lf 3293515)) (node (node (lf 1286173) (lf 8191048001141289992206) (lf 1286173) (lf 1286173)) (lf 12819325103) (lf 132507192058031) (lf 1080958478769815576)) (node (node (lf 319523) (lf 130856648556636) (lf 319523) (lf 319523)) (lf 1958095) (lf 17114833147) (lf 1080973873006575656))) (node (node (node (lf 1006706695) (lf 16577232932) (lf 1006706695) (lf 1006706695)) (lf 7449468943) (lf 140202699612375) (lf 3277079)) (node (node (lf 86321931657363) (lf 8781496930589865377800) (lf 86321931657363) (lf 86321931657363)) (lf 4094124059) (lf 13282196222757233557544) (lf 3309933)) (node (node (lf 33537050976269) (lf 84672327663636) (lf 33537050976269) (lf 33537050976269)) (lf 15302557896) (lf 16175177961) (lf 1080950782456741916)) (node (lf 8412526040113757855906) (lf 14698602707) (lf 16980599005) (lf 1080969475228434476))) (node (node (node (lf 9740061028098481635332) (lf 15570722920) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 167130062749736) (lf 15772459235) (lf 3408169)) (node (node (lf 2080579607) (lf 6936642381429482881036) (lf 2080579607) (lf 2080579607)) (lf 33539064504349) (lf 1925227) (lf 3375485)) (node (node (lf 990895282651873420) (lf 8707709964190497603610) (lf 990895282651873420) (lf 990895282651873420)) (lf 1035945575865442438) (lf 1859763) (lf 7895990175650529263644)) (node (lf 2751782921) (lf 122609976631495) (lf 17114587327) (lf 1080989268317077576)))) (node (node (node (node (lf 548883) (lf 1062924286836965384) (lf 548883) (lf 548883)) (lf 368653) (lf 9224371956933029675162) (lf 1144050660901912768)) (node (node (lf 774704907278172292) (lf 6936615357632695353352) (lf 774704907278172292) (lf 774704907278172292)) (lf 1515699) (lf 134706081079461) (lf 3350935)) (node (node (lf 10404224882845128286226) (lf 5682263785514463297550) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9298023808194401697964) (lf 132507057823917) (lf 6346436649659320827928)) (node (node (lf 6509813789) (lf 127555966140476) (lf 6509813789) (lf 6509813789)) (lf 1925339) (lf 2040055) (lf 8264916056523206393896))) (node (node (node (lf 1409392645) (lf 12013649934) (lf 1409392645) (lf 1409392645)) (lf 130304812884133) (lf 1135030266232520916) (lf 3260685)) (node (node (lf 1812127763) (lf 8191047997842755108872) (lf 1812127763) (lf 1812127763)) (lf 4362543145) (lf 1908841) (lf 3293533)) (node (node (lf 6241361947) (lf 8191093037137563779086) (lf 6241361947) (lf 6241361947)) (lf 17114325167) (lf 9372026984762366017742) (lf 8265042148516679974936)) (node (node (lf 1351717) (lf 129757942218856) (lf 1351717) (lf 1351717)) (lf 13893165199) (lf 17114816747) (lf 1080989266169593896))) (node (node (node (lf 4764852231) (lf 1044938479656304700) (lf 4764852231) (lf 4764852231)) (lf 130854635823270) (lf 8265145767599913156766) (lf 3277083)) (node (node (lf 117110136283283) (lf 122054918258696) (lf 117110136283283) (lf 117110136283283)) (lf 138001394393243) (lf 128108608659625) (lf 3244399)) (node (node (lf 103914386186389) (lf 103364025614356) (lf 103914386186389) (lf 103914386186389)) (lf 1630279) (lf 2056437) (lf 7822176177757792567324)) (node (lf 8412526040113757855876) (lf 1744981) (lf 16980484317) (lf 1080987067414741036))) (node (node (node (lf 9740205152083657170950) (lf 16577822828) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482931) (lf 1053968771944571042) (lf 3260715)) (node (node (lf 10268893319) (lf 84671790792716) (lf 10268893319) (lf 10268893319)) (lf 35738221977629) (lf 876643) (lf 3441023)) (node (node (lf 2080595983) (lf 127553684439066) (lf 2080595983) (lf 2080595983)) (lf 1646791) (lf 8121131061) (lf 1080966175619760156)) (node (lf 7046897705) (lf 1108007568553853078) (lf 17114833145) (lf 1117024664285020260)))) (node (node (node (node (lf 1138821) (lf 12013633548) (lf 1138821) (lf 1138821)) (lf 7315234853) (lf 12839492374438441861148) (lf 3227907)) (node (node (lf 1216014783430647814) (lf 8559928836122088685576) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 2023609) (lf 1892455) (lf 3227975)) (node (node (lf 102815008792731) (lf 81373390077966) (lf 102815008792731) (lf 102815008792731)) (lf 4362592303) (lf 1135039063399415980) (lf 8412471985918548705304)) (node (node (lf 4362313753) (lf 122059079008326) (lf 4362313753) (lf 4362313753)) (lf 6375989319) (lf 1693419988264583224) (lf 7379481348182792060968))) (node (node (node (lf 1122437) (lf 1112511163281424398) (lf 1122437) (lf 1122437)) (lf 129753983254668) (lf 1135030266232471708) (lf 3211535)) (node (node (lf 14161191059) (lf 90169080578056) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 66527500755017) (lf 3342687)) (node (node (lf 51129237069837) (lf 8707754993589701623822) (lf 51129237069837) (lf 51129237069837)) (lf 532541) (lf 9372026984762097385646) (lf 9150611964845915668504)) (node (lf 99517413499043) (lf 16175079625) (lf 16846119099) (lf 8264925065921484406828))) (node (node (node (lf 10134610055) (lf 16577511494) (lf 10134610055) (lf 10134610055)) (lf 3154485289) (lf 1843297) (lf 3211553)) (node (node (lf 99516339626117) (lf 8560280116893024223240) (lf 99516339626117) (lf 99516339626117)) (lf 1126003273486450842) (lf 136904835899561) (lf 3482023)) (node (node (lf 121508719730843) (lf 122055723565076) (lf 121508719730843) (lf 121508719730843)) (lf 98531217785703672605851654) (lf 2056439) (lf 6862963500321660567580)) (node (lf 11342766215) (lf 14295916693) (lf 139104127525053) (lf 9298023799943902789678))) (node (node (node (lf 13490266249) (lf 1112516666074136668) (lf 13490266249) (lf 13490266249)) (lf 1482805) (lf 13134604255219359170596) (lf 3211569)) (node (node (lf 10671546503) (lf 8117306059743079727116) (lf 10671546503) (lf 10671546503)) (lf 95509714830349899919622172) (lf 16040943843) (lf 783720902490964012)) (node (node (lf 105014032031887) (lf 103365099356196) (lf 105014032031887) (lf 105014032031887)) (lf 128106595147913) (lf 16712114405) (lf 1080989265364287516)) (node (lf 828755251310133384) (lf 6241869851) (lf 17114800353) (lf 806225706286743560)))) (node (node (node (node (lf 1204359) (lf 1062947927746248716) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 139103322218715) (lf 3178761)) (node (node (lf 11745353871) (lf 7305577260705321746440) (lf 11745353871) (lf 11745353871)) (lf 1564839) (lf 131407277777063) (lf 3162443)) (node (node (lf 8043492070650799079562) (lf 6051225688587089690638) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953575611) (lf 13503584176538450182222) (lf 6420241640352802766872)) (node (node (lf 1297089471254331416) (lf 8707908146763358076998) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 6375989263) (lf 1121531563521933496) (lf 9150368779262130241576))) (node (node (node (lf 11074183301) (lf 12013699092) (lf 11074183301) (lf 11074183301)) (lf 385039) (lf 105785658228184424664121374) (lf 3326223)) (node (node (lf 29138736029715) (lf 7305757404690416893960) (lf 29138736029715) (lf 29138736029715)) (lf 12416524441) (lf 66527500738601) (lf 3309929)) (node (node (lf 6241361941) (lf 127552879132686) (lf 6241361941) (lf 6241361941)) (lf 581699) (lf 16175194345) (lf 6420178592157042720796)) (node (lf 125906229469349) (lf 131956429406408) (lf 68726792364093) (lf 9297969755648862617644))) (node (node (node (lf 13356032135) (lf 14765416540) (lf 13356032135) (lf 13356032135)) (lf 1369129474180087848) (lf 1843423) (lf 3227941)) (node (node (lf 7822230220957885309074) (lf 8707908112678497615880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35738222026797) (lf 8855486620552901755048) (lf 3408249)) (node (node (lf 121508719730829) (lf 8560280123490093989908) (lf 121508719730829) (lf 121508719730829)) (lf 1035945575865450695) (lf 2056419) (lf 1080958479038251036)) (node (lf 11745419399) (lf 16443416725) (lf 17114816751) (lf 9298023803242437673012))) (node (node (node (lf 1269899) (lf 1071986465699643500) (lf 1269899) (lf 1269899)) (lf 103916265447573) (lf 130307497681061) (lf 3391797)) (node (node (lf 1253401) (lf 8707709956493916209164) (lf 1253401) (lf 1253401)) (lf 103916399599773) (lf 1639378441399517284) (lf 6346382606463792283672)) (node (node (lf 122608365592719) (lf 122056797306916) (lf 122608365592719) (lf 122608365592719)) (lf 15638012041) (lf 16980549845) (lf 1080956280149180446)) (node (lf 1044936279962452104) (lf 14832853203) (lf 16980582625) (lf 12013600776))))) (node (node (node (node (node (lf 286727) (lf 1044909888327450632) (lf 286727) (lf 286727)) (lf 1417261) (lf 14967070875) (lf 1144052860462170304)) (node (node (lf 1206988891270258692) (lf 8559919828922833928200) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 9002839869819446395028) (lf 16443580645) (lf 3522871)) (node (node (lf 101165338640520) (lf 129751768203276) (lf 101165338640520) (lf 101165338640520)) (lf 139100905971885) (lf 132507057873125) (lf 1080949682676662296)) (node (node (lf 999903581552427150) (lf 8560181066288524214332) (lf 999903581552427150) (lf 999903581552427150)) (lf 1794255) (lf 991351) (lf 7084324435803647606824))) (node (node (node (lf 872488965) (lf 1112492471583473678) (lf 872488965) (lf 872488965)) (lf 59926403915789) (lf 139103322218709) (lf 3178765)) (node (node (lf 9530605704) (lf 8781316786604770230280) (lf 9530605704) (lf 9530605704)) (lf 2023575) (lf 9076843046387410583718) (lf 3391829)) (node (node (lf 1946378261) (lf 6936714440123032567822) (lf 1946378261) (lf 1946378261)) (lf 12819325087) (lf 131407411994799) (lf 9150359763266782461976)) (node (node (lf 811043) (lf 127558247841886) (lf 811043) (lf 811043)) (lf 1695887) (lf 16980599019) (lf 9371846801737359360040))) (node (node (node (lf 1543577607) (lf 1062947929356861476) (lf 1543577607) (lf 1543577607)) (lf 131403384938639) (lf 122610245099679) (lf 3162395)) (node (node (lf 99516071190675) (lf 108860778528776) (lf 99516071190675) (lf 99516071190675)) (lf 4228341787) (lf 132506789404901) (lf 3342701)) (node (node (lf 51129237020685) (lf 8117261028144852451348) (lf 51129237020685) (lf 51129237020685)) (lf 14228717700) (lf 1974509) (lf 6346436651858344083484)) (node (lf 8412490009117514285188) (lf 14430134419) (lf 139105067049149) (lf 9150449846254446313516))) (node (node (node (lf 9740205143286557491204) (lf 15570231400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 434227) (lf 15369789603) (lf 3162411)) (node (node (lf 84023517438318590189256710) (lf 81373255860236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860085) (lf 7449976939) (lf 3416479)) (node (node (lf 990895282651824268) (lf 108861986488346) (lf 990895282651824268) (lf 990895282651824268)) (lf 1646665) (lf 1728691) (lf 8486285986010308657180)) (node (lf 2751766537) (lf 1108007568553951430) (lf 140204578824415) (lf 1080990367828721736)))) (node (node (node (node (lf 548899) (lf 1071955126732570632) (lf 548899) (lf 548899)) (lf 892973) (lf 1810525) (lf 1135043461647171776)) (node (node (lf 1171471) (lf 7305550239107557474312) (lf 1171471) (lf 1171471)) (lf 1564857) (lf 15906676901) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 6051198666989325418510) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9298023808194401697948) (lf 139104127590573) (lf 6420223625954293252120)) (node (node (lf 4362330137) (lf 129754989428796) (lf 4362330137) (lf 4362330137)) (lf 1794187) (lf 2089207) (lf 1080958479843557416))) (node (node (node (lf 2483134469) (lf 16577052686) (lf 2483134469) (lf 2483134469)) (lf 130303739076749) (lf 1008927827197329564) (lf 3293453)) (node (node (lf 5570256915) (lf 8559982879317617229832) (lf 5570256915) (lf 5570256915)) (lf 12953526453) (lf 66527500755045) (lf 3342685)) (node (node (lf 15944730714125) (lf 103363622961166) (lf 15944730714125) (lf 15944730714125)) (lf 17114325151) (lf 9372026984762366017710) (lf 1080973871932833816)) (node (node (lf 88253503491431971867082756) (lf 130857453863016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16040845519) (lf 17114816731) (lf 1080990365681238056))) (node (node (node (lf 10134560903) (lf 13288128563) (lf 10134560903) (lf 10134560903)) (lf 130853629116558) (lf 9371954918371161194654) (lf 3293467)) (node (node (lf 86321931657349) (lf 127552476479496) (lf 86321931657349) (lf 86321931657349)) (lf 855787295844221082) (lf 132506789404873) (lf 3285391)) (node (node (lf 121506572230805) (lf 8117414150532183326740) (lf 121506572230805) (lf 121506572230805)) (lf 56630687899719) (lf 2007267) (lf 8264898035527627112476)) (node (lf 6912548903) (lf 1531287651155091476) (lf 16980484285) (lf 7084360467899201519662))) (node (node (node (lf 9740205152083657170948) (lf 15973376110) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1532083) (lf 1876069) (lf 3309867)) (node (node (lf 14429659287) (lf 8117261023746805940236) (lf 14429659287) (lf 14429659287)) (lf 68723839311925) (lf 16040960235) (lf 3539327)) (node (node (lf 6375596059) (lf 129752707727386) (lf 6375596059) (lf 6375596059)) (lf 15638012103) (lf 8389566565) (lf 8265006121918684200988)) (node (lf 7046766601) (lf 1794139) (lf 17114833137) (lf 1117024664419237990)))) (node (node (node (node (lf 1204357) (lf 16577036300) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 12839492372788973043740) (lf 3293443)) (node (node (lf 1216014783430770703) (lf 8781289765007005958152) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1564851) (lf 61029942616135) (lf 3293511)) (node (node (lf 120407194837147) (lf 8559955861018387841038) (lf 120407194837147) (lf 120407194837147)) (lf 8523358271) (lf 1135037413930598572) (lf 8486258962213521129496)) (node (node (lf 6510092317) (lf 127556637229126) (lf 6510092317) (lf 6510092317)) (lf 7449731143) (lf 13872496543863466164280) (lf 8264925063722461151272))) (node (node (node (lf 10000375941) (lf 1044933529370951694) (lf 10000375941) (lf 10000375941)) (lf 129754989961356) (lf 1826911) (lf 3244303)) (node (node (lf 14161240211) (lf 8117306057544056471560) (lf 14161240211) (lf 14161240211)) (lf 12953526441) (lf 66527500754985) (lf 3375461)) (node (node (lf 51131384569883) (lf 8781541969884674048014) (lf 51131384569883) (lf 51131384569883)) (lf 532537) (lf 9372022478413690945710) (lf 1080990364607496216)) (node (lf 125905692565667) (lf 1843401) (lf 2072701) (lf 8486285994806401679404))) (node (node (node (lf 11208351879) (lf 1044943977214443590) (lf 11208351879) (lf 11208351879)) (lf 4362461229) (lf 6510338141) (lf 3277089)) (node (node (lf 117110136348821) (lf 8560289124092278980616) (lf 117110136348821) (lf 117110136348821)) (lf 1126004372998078618) (lf 136904835670185) (lf 3359091)) (node (node (lf 103914386137229) (lf 127553281785876) (lf 103914386137229) (lf 103914386137229)) (lf 98531217821732469624815622) (lf 2023651) (lf 7084324429206577840156)) (node (lf 15503532199) (lf 16443482325) (lf 9335178535360133824700) (lf 1080973873409228846))) (node (node (node (lf 7379454317793297612932) (lf 1112516666208354398) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 33538661720085) (lf 130307766132963) (lf 3244337)) (node (node (lf 14429708439) (lf 8707601870102859120652) (lf 14429708439) (lf 14429708439)) (lf 95509714830349899516968988) (lf 16846282987) (lf 837764093187670060)) (node (node (lf 122606218076303) (lf 8707709969688055742500) (lf 122606218076303) (lf 122606218076303)) (lf 1908937) (lf 16712114389) (lf 1080990364875931676)) (node (lf 1044936279962468516) (lf 6376087579) (lf 17114734785) (lf 806234502379896840)))) (node (node (node (node (lf 1335431) (lf 1071955127001006092) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 123709890977949) (lf 3211529)) (node (node (lf 7600842271574514024582) (lf 81372987424776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1564823) (lf 131407143526599) (lf 3195211)) (node (node (lf 8043618172539944263818) (lf 6936669404126758780942) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953575599) (lf 13503584176538450182190) (lf 6641602569237720039448)) (node (node (lf 1297089473536049180) (lf 122060555403356) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 7449731087) (lf 8523849851) (lf 7084387486198430908456))) (node (node (node (lf 1220741) (lf 16577101844) (lf 1220741) (lf 1220741)) (lf 909359) (lf 123710025195679) (lf 3178773)) (node (node (lf 46732801155093) (lf 103363220307976) (lf 46732801155093) (lf 46732801155093)) (lf 16711622825) (lf 57731139051561) (lf 3178861)) (node (node (lf 4093878285) (lf 129751902421006) (lf 4093878285) (lf 4093878285)) (lf 15369674953) (lf 16175194345) (lf 6641539521041959993372)) (node (lf 125905424130181) (lf 14430150867) (lf 14020088513050675347516) (lf 7084387488397454164012))) (node (node (node (lf 7305658333200028598407) (lf 16577691740) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 167128854790184) (lf 1843421) (lf 3309861)) (node (node (lf 7822230218758660702340) (lf 8781695088973470040072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738222026781) (lf 9150634525732254580904) (lf 3449251)) (node (node (lf 846763051944411276) (lf 90170288537626) (lf 846763051944411276) (lf 846763051944411276)) (lf 963883583378350214) (lf 2056403) (lf 6641611578635998052380)) (node (lf 15503581351) (lf 1098999269653364884) (lf 17114816735) (lf 9298023806540972556346))) (node (node (node (lf 1155085) (lf 1112519965682810988) (lf 1155085) (lf 1155085)) (lf 101716973625493) (lf 15369789605) (lf 3359031)) (node (node (lf 1677910025) (lf 108861046964236) (lf 1677910025) (lf 1677910025)) (lf 139100906021037) (lf 1639370194860933164) (lf 6420169582758764707864)) (node (node (lf 855771350710796430) (lf 127554355527716) (lf 855771350710796430) (lf 855771350710796430)) (lf 745551) (lf 16980549813) (lf 6420241643651337650206)) (node (lf 1342104577880981538) (lf 16846135515) (lf 16980517057) (lf 16577003528))))))
set_option maxRecDepth 524288 in
private def p18902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5e2c485da86a30cf41a84355867a0d5a13dc33d06a9099e133827a86a70cf41a945ab84de16aa351c3ab139d1a361d78a4c8c8b1b7c32246718d1a19c2330c68d0cc1194634686508c7b1a3431e46858dc61a1232dc6e30cb5152e373854a8d131b9c344468b8d661a2a073c6cf01cd185636d86148d2b1b6c34a46818dc21a02308c6e10c211a8637086c88d3f1b8435843858d460e1234ec6a107091a1634f83848d071a941c246818d3a0e12145c68505151916341828a8c2f1a0414540e78c8a039a008c6170021185630a80108c2318440084a2180fa01ec0c049cb8732272a50ac0350691284e2c88a1485070f1c1414a098b22284a4fdc58d13f527e62c889f883fb16440fe411f80fa047a08dc07d0235048603e8120824701f409149bb80f626ea04fc07b013d0b5e13782d685ab09bc16a45eb8b1e17aa08ec07d0239023603c808c8b3b16342ce40b984e602e2253c591094d26e62c889b88957164425544a38b22128a4dac591136912962c884a4835709c40d549b38b2626ca1f3c59307cd0fa62c983e887db164c1f6455b8ab6290226ac4d5141104be09780ab1442021a554c04107ae12441a54aa787560e4a51ac3ff14691b4635986d0954b11e4243856880a313a410c844e809f013c02882a89547139c2914aa187de10b2336c049147907361bf866c838b073400c81c4953f0f042064a3587fa15a2347ca350a051a1e337864e8caf0a2c34786868c931b8c32446238c46195a54ec2b706752a6e11b81cc9533187c314c6e30c512a5e0dd81f8952b01041a44a93804e1b62523c07d148d2a461fd842e951f16f42804a3f804e28fa2f1c5e3049214ca546c5ab08610b4e13782d2951729540cd46478c8e030c370863e951304044ad4a87866a0982542c061014d19ee346867a9507044c005820495030efc2b446d983de27522a5c6d90a9529fe01b814b0166038217ac12b05e91f8623784fe8c471b3c311464187760edc3f0406f8dc61902036c06f000201b253ec37714d529ee14f833a8c43188436d867694ef29dc2164a7987ae0f445304a7787ae29d61e88a62943b164c50e4a7386f2029a538c53f07790fae225859301ee0faa321c6db0c8529be2fb844a94db074c12642d184de0b42535c549077929a60808a2314cf066c532c6470dc2194a531ca610725286e2c98a1a94c313dc27a8568949f0cd40cf466d949e0b14336864d0221297e0e4827f055117a62f4845094bb150452dc5e10a6516ae2d582d094b308f413042b985720cea527c381149d288e1bf8a2294af0de436242f5858a0bd2318c68d0c612956367865694a719d413046678cce1b843394a518b260faa527c2c5040529361fd85e11497116c2284a0f80fa02cc5074a49846e070a523c0b3080e0472522c0270105290e2c9858f0895290614c8565094928fe04086270c521b8437186470c3e043c0028068947b009c0344a3b8252114c0558a208c9b1b3c3264a39849614da51bc5bd0452052428089bd010928d616786ac946709cc1388022946326f428049f5804e07bc4fa49cf89360dbc1b046798d6619e2362c03f07b20d1a229c02d02720202227c02d139e021a167c6b30d890af615e8106850b114c1c3844e850703cc1f441b584de0be41428283059e00f40da8a2f8166008a516c2bf03f528ae0d1865c8c6718cc370861c945318ac513c06914331b6c31046eb8c6a1b0637186c0859701f403d8a1884d309a4165417f85260a3c0bf46e98dd61ba2512c3f702e6043a511c0ab021d28860878a1f9386189a50ec0f714370efc1f54a198656092c151817e942f1a5436d8636942b075c25348ef863e23ba23bc4770ad109e60c2827891df074c12546dd865a14c213cc26704f11a9e36e86e70d4d1b5e21481608607049c09e88ee855f09b418182af0afe0a1233ec26f0b620b5a144c26d0511061633e86dc8303060414f81848dab067431486e30ca91aee36a86ba8c37186c36b854a9427118c253467d8dce19f233fc61b0cfe0a2a35cc6eb0d7128462d2856881f703ec154428784da0a0a128c26d050d093e127829d04a1283e200811c941b09bc2d582d49417164c07783bf07d128262c6857513f5281e13782ce940316345004a058afa175a160c58d0581280e2c881db08d61292084c54d0abe0f7a081c1090526040a500c2bf0aee167235ec2bd03f5186630c86bc93ff00ec1a449fd81de041a254c5e108ba14cc1c6844a83fb075c25441f983f20a440fe49fb857e1672160c2c10b3927e60ef8463094927de017821d13eb020c4f9c25f13e318a4371867493ab0da44ea49ef8dc2199a4f6c085082a27ae31686ab8d9e1aaa4f4c02b03d601a2337c6190cdd279e27783928cbf1acc32f49e5880615a24f1c53b09de144a4f0c095137e0802334c6e30cd1277e02689dd848602524edc9c50cb1276604a89bf937e19a24ebc40707251976017865d0105275602480688c27189c309866713a713ac11f82008d231b8434849d189d213fa4e7c62f0c321b1427f49cd820206724e5c04d0129272631a8094938f02541c08200938b1b8431949c38dc2191a4e0c649137f1b8c31a49bd8d8a1acc317465d836218ac067c6db0cb9031606280cf004526ee1d9809e837f06cc0df80229373077c25549b78fde12cc3d849b583ae12924d9c0ef07d1) (ReplayFast.packedGroup 6 0x1ee417687be85df23f447b40ed81da1f243de82db0f8103b607687bf05ce1eea076c2e105de1ee2069c0d312ed03a607680e900452f6e41080450fed2b3e1368273159d2f662e8843491fb089447e46c9938627141ce86c897af14e428a4bd581e6008a24fc49f06c925de2c2825091fb088410e897691ef23c447e821b11ed2f16146859c8fcb2f143f248f1844a087c11188f097a70e3429c85108b1315b42c44777896e1dda310c62104b92f461c68387179f16442c7852c979b0114034405b80b60d825e5c03d01b10e3e1c7829b1793017c5194afd84c22e0c4e54a2595fa27064e08a24978f132c50440b1807a037406d826d01612f165e287b1097e1fb25e2c4c109761eb2027c04f00ed1f963d287e5097a1fa25e1c3a50a820ef25e0c2250a012efe359810e977b04d41fa810e8103051c0408bbb93d6104a59bc127166d2cf61218b3c946304a41128084944728c40434353809a0d4a31fc4e9040902060168147010116a608081270156030c31f89c51386288a26bc4d713f5169e2d385a907252ee611f820286eb0dd402986148ae71834305857313f52ede0178473171114562778514976b15141de4bb387f62ec61d78392975f00bc113808295ff00040404697867a2bfa344c4970987130c30c86968ccb1a243324bad8b6e10b2193c32714b92eae584811c975317843064ba7880210ba5d2c38d085d2e8e22d8acc974300dc0ac808c8d6300a43584b9f87ba2aca5cec4071737052c52e4b99804e2e5e0a08080972b10040904acd875e2b325c9c13507ea104a26dc58d09b52bde28c85130b4e2bda278c4f309e20f5c1e885688cc30854274847309fe2e3433086c695ff2aac2738afe9457084c5154b9180922b7e0138ade971f17342164b8d834606c2226c3b108992e2e36084fe971313fc4de8082970f0fd43424b85805a020a5c1c9c50ce52e06233846300460d8c1b083a905052dfe11e89c513de27740038b5a96fb0ea45054b7b87520d82048c66f0c7602425bcc20f073227625bbc4ef0a65291e0bb8a46838300ec0e040b181620aa25bac1b1000e01a25b9c2d10b660e4a5b8c0fd01bd2dbe23789fe96db10142018b4496d713a41078b6989fe2d9e167868296cb13a43404b63809a0e640494aff8d2a1a720e0c0b314fe0704046437b86f62bfa5b0c43b07c20d7a5afc3ab14c52d76121809696b713a4107820096b308f45abc4e904012d5609085ab023927761cf89dc8b130aac2c44b53854609325a7cb4f01852d46218842f0afa169c2b44b4f800a019a5a6c0ab16350c9e193812096970efc1ef46238c4606725a4c10909f12d1e2058409168b11ec245856896870124014836915562b443584b418d822cc259fcad3161a18f43574b3d82da0e7c04b8b3b8a422ce6368863a944701145114b3780520114358861f0c3a19244e28a22966b05b44e74b3381ee0fb2598c4e709fd114e3148452965f15ec2494b2d87361a02595c20d13a505f61e98af882f705ec0be82a896530f1c5284ad388ae2b4a593c2590f192c9600280c29647053c590c0b302412c7e1c981210b660b4258ec3fb085928ee0b783f714752c6e0b783f7021d2b7e09c8adf0d612c662758200962f015402b82a895570e5c5554b1595f20e4a565c3f502da2b2c08745378a66131c29b4b13937e025a588ca550c711b7e0a786de961b0e745864a2382da288c0494b0f8156030a586c17101252b16277807d15892c2e0b68090961310cc09085ab864e16aa583c48f14992c160f589d48d630404033461587561ac20d7c23d0346271a008c66f002102f60d18209035e02f430a4b03845e00e40464b01843a020a57fc48314292bf61ce8173012d2bee06c858501b50d461cb849706a12be62798af789e215a257ac0d901b616141434af38b060a22578c27b047612542984ab789d6068c55b40e381c606ba577ca350ad213cc1c94aed957618cc0324aeb816a0f2a574c48f15292b9e13d8a171395038e13a80dd81c6005c06e4ae5843a079c5228a9914792b8e23d848b067e28d4219850b8a160e4a570c4090ad12b7e54c808095bb001c13d4adb8b9215a256cc5cd0a2117a631786270cde27142f44613805e068c30980868bd71aec31a862901091696020848f069512062d285ea88ef120423b4ad788c6129235dc23d13950a2e35d828a95ab0efc1f44abb873e2aea569c3f108252b46348861c959f00dc0704acd8bc2112a565c64d0c72024a564c1a304012b1e24d835c958b0ebc4eb4ac38b02124a560c05300452afe23781b0939308f44e48abd8cd213a411e8685001e08020e0c0db0b060704159828693b308f44ec86da957701144ee4ab9871a14b255bc24504012ad6313808495670f542b44ab1828e00b40434aaf807e0d2a556c47f092215a2264c5750992118c2494aab892e09ea546c27b14d31484368869694bb02cc08e4a4d807e0f641a54a4187ee04ba4e7c04501251b9e1128a448dc7011404a46e1875a016404f46df8166036a36dc4e9047a080a2d8c451065316c419482d08d9f090c4e546c982e62894359c0050125148e27382430a451ac624d83608d4b016435145e9812a001c10045e384de2a322edc12714d104be016812e89530ebc25445978766178a2cac3af14b9162e1d785e88933162c24c45878b0e16522c4c5870b2d)) (q (ReplayFast.packedGroup 6 0x32262d982d4887b05bc1fb843c989b04ac1628c4c93fb0a0c07080db056627f2643c19904c932160d4846c990713a4107850099030cd45b84c5d847e317263fc1e3039131f60ab8b1098f702742974c798cf222fc19a88d316e308fc10582609643052c590419d833a02a45b84b53853e2d4a63bc9ef16b531d62f0845b0c1931ce0ae897498e309b413881c898df13942804c6d892e315a635c29d03051e5e0a6812084af096c12b8796950f088c5434c6982b610ba564c4e9042a2b22633c6d118ad31761058c5c98af13ac62b4c518042070a3dcc2810f71293e0958a4e98570eb46284b09859e193a547c223151d274614180228c9f083c4e8464b82022d34327864b14ff197c50c8c2a860f29fc0a5840117420c1c5844c6198c21412632c15318c71004219464782022d3409380ab0c8d31861328c5f8d8219d2341c12b0d05317619a812b058a09840898672979702cc0a68bca98b7054c08fc401023d160e203858298b32d441c94c57847e148262ac321067517060a585c0964710045914947827204a40a0894698a705dc4dd801d024531462c8859300b20d92456c3f507e222b258cc1a316312b4e0a08ad2989f0fdc3404b2d87e213ac5964c4d87ee05bc0884c4b84e609bc0904bef8166053401e828101c12b862058ae08b0702cc09142878b060a1a08ac30d022a0c4a26dc59109b52ede14081c49703155c5c04acb825a2b2a4ecc20f13b12af61078abc835f08240d74b13848a2c4a09bc20b026d2de61138bb68383070452c46db809a2de2309c20d0c2516a60138bee8b4700a42d4438f85320e3a254c20f0db50d5e2a084a8862f0c5c1ab43198632168a230c4b308c12f7e1d18bde893f0eac24f4c4980760d1a069c2b301a50a0e2c98282988f13ac1024c45848a05c45894c43863e094a620c5d5186d140e35f85028dbb1b742964c3f88c613344da4c3d80760232060c1010181283e0a78a0e98770dc450a4c3986f2285261bc40102aa10ca4efc45707e202022f1c4590bc51a1e02683990d0e277a61ac3a106bd30ce1d483928cd7033c3354c31953201b2063c0c70045107620e8392961b01145864c2f87e21052538c3a514e12c260ac80b308022c245cd4b4d824e2d32616c61b0dc9145e1178516961f04040938b0e983f00ac60f4af195e21872615c065000e06c2614c23f171a097c0678676984f0f4420d8a6289130ddc2448a94984b009c5498a9917d5308e19e83f1072a1a02610c3690d2d307e0f5866081af035c0e24c1d86ee2ed25d3c37709060d22585c03506e20d1a55ac1e70412011401581af00d110ee0b8839d08ae0fc421d4093873a024a555c037011906be30e89c50c3e19a40d749c7847a271a542c3bf07cd1b5e1b48aaa8a6b0874043452f8a6a0e2429745c18166046a295c0ef020914a6294852b072516862d085c08d9301f403c86d689af15dc26b459f8ada2e9a134c5a104d10d5e2cf8356864b0c94299420380fa01e44848971025201ec4a08203150a234c55a804d133601e44848001010e01f44b886270d9226ac58580791212080c55a8001010e18bc337800700f625045ac89b096170e2c1b98bde956b080c03c8909156a271403e897100f6250411e8b0a950b01ec03c8a84840701e4106890883ff0854479411393de270c10181ff0706002c0894b13873e2c4c55b4c1b826605144a24c19842608644c04a1f97e2287c60445a38b460d5a60bc17112d50c061808236982b15e415a859c95e30e645784307860e10ca609c12902722512608c459085d303e50c8064981b08340434a17825205b437849f182da05bc49d45eb841a17aa35ac26513e20212160c57705811a1e50b8aaa88771ad421d413787ea0b1409b86871771302e5c182609813050404242ad84be0ab41304c0782ba2c42602c1530119300e0d189d2960300bc58045d38ba615a2525c3fb0746292a072c1e7043a0992056c0ad01ca043a023c04700c9300602c802297f32aec1218bf88bb704c40b683350202176a0b9c39d02e52ffe11e8bfd812a2fe65c1825e962300e45fc45db8bb6066c58889ce97f708f412f4bf9845602324e6c13d13992ee62758bb88c4704f4311806497ef007c5018360960b00ac582427b872e09ea534c39714d209ea5fac5210da719c43694ad187420dcc029836093ab118c25146b58d6a18f4049461580920da44ea8ad1155504de16281370225126602c8614891b05345234095847a025223ec48d08fa15a2230c1cf08c212625f9c20d01052bc602689c50d222bc404a468389d2085c16283850d0619343378113001618fa5f8c3f5025a043a5f7c13f010d2fb61b6834496c30fc434f89c508ae2c340b8804316c109ee024827a97d708940414be9877e2f9e07b83e897cb131c4fc4be386da0d1a5f0c0b707952f7e22e854707792f762be83de9777173c28c4411977602121e7c4110ae20f3a5d3c2ab0b0d2dee0a98ba6958f05dc091407380e6040a52cc03b069525de010801901bd23f604582368e03040413b870091ef01641d6835e8f930eac56347c181de29423dfc29f051e041a133c67914b106160c282668f7b00840e4435387320d4a0b9c173139d1ee60ad80dc8eaf0574046475594a22dec1f44753955a0bb6020834a85bf0bb416f875305b61d5a16fc2ed05be0b943dd42ed8eaa) (ReplayFast.packedGroup 6 0x1b1a52ecb6d16291b0e3618b3082f3101c5cd8b2102f228745b945b195d208bc24785a507720f541ee8af68a1314241c94583880e160c52e85b095c713bc5d84ab7807e0e8c1bc8c39068e16045b683d516292aae299852d03be129a21dc39d028210ea4ddc03f168a0d223edc7bf19790e1e1c38ae28fb3085455b458988b212061d183bc849309244dd432d84622aaa154c26d05620aa2190c321030d0bce196848085d30bcc17487d885d70e9c1de42798ada09e42c442dd85ba0bc417587da9a4f0a44151810691e323c44c74ceb88f62bba673c03506e2014c03b4c0f981e313e0f381ef12fd303e46181e91161253e0a08139129d300e0208ce696c30cf462746478052191a0e0c14b0381148e1cf852296530824601432781660c9a079c0f31651178e1fd85e2963f01f458f4b4f80522d3a34bc3970d2d2d461c68b509393083c4e449db8d76276c67546198c321892580c1e7004e1976580865d0c56001c6074aff87aa2a9221dcb610876189c57f4ae7879a342a4aec9c512b9209e02685e1075e14cc296823b092a2b9a340c33d0d0120964938827104a2ab24e3c0010006271a034c02b03ce01a2675cceb03ce08241b38b6f17192d9e2738b67166134962b184929a4708bc2894d21843e06c2534c497047e29a268fc6dd0495347601d8ba69783139c5e0454f8ac6153c1ef4a7186ee29c268dc3d91a3300fc5f14be586ee1b125aec39f16b92a2e54586388a4b14945f24ca9843232a268bc35d1a2b016c56a4d13851e092a688c49709ce0e5c2904d0f8536159c1f44d0d847a2e0c04a430787b20c1a229c4530c69149e29381df1985342e5698141167e1abc0008c378c622e5a3cbc40b0f2d0bee17d8c368a1f296461e850f0865285601a8a15068e1604684c4650925341e1b38bde9867101c03e8c328eaf08c43ab4d05938a2772681c29119853406278839298d311646344cff8026017456b834899fb139c5474cfb8aee167267cc17708a133de03c8c4914f329e45d94bd78462173c5eb4b6388ba2f0a591cc3b15862c2a588c027010d28760a88b1088d7076c23584a692bb05b45b142fb82b602cc17d8b22921b15dc5a54145891e30e2099c133028a2432485c3fb159a287434648eb91d6242c09c895c91d704f40a088ea99eb123c679c041038d2a0e1e380f30171024e02280928ce3083460446518ca219c45414ced80b20eb41b04ceb83ce33b2044c299051a33ac044848503f533c600189d299df0ebc52d408984e209b41178b030112072a676c045035e2f32675c27104da00e411781c28e9302fc3a44c0180f609c41398c0099d313bc5d94ce785320a340fd827104da123c0e44ce58b9e08ca671c1a30412079c333c9d3047e199c12f48518ace0a6c42883e911ed338602081c899bf083440e49bf847e26fa66ec1e71719336e241851097072e0c12e49bf847a20ea3b7c04501291cf60ad85d507f610ca16fc20b05bd1cae045873c831b26fc5644189831a06440c4876e831b1cac0c6870299b3022c3b04cd78d82193a66acb83150d334601d822f19a12b3e1ec8ace8023004431f4cd380f200ec5194c97807e0f6464b4cd184e209b424781ca999f040441e4ccd87b22172560c27104e62b02625c15318952b3e0ac8ace99970a3414d81069993041c06c4cc784620232625c4011895036e06d82b301c132964de8b3093a301641d6807b194a2fdc4e84cc5825222a23cbc0b3059a1e5a20cc1430831330e23484a499830f346244bad82ee027a226c40702ee113227ecaa900820d2c237847f09fa28d45d64c478b9a146236bc0490dad1f9e3f384349843120c1a24a4182de2902108c2111841130e01584c298430b146234bf5872e3082261c1eb0c2909ee24b836903d611cc261827a883316f420c4add8afe0a22366c4e7072e148436586cd0cd21a5456e8b56963313ac5fa8b18997f03bc1f64c478346311a57ac21517191db6162876c90ff03ac57a487d90fa21fc1544cbd81d6060a5f8c5d519451fa62e88ca28ba7139c22745c78b8e174a3f3c40102bd08163f487e7096e1e92088c10d0222002c1c1820492cb04a409f89648d63011435846b382da1acc5f84c3580a60dcc61a4cbb85460a440824cb986fe0e045414cb7905220ac2b44a9188b22a4217dc2fb01c10c8e1918532992f09cc64b4a5d829a2972270c5910b1a138265ac26d04e2070a659c16916c532c609c813f1135297e0a081391141230609f8141118101560f58b8c803f00f4638801f00aa297a507c3a1194116ae5078b230b56318a2ebc42b0bad32be1f7812286c7014c1b14cad9012201415440218b1e14ba00cc02100320382655c58d0b1e1832654c2450bd317a40414ca788be2f0a652c05906bd0676649816f03391cb639783bb0e59328e200815508612f2e1408bca9943117c5354c63829e318a58ec459163909fe13f83e881c7001c0714c3183ce30c45804c9f88c20c5c28f4c2f88ae30ba629c40718a532760ad8434948f053c5234bd982b62f62627c395189d326e0f7861498cf319c3174c998352008a64bc26d01bd1dd625e8774992b10040914c9382522c6a4f9c9f317d53246170826084ff0efc06d40dd84fe0372647c2230b7a1412646c3bf13660362533c16f14ce2d32340c4e7072e1a02342c4e7072e1a12645c67916e1))) (q (q (ReplayFast.packedGroup 6 0x204601a8346901f068463f480b949a1a8455647fb87fe169c21947f9847a27da3f9c3d10fe328d462c47d58b2616441ae47d1968a14423e7c21d16011ede51a8a748f3b0a4c14781868f3700fc1ec82fa8f332db4571445b87f6116c485842c84f30aac13c456184121582269c1e70056134a3cac29d051e07ea3c9c2131625111e2238be68f231b5c34c863d15751d862738b78896b089425a4755843e079c5fc46f58cd22ca2369c4f115b11b361d1839282e727040b946a1816a00f40ad828107a60382300c3a308060e4a2fdc36d15d1175e0f78bf88af30f44675405d80ba12841b045658a7614ca2b0c23f1631154e24b823f0d990d961d983648a2f319c5f9450d8da6274a269c045179a18cc4ee410581d20412267c4e9151d0d962148423085629da173c3d7184d0b9661c846316450ad61bb8348852f08346788bf284f70ebc29c8a5a84e315e415a825081f303e45ea426f877e1d52129cb03091e1694278842b0a2d07ce1378273080e2b1a0e1cb371982168a044c553178901c603882090386022413d854512fd070e038820f011201c41048846811307cc0e180890a8a09ec038820d1031070e03881c300fe0a5a0e1c1f304a601c4103827104da070c26982e50395070e038820704e209b40e182e58072083c40e425380e2081c14c828d03f6094a0f9c071040e00cc65a81f304f601c410680a5103109ee038820d04f50a5e1128cde84f712b413d8547052e083c038429780e2081c14c828d108e207412980a503f509ee104807084a709c41368041038509361d6805911ee133c1b240718a8e01c20dfc027193501c643581bf00e2150414c8297049a028c1dc8253103e08fc2a487f105320a342ad81fb103233b40f7881306d21e52129c0710772150414c80a309d20a34129880f047e15242ad81fb0fee201467684ff0ff61afc3508d1084a701c41dc85410ac2159427c83a70a921b9c313807b0ab633b413d825310ae1a041f7839284f7216c612887a84a708fc4fa41bf814201c20ddc36d19d901c6038854710d501c62a08071037e06ec13d8ad105ca26fc12980a505ce139c68442e78d7e1b1c3508d050c62344400080831025094e14c829704a60b9c300846f014a325440f42e789f612b42b28553092621240f484730f310b960df827b15a206ec0388299052e15041298829137e150441d84970f361edc0f488210c0211bc28688391a222d04365427b84f60b942a3883885cb09ec0df81bb05320a5c2a0828d05360b940f780450f46151c43e42e584f6151c405427b837e06ec25680710a8209ec17282e7101e1fdc3f884b589ce13fc35f86c7138a18c44ee800101050b9e0f780450f46207c4df89f485cb20ec3f98a5d10220b866528a4484f706fc0dd854100e20a6414b82530ac2159c14d826f04da09ec0d68947007211bc4df8cb519a608ac021805f06da0b843f9882503de1e6c3ca87910f2612d417382db0bf61e72170c2e1101e1fe41cf8b7f13b21afc3398c910a090b860f78b8a84f712b42a0897304f60b84239884917b61e8a170c54109f612b42a98565092625cc4df879884f713ec25685530aca124c41d87f3104209ec6968828837f15042a4855a837701c42a08299052e0a3414d81bb0a92151c43d8837195a21e4121839f157601145fe86350c7625cc31486c10cf209845228819128e00e42378cb50a0a276411582e1109906ee56881bb0a92150443d883710ae25fc594866f0c761b3a0ddc07105320a5c2a08253051a00cc3008cb50a1a06ec2a4887b106e21341218379068e0cd419d85610aa609bc13687cf0fa20b9c17287d50bae1d820ddc0710c0200cc65a850d08de08ac244883710f2325440c40718a921504146829903f607dc14b82531a5e06ec2a08273137e1bd403881be9a5f15241468299187207ea3d1c243073e2ff2300c03318e117ee30085fb0f451bae32786eb012934b61b689fe9a1313fc654c46f1871325632786bf0d8e27144f78631138e2faa5c5cbfd04be0e045c58674966708f43278c5f04bd1fde2378299052e0a3414d8cad08e626dc3fb4a5d88de20dc2398821136f01046384973989e0a6414b828d053632b40f487f6928f00e4638418d847a063435d48f5891629723b9c7790ea213043b945078a0e3422372c20d0dc90c0e4a3830283ff30640ff89068dcb082447a43038606239a2d0c6e50b4121de200842c8fdf1fbc0a1898e8fdf263c095897289b7136c43b47b1873e139c65447af86c60d7c1d58a02897316342c78604840b12e410284b509821eba3bbc7790eee1d4225cc2050fde12e43d847ed82ce32540af435b86b626dc3f6431d863a0b42068c35914a1031e06880c683ab07545994cc186ce330261bc4f707251abe61b86ae9a57117453e4aa786ba0d7c23181e10ad22b5c20584f7154d30461fd815907b230421a9c39906a6209c1f0838d159934a60b88b5c96670744011412396660a0c1f383c5024532f629d83bc982f2ab43a985690b0a072a5d8c36d118d279e03d83b313cd2e6e652808493e327c460b892296e700ac03247eb87ba296220ac68f08291eb623381aa897b158c2ae840c80ab00ac02a435b86b61eb425787ae86b712f425b87ea865b0a0c011835b01f20fb20abc15706592c5614e828f03e929a62758a6893b700ac4ed4af78ca2) (ReplayFast.packedGroup 6 0x1bae37586bf000e31da1aec00113b909fe1ae805b04fd28960938a24864318d404b40f182a60b3462d8b95061e03c419044ab87b212aa124c20d0491294e10f8bf893fb07a42398d208cc307a4330468f82962b84347490b80a60f0c1df87af00452136080890a8ff7083420847f180be008a291c283191a0382290c5511a4912ae5548a5908fe28d401d807902b227f457587fa830b04040c2441187e2050422b841087b707540fa40e381fa038a1e9c4d90956138a1d5c2a30f590c6e08087ce81a7034c0c58076860b0f6c1e987f084ff0a0c13f42ad86de126c1d58d150f910a2e08481b4839f0c14307404b844a139c121839f096a21344ee85230d9e2d741568521039e1184025831b051528462458510850f123c1434a07847e08345db8a528fbf0e7c59a47dd957e281c03e8392840b12b410240b787fa02da2a9c20f0aa50b8e2c782e2836b164c0da47a180fa2a9a3bcc041182d1ad61078b3289e7088435a42e585ca2b420bcc07d02f1008615282a104960082195c1d30a5d01d615b807484af0a5415281fa84ab095c12a87a0819b13cc0668bb0826323b409888e686470c8c195425b8fc61f3412d87aa8eeb0a3c2ce457d802e3142197ca83004509264e3808282eb05d4124432b906e092c29942e9865e0cac29942e38afa284216ec7510eea1de2076c2dd01da0ba43ee82e30fbd0b7619882dd01d90e1e5678386957f16d4168432586520c941684a3f806e052c0464135826a0fd451f4655957e2c8a329c6550ca619244e28bbe98d327c4378433b85220cea3fcc1e90ff12fee2ba859c83ef01745058ce703ee0a4c1f4491184122fea099c13902662442139c40113cd09b6139826d05360a346644c678d2219ca04ac02b01290d561f084b306a9318e07c83ec817b165c00f409583ce02540d780bd0c6d31661b38b9093cb23944f240bd817a019262ac08f014d311e0fb8204816b02d4059840c945f01f45174c3d894e302a133c2670129302e68f8530819308bc60540c780fa2d1c1c940b1835200f403d801f1932072406380c9019a02c261bc8290eb930ce2f0845d08a1309e146829903f632d236ec29d14121b72605c48f13c51fee3fd87528a2713bc116851297fb227c5f9c02d17d52f9e09a88a88fe72edc3f94be1828204e44a94ba383522e8a5c5c797173e2fba0bec3db02f9202e1ec87fb101514e627785390a5907b60f6833704c92c8e29c8b228f7b0fec68044f3802e1ef2154c4f31715072e0e5859f05512f6e1e283e697ab189c6044bbd977a05a41424bc588de2c225dbc6290cd20a5a5d8c58507bd2eb616180a9195d09ee277827a884f109c66d426784ce18ea5d5c98f0d770cd435d823d0416302a5d1c4f508d929e61fd83af148629e22b0c4970ac10bd619a820b05e90376105816d058a04ac08840b181ba02c2472c3af11c92e2e20283928fa70ec45d6425584aa1f4a5bfc22d176d2dbe640898a96db04044734b5b820224521c3c079070d2d062f08c7b0d192cde1d783fb148601e45d98159103a2e92591c4ef15b12c7e1b38b6e96330cd448546f58dea18d258bc37b12792c4e1fd83b107251066274821708311aa65b286a88d1f03ac61e44198b7a00ec6248349079a11bc34784189603052c57dc0b3064e2c7a559c6cf048633523f5ca590fd62aca56dc23f16b52b1e0808952951f19a44848b2911e527961d78bcf13ca0e4a546c33505e92a062d3840c94f7076c25340b782a602dc5d5448787ae121c52c4a758b6a0b523f9c6cb18ad0d9655483b300f60d241a3847f06ca0b9c3f9483b8ba2116a010c591004105ee0bd883a94d30ff41e88be08a1f0fec5d143878d8a0f640ac8a4d070e143a382c5c315b50ac60e381c5035216142b4418f865218320c5c585056209420c4c1890326063c0c58704836b16045404187986a2b4461c8811187e282c673411d82b22e8403c840101d702cc01b8b21023a0c9c0c3879d01d603d457d81b501b12066273881890ff1e7443f818683c316ac2ea8c6283b7076c0f08022840b1f94504820494cf0e841b6835f19fe0d72514c02714522c4252ec29314f5296e4688a458202256251cc457120101d603a81fa82a3054466349f3852a0a8419d49e192fe260c24b89788adb237446185bd11a906162b6818493b32094296459f85260a8c0fd42ab94a203dc2284185855606142cf425399a2094a3d7c0530f5d27061b48a6885e30de45d842e985e20ba24dfc3fb18d1253e1d18d2a928f0e9465e481186f22042223c3c5088d01761d5805c833b04a40ce464b8052192a05ec0cf0179209e1cc8826803f015c00f40c180520302485c12714cd1a1619e868486470c7c19144ab83ae12aa47dc59105420a942c78a3891d30ec403d88e5880a30da2b2c4ef074a159243ec3e918662942414c829027e050c09d88e890f70e9443cc837141214b242dc7990691215e1ce83f11391213611287a3048600044f947c986de1f22424c397151920a64a7882911f5161e20383b119f115ae2b58586908f153c5614767885628123b2c3fb08610d3e3b3834f0ec920ee58b809e907305fc62a48378a5a077c2994513891e144a414c13d02862392412c46b0045207e0bf859c903b0f4c1ed8a6290332aec121839f1675150e2a18c468d6b0cd409f86b4902713a4001800113c1)) (q (ReplayFast.packedGroup 6 0x164e3cd814e890f121c5334441823a056460383fb173a02cc0bc8b5508820dc22bfc2e501de0942240c035186a12041454557807e2e9a29cc3a313ad144e01d8ba700f234b41d0836d17c6299c5fb83d501f223d41f4448786da0f941eb4479873e09143d8821910250a2e1b68be305160d221ebcaad1529041e1538295020d03a603e80e9145d0d961b2872f076e1cc21b2c3b90e5909462448251094901a6015806880d700ac0354361843e250a075c14b01d50cee1b68360864f0e5c636431f8a76144a17fc3a50a710bce1d28b7685b71f543d042cd87ae1eda075c07d01d50ac663882b08163155c058417b876205ea144c04106c904c660d8130819b0f0c06640e981d2017a128c48900820db45338be3152a0f9424883de8337122c1ee8aae823f1834179860e81e31da41dc87628183013c12980a50182054c20082ff0336164c0cd811f0ffe03c208fc1530a36047c121828903ce2aec128863b020219e44a6821b866a086c12e4289917e0a2444f419b8802054c17f88b5048621140a9851b0206252434280f1059a25d2060c0a504a62f94060819b0b26227a0cdc10d115205b437a8b5c821b040412840c192be252445a816d0fbe040405585a3024e18d431c8173079a01bc3248a5512fa0304086819b15220b6c6394289827609dc19a876b05121d7a17fcba1023a2c8419384590eca0bfc2f142cd866a04ec38186ff0513310c18f833a84a300ac02281e715d9047e144857f0b0a3192078c15318960ddc62483d100760ad423c8be5090e2a942e382cd06e2047c22c879d04a203c2095c2d902da04ac39588390f65094e3668757180e146c1d4893d105e24bc4988253066a24fc11180a5112207bc36b8c6704c91c8e39283b90e451e4655d8335191618ea06ecc0701ba26323abcc070a3602943ab83a904861e4455d863b0cf21ebc434898d04a62acc4d647af980e21644c38253150e26723c8cc071012230c4648253156623723abc0a5180e146c1d487910ffe094c3ab479184862aec0f7863b0c6e19e434a82630dae0cd44c2475791a20a7446346cd8d9a02943e488908ac30e5c2b046cd8a3600ec05286cd0eae0ea43c8897f119e263412181e715760cd410d8b828f231d5c3c882430f5e175c261821b13091ebe45f88c7066a086c57e4791916a1e444bc46cd814a146c1d486cd135a222446746cd8d9a00040f488d1133200ac30a46cd8a3622d44c089e11031013e02789008c130dec053436187420d8468b801317c5013e304804f014d12961d0836d152a01045338be308fe0efc1f4805b8546129402d45df81d2041a027c489009d156e22f87e8809f238c0198145120a205c28d890709ce0a7447f8c3515a2014c1b98495009e2cf403e88ec853b090c3678b391a21013e5018023065a0f1c22c83fb1406156c3668cc308d20a4414e81d716a2013c0628cba898f117c1d183fb14860de454a881107a22ab42ef84c70895182630480a68f472a9c443477f86ee3082304c8e30c120df450782430a3623fc4e58a8f0c6918661be8a0e8c1324141c5caa711e500060f4821f071600043d1438b83d2090c10f838a8b8b11643b245938dea2aea263ca1b01ee292a240c3771872061c5688459098e12021d4c3a100f234b401d8a6706da2f8c2c0859317ee0f4407c83e908b20ea42c4850708ca01c46038aad16a2177c2e28153149605fc41c859d0c1103be5688a57161630ec61f846301de339a1c5c7a304be001c1c5867487530ea41fd8392898b34b4533803b17c60a2e2a7828a80d707ac239806b0c32131212ac2550f69073e2e781ce8e571cac3bf452b841231121b8c40106e10e2e32d89fc86e3054c218436382b6202a1afc37505c909be4cb8aa712f103be1b880350f5e0d7c29580ef05221294137435f80a60d8c1af8ad707162b321d6c07b075a27e44e847af97ee2df43d74acf81a60c32109c21308212b3614881048dd708f4375864e94a7230c23988b08957304425549f999da0cbc4fc87d29113313c4bf8a5312791f0e0fc88888f6b1f0c3da4abf82120f7c27c83c107252a9e0f481a30412199a3e1cb270f851f7610585d68f93338c49545e9847a17a23b7c1030e310d662f08cef0a5e0e341ac8acc8d970a14228835915711a5e0ff8235189e07e43c7469396a6027a071cc81117d01a60f3806901c601b2319c6330edd053e200814f15f5140e2748b650a051a1608089488c9b0a8c635451d87b232721c2c33d07ea139c1c2864d0d0a1b2c34984970d2e0d4428e800507c217645de4653919a05c432945b58faa1f2206dc03f155e036c14380e08b6716cc2da47c989161f22168c2d10b661f723e4caf9018d0dbe0808950855b0dbc4ff8479189201e43e482ad11ca06d2541c407160116d62da83928f6733643d94a6599fa090c363867b150d250e0f4847318c109be1b8805306c609bc585463d8c7a32ca2f4c23f1285012e11280830c5e012c313438386fe0e0c2f4432f86be2fdc1974a4f86b214b2485c03506f60dc45858c3b00a6122c1ef83bf12160e2c1af49d593aa128c2a7834a8a6b00bc29a435d84860e7c275820d176e17a431a835c8d1f01e434749cd94ca27324eec5d90879222662787a4809719e436889c50095194e0b78888863b0e741fb812b0ca6293a0c7c31d031d0a6e14d82991791) (q (ReplayFast.packedGroup 6 0x32940434221844216a2191c261062e2a8a133c23f059e19e43378b3104be274c237880e800707bc13380030ccd099e11f81ef04be199c33b8007144d092650c8643169d033e0f3802b1432033c5ba406982b21b141ec836700d105fe67e8c5f19010376093816f0df102de586899e804302dc31c8020816f008461c846f0c9e1afc36389c513de18c4124405f87aa0d1a010c02100be02dc05280dd06460374022897b10ae25f44a7817e81bb232c04b80dd119902de05b8267064700ac0f38ab5163e14da133c0b7041e029403c808f108621142e38a71035625fc34c8323073a0d9c67b897c816f083c0528079011e1ff445a85c70c0e29c44f781ab0ce6244202fc02111e613ec047818d11fe0d7c05340218042017c05b848902ff03745b183670bf20db41b38353132d03765b1836706a60bc205bc0a50912025c10789a7119a1a640f783990d6a2654049c46f1a59017e010808f012e240c5398b628043010427d808f0042122402f80dd06ce0db41bc84a900f20a6c133809300f212241d7804107f6301c5548a79148629dc05b817f069512a606e837906ce122448285f9110503765e1805f88ba0086020808f091218fc0108bc306da0de4308807918fa099c14d805f008a12a439d40218c7e12245e1836706f218441338021012717e44d040218082023c1bc836d00f20a6c1b38489074a301c55480dd012602dc1dc80208127023c4f8809281bb26544aa83990c65024e04986350bf219a432480dd12d9099e1bc88cb05e2301c1cc804d117e0cd413346118c22220a31fc3b70c7d1cee4f8896901222622308c9030c22241231fc041074a0d1c244863f00f2029439d845f133e18444d0473b91961ff43ff82e68c7f117c4804611873a083c34c41a383462d943088bad0c7d1bd62748b688d9b088c13240c789de2f3c063447d82c61cea17cc045167d0b5616a87fd115222fc23e8335058a07e40d5879e839b073468641ab989e233c0f488b482f308645b28bd481d300dc03c83a5029602cc20381790a721b34052808d024213d417c80d91a4e06ac07446b1809a0e644cf86db13920b0c1f783f5164225aa1b0c3350b7a0d8223ec47d1a450ba60ab8037147e08bc1744699808a07bc5ff46338c661ac20b9c0ab024e05ca335c36706a518e603f8c548c0f068c5ac45658b920e9429d84ef0bda16742b288371a2517e60f783228bcf322453a83928647083c1914091858a024224dc49b0675170e1458c34864708f41914537843e068c57a866b16b111de5cf8d18888b2bc4582444389de0e9403c8393007614ec5e7836d1a5a2f8c42d80c700ba11b21a9c54106a50e1e1d2803f0dea0ad427b85dd0a6d0d4e1d285e108ba0d4a156cd2d06da31242c0869907be159c156432384be19d433986770cd2271450c89c717990bce0ac80370c720294136424b80fa10041c941dd888a293a0ecc4ef074a14ec5e7847710f501761d284ef00f20e4c29d8bcf070e12f468e803700ba0a6c55585dd016a2e7c3f58c4903b2076c5e3405d89de0e9429d8bcf070e066c68e807907260db468c805d07aa10342ee85c305e6092c3ba83230c0d07662968531181617740ee81d9016a008a21fc47b09de0e9429d8bcf10f2179c4dd829918790b2e1d2853b09de10fc221839305960bca2f8c53b09de278c1858510871f00ec05284ef074a01e41c9853b179e0fec2368a5917c60e3c3cc446d87820c92119cb230b9a117c653833f0869022e27783a500f20e4c29d842501161452069c3a50a7613bc4858709006a30e41bc81451022157c43c86dd128e0f042fc85f10726145411982d70036034c187418983121be4236874089970e94277853b0a5a1444305860509960aec5fd474395020e4a213c3a50a7613bc3bf8427183907de408837903ee30d20f0c40100fa0e4c0be81e0864b2f7450883de85d313bc03e83a50726102c562853b0166052c19282e88b830dec3a142e98b820ba443f474389de01f41d28393080214ec0a283790d1e0a3414c80891582311c43947099872204424583de8d1f13bc1d2853b179e031c61c45ff952211641d18a5d0be617fc225858906da286a2e5c1410c1912ae2a78abe88db03f40cc870881df120407740d1874a297441c85410bc211745b1828508a20f140688ab881eb20e434640eb98ea172c40f405f806e052c04680eb08160e340e083d507ba02cc03c829b074a23ec3478aad0352326423689ff03b60ee402f832501ea1702254c079074a0f640ac85c709562e9447d4097847a05c41ce83f1012e2af431a427f80f2346c156827e835f01140d74091847a024425447318cea097a0d7c1e7035e2dca384c7090f0206543a1472f95ce2042219c379194d05fe2bd8079176613d41fd843302fe1a32396c07105360db42c446a181161c721f5c45907f60fac5254267841e099a0bfc541107205fc2ce8c748c73116459b45c7874a0edc1dd8639189102de200839309ea0b3405b8a60886705746038b2f08650b6e0ad86a10b8e171213fc3a5007634b41b687d517c614842c08ac316be12f4231814b05b626cc13f472b8a7e008437a4699807634b44238be28c7b13dc27a8b9f06950d4e4138353071a1a6431e84508deb00fc1bb82b515fe0d1a366c3af150518e601082e68c1b1b5404245e38a9e2d222d1c47f0599) (ReplayFast.packedGroup 6 0x29401088d116c6011401080d310d6023c004807911ca1cac4d6800d13020d9c1b689e901d2266430e895d12dd0026000800d01a6103c10180090042025c156832f11a226044cc8045067a0e6404a409781a6002401d83a50406003403c840f011e13bc1c7853b1a3a2f3c1c981f908da2f8c52c829b168e2f5c4f881810356085423e400984060004469895b020200340d7898280030024000404d83ce086a000c00d01a6000455d86350cd22ca44af803b009a34740a8897f0fba25d2026cabb0c6a19a4594839f001a023c4c08097041e1a64444894f12f90006006804d040622d44688001012e233c4a788cc809b003406980a5116a2a9c68e88ce8013090c1cf84eb0011003602680d3081e04840a5800d0a360084197896f03860294468400d881e034c02681210296122412880a500e6082c006896d053a259a105c0d312b6234c0e18970839b157c20281cd0556112a0e6c4050b5a0e4a0e0c56309f218020a5c22f16062ba4247816307722eea090c48901a6048466880c90bf62ba42d8836710e221a43438854824301340698c7d014a052c0e081430042122419a8a6511a626bc0908970838300844c8800d12c5052e06980a518fa1224026840f131e26b44b787ef11a20cd4090c1ef02da0114082c23d04160732039c959136209bc468404d820a034c50e804d0912034c207808f047a01cc010820f014a093c128810302961a841cc80f10d320a7446940f192ae04044674073847a1224069808f01e2255c4c689ad041608bc0648ae9028a093c03988cf02021c72078c40f01e20944090899106ea2612090c20b0d7626644cd8ae90bae0bc2078c23d01a6146c06480a5065e263c4688a5b00520cd4105804503de1884032404d8912034c50e8105042a023c0528b03020608f4026898f11a2296c4d683350dfe07bc38188ef0df50136082823d01a6122450e82150072103c0478021049e09444ea814b0732013436d89c905860fbc09080f3069e03c20a5c021130a29944cd410581a6287403c814b014a2c0c082853903820f34122898f11a226a40a182f8848b1224069840f0042025c25286b1132908560a1813d1299080e05280d38066080c48180d3012e241a101c03301a6080c484839f102e241c40a840f042a122448282450596220c371800d053a18d447688ff0d82094424384cf0f2e23e2165c03301a6080c4848907073e30e423786ea842b00cc479803301a6080c484839f120e139c12287d9042a19bc4f7863b0d7e1b8c6848882840700cc010890681a700cc19080d3158a23b4047812d014e00cc56288ed02da10dc40b88150a360de401a88110406251c42d86c905961bc2069c08f081e0c843048033102e2054277853b18aa1a3c1bc814518722044069805f07aa0e221bac39f092e0dd2190c033011e0dec481838b120a0c8412785450486023c68387d706fa029a1c5c321006610cc4418145071510ce01989c1154e23fc2fd88f2878f270447f437b864200cc1bd852b11e50dee0198d29091217ec31d890511fe1b44193432180662422006c4e704860e7c004c32100120034565432182da2e1c1904375848a13ac59d86ce86bb02144de8bc085cb0edc1a34033806618e202fc03f00be26ea019c03305ca0d7403f8379187220442c0837508f6080c4ad883d12aa14ec27789470d1e27941658589128a058450b420390220f541018381074a14ec2778bcf187211ec0a2837b10c207dc5a283af8bba2aaa1c0c37916c5080e438886f04062adc4d5437580660cbc52b8c3908de08341ba8021040626944d58c090c5e189c16789c5138613fc1c084e50d6614e44b8437586f226c45b189a8865f256c010895885cb10dc019808f05ca0dd401083a5065e0de461c8811006a0dec0a2853b09de251c23d83cd179e342c2e08181075e20f44a9894505ce10a450b43af874a2f3c4088c39199a0f545cf838983ee177443d43758066256c4088a57079a342c4d2432f80661cbc19742e585ca083469486350c5200cc604832f195212d2197c95914ae268a172cd290c6a18a40b88033041a30243c981451292295c4bd410587120e3457d40778f960edc3e6405380fe029a025ca99172d00ce03f8c55009602ec61a83730066014c1ba82e51616242c4a383bf08b207da029c053009618641ae807681f304e43094077806626bc3fc898280a7014c1cf804b15a21254016851680a7012c61a83e106e60e8405d89a5087626ac1f280530e1215fa029c04b10de02ec2404033891200cc0258c3501760cbc029802110d610cc145405380a60ebc101405380962b441b983a117ee00cc02980bb01f211a466189b50522041403b40f9809630d41b983a117ee00cc0298023078e02ec1d780f8865f012c1b98ae881f32fdc10180f910fa0cba1d7c04b06e62ba428d804b017611e443584810afd0e0e1c18735097e1c6a1c1c4bb09821c52137c9ad16862662025c04b027200841378383017601fc0478609075e034e0b080d318a90ebe04783a500fe13bc05d807d0726102438480a68707012c1d283af09de092c016845312ce05b411e820d070604ba1d7c04b004204e4137c5eb1331012e2548243005a01fc047845310a6213c02589990c1209bc0a283af118d12a64cd8453827217aa1d7c39f08a61b8a1afc2190de90d4e017822708e6))))) (q (q (q (ReplayFast.packedGroup 6 0x86a0bfc1af12fe2704082404f814a03a40bf8b2913de19cc11f820703ce0974118804e82ff08bc0c6415386f60004052817f0456054c0d789ff08de083c11f864f0d7e1b1c4f7867b15b6097c0078c4f165a253c069422b845631f4244803b014a309c244811d014a03a424480010a3608cc20784c5043508ce1b4855282ff00040bf813080030294074802104a60dec000818c82a70d9c1194001814a301c098838b020600040a8813b0732054c1c443998a921c1a1c5cc07026211041c4cc5d05550dee0528ce301d108ce1bd855306da0de41198105043e11cc06786c286f70ddc08e437587ce0fb42a882930b390dc63578ad286bb0b3427a824a869f16042bc432f80f62c4a190c03f1049000e1068002863f115c5a6816f13990c7627484cf07ea2bda17cc75d0e8e14f40fc400180022d6a099c00102650b560008cb68597000441942ab8002248a151c001112d0a7e0008934853b000448c427f800224da137c001123d09460008920848b000448e42438002249211ec001122508ce000888e843700044984215800220aa105c0011119080e00088208387000449341af8002222a0c6c001125505ee000890e82e7000441141718002238a0b6c001122d0566000891a82a3000448a414b80022502098c001125d04ae000893282430004449411d800224f2086c00111290416000892881d3000444840d3800224b2061c00110690306000882e816f00044184097800220b204ac49114c5024e15382a3053e0a4c5a9817a812305dc2c1400980520022047c001127501a6112835c809f000419a892e809b000458b4045800224fa01cc20d0a1a0c9a019c8cb014600860008938801b15242cd84e28003013c000800d007200844d2803313120254465875512f631f450e8953038625a2019c00d0072008400089a504860e7c0278a870ce6271437180d2801b013c01980390042013c026800d180e264419a8223011e08f41278045025625c2022c08f00720084127823d012a234c027804d001a301c4c88335008a26ac1fd84590746054c0a783710bfe040c5448728809b00e4010804f009a05640a9815d014a0482026c039004201144d5804f1522029446983d9151206ba022c03900420e740268093009e025c5d08171040e273c31a86370cb6286402280690019011601c8021009a013c21b808f012e047405b897102e2024c0228c070122264205bc04f0066025e026804f012610dc01c80210002269405b82430eaa18ec4bd867918fa2a1c4c44093809a000402780d3009e00e40108a570066234a026c04f012e0134019c0010066023c06084890209013604b80930ab6013c052804d007200844698991066a04ec0614093809e013401c8021014a024c4b8817311a5024e02780a5020605c404784370302025c02681050a92090c3858093020222a2061c17102022a2c58640978072008400089a5009e013401c8021000234a4121863b012619e44b48a871312025c50e87550019025e04a804f009a00e40008d29048618d40498669115628743ec88b6812b0294027409381562892027c03900420004019808f009e2422026c00112a600cc473804d00720084049895a809b00e427d8489020a0cba01cc0950186029402680970072023c68e8105075203a446940958186013404a8096809b0134061800101a70294465404d812e030c01c8001011e0184015804d074a13bc29d885d1a3a110c4d089930db20da4578404d80720004069804d021a254a026c131161a18ec33c80d3012e030c01c800102ae2624121804c8263034c01c8001133e04c41b384d282632f7c04b40d38002269204bc0c30072029446880970002268c0478039035a00cc06089b101930db465340c38066241c01c80010066023c027890112120e94277853b084e092c48280c311f203244a3836706da0de447f84451105032601988ed0002023c480845508b2240c4f8831c818700cc0008901011e013c484853b09de205c40a85d50a22122c23d8a3508be13bc29d8511128e0cfc2164093811e000401980c08073024c06180d30192000401c89a500020294465885f19a2146c55d86370d2a34744d086d7132616c41284039960602941178039180e2e84602808b0242041424285428243234c4c8895b0bb625c2082c08f04a5034e061800101a60414435886d11a2268c4cc8c07131e04843c889b082430e8401c80791a5a168c5f14105814a030a069c0c30002268c6038baa818700cc48380010066023c027890112120e94277853b063e2c1c2d2848f0496144447c842b11da04c4506876c812700cc47989810126003404ac08b0465024e000897a801b0004019808f12f603044c140098202030a000c0d30002025400480a511a5002604a8001001226c4069800d1306079c015818d0a6e024c4cd400981a600240008095001a260c43788710a2603a64ed899a812b034c004803700f2023c1d2809505d20294277853b1a3a055c5e780e911ca180406882d5008a04141a6829b0cd6017a082c0d3012a103c0048157014a347404782e9001a04842218841109625cc082412181a602540048157014a347404782e9001a259c4c281ab020b04b40b68335020903a604a80d30012029404782e900b9025601080d3001200344c0886b012a029413f88d1012f276c4cc409581a6) (ReplayFast.packedGroup 6 0x7c408786630d72186c33f846107f20f8c0b580ad01cd042e02b84e70a02043408982d9021612344528bf3027218bc3378a070462184c5dc89d3066e0ccc13481a50cca07c2089c05705a61174089820b014e0cbc2728245066a04fc27980850c5e0b3c33c84ff097e2dc446f424584160b4c22e811306ce029c19784e500ae230c4628761116208b4363863114622fcc4548a47113508b602b84ff08de2a52105c45d02260d9c02b80331182302431782cf0cf2082c4628b9b08de2a54529420b80ae33f419a88df0d9a12fc647411380ae003c0898033118230243178627059e1a441168069166233f42b6846f0416294c54a836d117a09141a888a907c21132116c033181218bc34582cf1182015c00782d311be23141b084f3066a16f417b8c8f1176078c13a846f00822a6a089c05702262c7454885b7024a01a404282a30c5e0cbc1678c6e82270f64658808518f218ba087ca0706660cdc11f84eb041a315c28f837f010a18bc313866f1386044c4e9831900161bb4087816b0c89080e03d850f0d1a06bc41d8b4101e60264190815e80bb16cc16b405791a2003e02e820305a20b7c02b8033045a081c0a488d30ce218bc33786790c4e274c0078b2d16dd017616988830406015c019805d0ce218bc3688bdf11a6233c19382f085a30b4416fc2e911690b460a482d1047e080c019820d0ce22edc31786750cde274c0d08cf503c6097a101c05700ba0ba42a3845f0b9a080c25c836705be0c742d2848f18061b4a18ec2d3110225fc45d88b309d600e611f849700710ba602e814905d20b4401981410c250ba616882d30f4603a422f83a70b9a0ba41c68431024a184a174c24b198a184a171cb4d113d0b7e1d0836d07790b4602b88d284f705044f6405785a6015c5628149198a062656283a509de14ec22e8b630bc209ec05384cb013a01ec4f3832f0b9e0a14300816503ba29443e08a5d0311015e02b80e8845301ec1d3839280bb08a422e822908be0b4c0a48229014e2e9c2ab877f00ae009452f83cd00662e5c31686ab15a6017446d42298a8a0ddc101407980f20b9c624413b9196234409d88be82930b4c441413b85a6220c16881490b7a03a41d3807b07260fbc09d83cd082e1ab41678c8282770b4c44182d101d20e9c03d839307de0b7c44f803f029208a42de834706960bc4237833d0a060e5409d88cd0a7222a216fc4e905a6220c0a482290b7a00b451142d3814203a2168c4e5146d08c6106823f0461000e001899a85530db447f427780f614e429387d284df09bc074821b06e62f7a137c0610385097654c86d8849f17842a0859506ae14bc1c884f501e629ea122c397070908c65db8730845f0fec1d18a4315220efc5a841cb85c6183a0e3c1cb038d049e0bd81270489036e1dc87188113058c67289e280bb017444283b715d2184c45c405b877e0fa42a7805a80af0e9c03d805d0a7613bc4f38bcf00ae022402c836d03761a8c2fd84a111ee251c0fc83c501b610343a1854d0a2a144410387ad07d20cb4149803f0b3a0c0c0b08773110e235c4578a411149036e1b688f7078a0e9c03d83ff083a343c3e84089874e14ec2778bcf13ce02241ff83fd15b21ff45a2408980ba220c1d3805713ce08bc25e84ef0a762aac2d78a9f081a0f2404485a509de14ec02e89e30a2a1b742e785f305a6059406d8add05be22fa044c20700ae279c25e83a70a7613bc4668089045f1dfc2ab8109153d022655585d91196115c60486270d3e22a446383950879015e277853b074e017413980890026016402b809b174e14c450489e30696081c1e68883119a081620888ca811314ec1d3807b0462031c2478483045e0a640448d0f100a07e447b8204846309cc1d3853b09de2f3c4f38231069611b4119c231069601ec519853b09de14444f189e7081601745cf80b319323392118c53b09de14444f1805d00823392117c53b018e0d0c519422b874e01ec284842c84070bac0e1c04f014d05560aa82d0835f0e9c2038177186500e601c8007109105fe60489eb185d058e5e989e682af309410d413b858a0c7206ec2890515034e1b6805900820eb454a40d187620aa202ec0a1009f05fc1d2807909de0e4c02e8409049614ec02780bb064a00ec0bf83a500f213bc1c9805d0812102c29d8bcf014a29645f1808b85362d1202ec05d02ae05fc29d80a5009e02ec04580d116062bcc06e81af048a034c0e18101163103760c080bb01ba04ec13b873f02061c0432940dd830209bc4c5812702de1d12068c08b0302055c0bf853b09de029402780bb13c6348c0688103031a058c105826f1316040406e4163830204ec13b89f10e7d022e0ab817f009e02ec045816282af2f5c0bf40d18a7613bc118822f15ba2bcc288404f80ba013c047405d82fe2b1403c803b174e0e3c0ab80d1012e14ec27783a5179e1e64288856508ba2ea2027c04f0296054421b82e9014a01720bfc04f029505ce3ca8a9c81af01e403d8170809f0294074822b009e029428d8d1d01ae05cc11940d79a3a00dc0468cd10b621694247825701ad05ce0528aa71a3a146c0b982030a2605fa115c0a50456097425681f903de146c127823f154e05ec08081030e1d08ce127823284bb08ac02780a50a36093c68e823383f2313c2f4897f04121e0a115c22b1a3a0472115c9c10bf6)) (q (ReplayFast.packedGroup 6 0x252008c001011613d402983a5077a0cfc1c6842d00362e9409284f709ca013404685b700020e941de8379001e0d0c237801b0ba2063c05c8c63024606840a8821b008a0aac0988029067a012405582c5042e004205cc01b14d2023c02282ab02620fdc16282170ca21b1c282408d965e135460a83750ba20f2c47e857c811700041d283bd06f201341a1829b067e014c5e7824b07260ff41ff875303f2022c2ba84930b3a119c149829101721fc2045c01b00020e941de8379001e022c212860f06620544047884d0555022e00083a5077a0de40078343067e11bc00d8435165e17442318777026605c40468127040e07ac0a8808f0c960aaa029c04d00020e94277853b179e0e4c1fe83ff194e0de402983430115014e5918000809b0324000c14b081e01340008170809b006c026818700a50136074821b02a2052c02684ad04a605c409c8c3908de014402280f5828a03be2b0818c809b30e4237814b081e03bc08e8001009a12240b88045031a04e410e85d281df30e4237814b02da1224241817b053a087c0a984e702e200bc5c440eb86d20472074c40f029600040534039814a05c200dc01b06f2014c01c401b994e00e403f805701d2038c00d40e986f22f7a00dc3a310220f441bc858900e203bc1f583fb006a131c2f285ef0bee285411a85c504960e4c0af867d00362b3a071c3a308b229f201cc171007205c405283fb0746035c1c984f508b205c4521803b14e21cb453b8cf7059a2a445bd815d01ea1a341dc80ea815b1ae437480ac81ab09040f2825e815f096419b8617008f03fc02340ad89ce0c8c130825f072e327a042c1c30089015e05380398296054c0278044801f03a4071816b0292015c0578141041a00e400782d317de053411a808508ae043a042c16b0292050410680850c5e02b406a88b8821f1d6c1dd875c815f02bc071c121027502be057811281ab02b400788d9029200bc12240af91520b640b580ad115a05245f38057041a01ec00782d308ae05bc07182350ce2104413d862f0c4e18b450f85b70ae219bc4e18a550152002c13580af0222067c16182c906620c34188827d01aa0f6c0878b57040220342df84ed1859043e198823b04b209541dd878e81c722a40a4816b00ae00e401e828108ae19c4313862d138629540ce40578242052410680e31142015c3178b8480af052409080e3114200b402b84e9041a00e4167810f04d222da087c0390cc22c2411b88d481c7052402b8121015a08b410280e31146229c1f882750c262262071c057045a038c0908149040a083401c8ab10c5e189c167810f18460bc41a2846f089d08b6116889e84eb02b4451803900820bb45f1846f113a0cf41ca835e845b05241068ab10c5e0b3c0168057007202b4274822d048a22e4134c7e105d9091605680390cc22c2446b823788de0ddc1a2422d80ae13a40a4820d1562189c0168039015a308c4638be3093601044678661116905ae46581218242227c116803902d508b61d3807b007216ac2f382d3001e08dc0a48057041a02b466288a9010a18bc313866f0d16270c22f84e9045a262c5b08d19117908b616282f50dee32e42db8aa10d0508660b5898e834b0e9c1bb8ca08243003c4688149074e117c53e802d041a04e40438627138618bc167803909d204842748149005a02ec01c80ad034a1ffc40088d70cc213f445c420b85f6053a101c377007e0d1a09dc00f027505ae22f8bd8824313fc280846f0b6e0d141db8876821f00e405688db166211bc176834511720ddc1a988d6807305ac0078039021e13ac470410f807205ac071c4e711a500e60b588d30292038c1bb8367024200e446740e3815a233402b816b11a6052411280e308de13fc35f86c713de18c414b40e3829204841a4802517d618bc313867916c222a4071855b021d048646383a102d602b4101812100b20db447b83bf0431080e101820b092a0e6c3f9814884330fa407b8692841702b419d4205828200ca101c8d302d703a403d83a5021e015c0b5853f14e20ddc244841b072613d40f887fd059907c614a82a503ea13820b5c10f07b205240b5828d05321fd40fd81390fee01420b5c149021e0f6410680ad02d633140428627138623340d2c2e3115105ae08780e900f60e943ff835c822702b4466410f815a23340a483cd041a0812086ca05153a183a085c4bd075e2a7a056c2d31106015c10c80ad06ee02b4073c3a308ba29aa056c0ad05a603a43fe807b16c60db407388cb08b22ecc53c8ba50a82080a073c0ad01ce2d8c178836d06ce015c467803f01d23024317862708ba178412782cf0cf219bc348823b013a2d5c12f82850c9e001c1aa40e7815a039c1b68b6281cf233c02b8bfd00ae02b4007862f059e227c016845d0a821784641864f0cc216dc23788b508b6182c30282ed02760ce467d40ad91a6015c05680e7198a021431786d1059e1d84193805709ce0bc411688b481cf015c05687610226039c31782cf021e015c27385010b6e042c03e853909fe11bc007810d1169043e24680e8821b178c176410b88b2328a073cc090ab600ca056c11300ae043405686c70c6228c45f988af091a2292056c8071006015c27384370a0213fc2b7810b198a22a4042862f0c4e18b4368866f1386281c11886131772274c16482c7066e001c00581a7034a) (q (ReplayFast.packedGroup 6 0x25b409b898c80e326840108905001e2e643158a190c5e19bc51e8007165501be4d789a1004224140a0861312fd019e00089a100422414051800f173218ac50c846f003626b45ef836706da123c4cb81ab0cd9017e050890480af0004197817d0e79014e0248bf5120901460138370809f00041d985dd09ee14ca026c7370e3212cc39940458e721c6425b8736807700ec2e685c48077000422c804502ee00ec2c38bf106521fb400e80f304ee06ea022c001076211641fd8a4302be175458e85470b12011467d81cf067e1462022c00100220ec414687bc8063184c4d74015800220f441f801501c600c4022895106da0a24069404580020044051800f002a038c4ab81ef0142239c0138615184a256c67489588063000400880a3001e0054071895703de0fec05088e7004e00c44a88615184a256c5718958806300440008949002a038c4ab832f09ca11641fd80a111ce20f441f83b106da16245bc89590f7a08aa00ac0010142239c051800f002a0d9c018894915ca01241b68950806300542448030802b000400a80a3008a2a544a781f8808b000405088e70146003c2378033008a2562019c48f090607e200ac0330002013405088e70146003c4a98b990c5a1aac317865f0282009c081894502c21bec027846f00a20f341a38041129208740d8800b143e064400a40518002254c0a0883d07621d345c9854f021206d42c0845503320f7c175874b080629ba027c0010142239c051800f173218b4355862f0cf20d1454a83cd12922e4c10e8c86809b0004051800f03de039c4ab4031800200c44a9802111ce2e643158a1912ae0db45498950808b2d8c00d895a806700cc01dc00108ba1132019c0e700722f7c01940398002016413b8cec8067000401b81f30066024c5284037835e000201ac0110002101c0f98177076211645258bb3089a162c29484f518a6055411740338022157c0e040318146003a014c0a3000100860508000802301ec000c011005200840008a57006900860188033004200d60e1801080430044000819b074a13bc5e78021069a013c0b88c3906f2204443d847b079a0f5421f85dd00be01343fd80b680670474010801109f6052c07a808480630474008853b0042013c0b8803106f2003c0df814a8063004429d802115d203bc0a540218042047400880298aae0002010c011004212b40e18381002214ec61c847b000220441ea814509de066c0fb887b0bba0b52010c14b0022013c0b884fb0a360084014808504de20440a28187079a0414109812a8053146c019806100ad008610d8d1b0001006e11282e080230044000802114ae2f9452686c5001e047400d8171060e2e8401489f103020ee454b81ef0ef9006e000801100422f9408e83d900360112014c00104a60bcc0a5401588ba1d3a008c01102e2011400a811d005212240c640298002054c0a580a5001e030404b80370056079c0148af50cb227bc564823b070d00a623782b4802b00440b88045014a003c00a8c1f0319005600080a5001e07bc63e8131066a1b3462f84ce802301fc0228225181218bc1678011023a006c1e68411011e029c1bc8c3916c611bc00a814a8037000401f881117c6055c00740118002080c4a783cd0822023a000c001004200a4007801100360de401a4029806204740a88061003600c40088103020200a40308057074611742f083bd06ce0db410d804900ce187c31286290cf22e640b8803b049e08ec0f782630e320cc42b9401b8036150402b401b8a8e150400d829d02b200e40a98171044a32a45cd401b808a02940b88c3908de006c0284039828200e2018c54900620df40088035874611741de403180ae29c422e80108037051c01c40118022023a00ac2251661004600080210022005402b818704fe006c0b8804f02a60a7a00dc23d00ae20441e689de802b004404b8015001e086c01a80010b8500561f8806100360db40a88015063e0aac01880a70002013c156403186da01042fd8be3008a0f34040817108322874098401b8436004600883cd072a0cf4000802107e2054409e845713be05c402780450d52104a00ac455178500460a88811001e0004010810308ae040400880eb06c900461f88395067a0ddc3bf8c49008a05e40b84001803600041d28011093629c42448377084e11540a88015012e023c10d80c100a60634022833d072a01e4408803102e2003c09c8227175e0124080860d0c5e189c0b489f10cde068a026c2cb018615a200ac1510002004453883770036005403e80d714420d1c09c842918d100460a8801b0022035c03e808f14760aaa008c11d002230e402680a71872003c00d80010076296414d815100de0f341d2821502560d74323825080df00a41e683a50db2187c03780710182191c1ae82aa80e300a41e683a501860d745878242802300440388811001e022c026803b02e2054410d80eb1721022e00882e500e30004029c3a5012e0304173401180360004008807108de014c1d283b9011a022c0a8808f0182011453b83ff08020f5c155818d043e07a404a864b001d02560528a4102e1022e0298011077202340008071009a15ec045408d87a21484020834681170e94060804514c20e4c21088111892003c0ab81708023014c0268001074a0ef41bc833f06860a6c045838d09ea10b459780110182) (ReplayFast.packedGroup 6 0x29c402fcc39001e00f60f7800680630ee40384017948a2db40038c2506dd003600080a100c200040188c39001a10a420f82ed068a279c1bb83b500e100360008c39020600c4092803702ce05842a082d90be200f4256837709120ad424d81f1068a08d400b8013004a2a140ba805f09c6137400686030b3217f4138849d07be04542b380fa80bf0f34081800f03c6062c04081ff046a01ec4838901120623fc5b6839507e20cf4274805f0d3901ee588862b008e017e3218a190e3e1c9c0328b2504f1011e56381010822255201ecc39007a011c0fc403d8062059c2f88541187200f460a805f05fa01e60e280718d2e003a02fc1670c0630542fe830d046a011e1db8a94807b1504023805f068201c2018c04708be150401b8c39001e0f3403c8031007e09b415a863d0b22163412b835b007900c603c84ef08be150461c800f020601ec1bb8489046a07fc03e84e30062180c13885fd062620a203ec07d010300b415f85f5065607d203ec1e309de07fc11a84d9093a07d415b81030e4a0be40ca87c480f701e42778541076e30e4081845f001e2a5411a81ff03f200c441488eb0fca180c13885fd062501e6000845f0a8208a41e083b7069200fc1928bdd07be16142bb8349007e2a542a08c3900f21364271823503fe12740fa82b7062630da03cc1f900e31f94003406f81120002034c7370e7212bc399406786b6001a01bc45d006d018e14681fb18e1018601f805f876e0d22023c3b7068900de01b8c39001e29c45b1805f05da296455781f9020601840b08303000e00540f780470df61d34138874880c3004401b8a91163a33a40af830b061207fc003801503de1c343c280bf0f11017e5b1836d14e20d0402bc00100220e9c2a085e1049e026c04e8451050a0e3407989d8808f001c0fc83b905b900f640d887500a2136a01acb1514d900c63a3875900c61bf2017cb5315a900b60eb84d11459002e0a1840f03de12b4030833505b2002c1b38ae9069207e401f81670e95002e0008143081e0cd416c83a70c82151c3b887e302ce059422b80911205001e000805f000200c4016897f043a00bc003800b134e291c4b68129010e18bc01a803d135900d60008011005a25fc10e802f0062001c00589a7148e25b409480870c5e19bc434886500ae33a44c68211135d002e00080a3006200b4003800f0356002c4d78047135a00d400d40478002002c4d78031005a25fc00383a710d221940f0896d0252184a005c001006200b44bf821d005e001c1d3886910ca011c4d681e112da04a4043862f0c4e197c4e18b1b00161952023c031005a25fc10e802f000e020c317803d961200d62378a4c80630004016897f043a01fc4ab8031046a028c0fc81ab020603c43864031802200b44bf821d000e04e401a896d1482269c6748030806b0004016897f000e09cc018402d800e00b401a8b07135900d601a8225005a00f4034862f0c4e019c4e189af008e099c140898c80d3000400383a71462164c4b64067800200442748035005a00f400383a710d2219431389c3008e26340ad828100ce25b45f784011039019e0008011086e148c4e18007074e21a44328c9316c202a44cb80e108be016424f8304808f000400383a705b231340a7896c806b00040088225005a001c20783a710d221944d383fb065e291c4b68129146218bc16786790da219bc3458069135e13d440e82db163a26342db8a8c805b01fc02389a700ce26b41128957170a18ac321862f0cde1b4433c82cf027200b4003840f00d226bc0148035001e25b458783cd15222c742e8815e80d308945988069047e2ee40568c810ade1682033c03b000d011e4ab8047147625b2023c001000e0e9c43488650496011c03384f11359019e014822512ae2e1431782cf00ce26bc598846f0c56011c1e68139001e03c412483671529019e0088001008e001c1d3886910ca0d72023c04112ae0004051834717c6003c62c8996800f008448289a1008e26b41128c090c4e18bc00389a708220f342748b09184611bc5f68996808f000400389a7134200844828141008e30240bf862f0b6e197c033897f005e184c4d7816308de2e3405181aa80cf00844828007134e26840238411079a1692023c021041a2412003c001134200844828141074e028c22e8007035e06242a0896d135a2d8c1fa8225008e019c03881e300dd01c6000854116c611740b4809d025e0d6400a803d049d01be00085e108a20a141c685970a5a20dc0ee84a714120bb4058854e80cf0004003854116c60d9c0d7896d0bc211744d08021120a028c0078b990c5628641d381350cda05a43658996808f00040038b6306ce008448280a3134205040c489ad044a06bc4b6845d001e25fc0fc81ab046a30c409a81910f19001e00089a100422414051800f173218ac50c862f0cf2189c01384370282219c43189af000e26b41128069003603542dd85b900ce25fc0fc81ab01ca27dc2388047062a0cdc057823b0cae152c377869b07e60c5c340899706d60db453386e108921e9a033c00100422414051800f135e001c4d689a1028201a42dd801b044a2e64317866f0da219e421b81ad047e2b6c05681a70d6e11d2003c9af00de0004051806717be0d9c03881e308ba26840108905001e2e64317866f074e08344e9800700162b7c00a809116fe)))) (q (q (ReplayFast.packedGroup 6 0x9c4d1899904ba2e5a004c01b000d00160028029001e0894612800b12a10016014800f0dce18ac3218a19044a009c00d800308de04e4080831b00da01941b38005009200241e68347008225fc0058978803f007c29a401b8052003c0168027004a2e5c317865f0006120c244846f18323374014800f005a009c0128b970c4e000c241848906ee11bc4c0801b09d2260c4a7805b12fa308c4bc4011802216ca02ec01100b9000611480008127034c000409180220d3a047c01101a20002046c0110399022e00885de811300441b140878022318a042c01103b5020e1448000810323a4000407d8022142a03dc0110f3101e600888f480eb279c000407180220cb2037c851000101a6676800080cf3004000406391ee0002030cc2b0001017e0088aee80b7126400040598022169a027c0111701013604f8000809700441c9404780220312011c011004500de04c8000806b0e9c000402f80b20002016c0250042000c24183770052003c237802d03ce241c10f8549129e240c1f8802f11fe0cf41ca8b6a805f0004241890708de1a946768909099a0e6c3798b66805b008424488f2804b00940108901034a0002012c003090600540128be51345009600a8003090612244c080290006120c52d800f004e11bc0f3821d0cb9007e3178a7f0c55005e56387cf12f50056014800f0dce18bc5e2800280271a2436b400d80020104615836d11ee300406e400b80020db447b8027000611bc041862f13ea0b3c11d84ff0dc2139422382288007000400680070142002c61c800f002e000c4848013149a040c5b688e7168623fc06981f911e61c6438a84730a8e241a009c0010142002c0018909002e00340038c39001e004c5b688e7004a2d0c1544013800202840058909001a001c61c800f007e0d241b683c68007000400b800d000e002c61c800f074e007c009802d00060d241a2803f12a2005402d8a66800730e4007800b001a001c00b801f06ce0db4001402d802630e4007800b001a001c00b801f004e02ec080802506ce0db4036804b1325009661c8103001a001c0058a95068a07e42a787150e220e0c258890d0e2e299c25140139872003c005800d000e005c00f802500022934006800b12a200540094025800230e45268103002e0034003800b001e04e4080802503f22a5417680d30772135c0fe8068804b00040088c39149a040c006800700160e9c38a87190df60ee41a2871108460e0c258839319f6340c38b401f804e01241b4866d0c2a187c3148b97134a29344ad820d027228a200bc00d00bd004e5338bed00fa2fa45a986e0801b0004050800b1872003c1d3837709120ad41a28013004a00fc1e68017013e253c53e8ca10a922fa422a854f11ee0f4c2cc859b04e2180c2fe800d09ba078c0fa864d02d2007c5b6890111fe239c0248622803f2f840b4802d0a32081c00f402d82d200ba006c169005a0032017c01f040e0454177401f810e011c36a400d82060f34007800d0a32081c00f80470b9626944a980f912f5007e4798b6d1212079c11f870e802f00041bb83a71942000415a803f06ee0d14244800b1872153c4a780170776007c4dc81df11ee01f4486829303ea138a00fc4dd09b2074c2cd81f4802f00044a782b5007e0ddc1a28489001630e41d38bb505d6005c2bb800c802f00042a7802f049a26e401a84de801b0044255400b804215040058061009e005c00682350f1d00360088001002e01340068bc306da1504538804105da007c066800706b6164441281db094e13d405e854e802f002c026800d17860db42a0802114e200dc61c800f03f2167c3ca8257057a01041768067174601bc031801709ee2e7a031c29900c501be00081f917462f0c2a083a7045214c429683c1048e01d403181ca80cf00045e18541074e284c03d855d09ea183c1148421021604345e5854e809f0004005804d001a2f0c1b68541004229c461c83a7040e019c0fc879504ae0104027846b03ae071a027c01103f2010461382ed0b3e0af412b8795001e01bc0e381d303aa013c29883c309ea1de2037c1d1035201d42b985dd173e005e00b8069000d019e0068a710a8201345e1836d0042002c037846b00cd01be1038cf303fd010e1e68050803f000400889b705da01342a0800d074e2aa41e8801f0c1e32ac2108a62803f2934020800b0042007c2e882af1535007e008800105da0f444db8041001601342a08021001a0e9c25c8605059a17740d482b106020722005c02100de004400083a702c6169c2a084ef0b2e279c5e889e3040e173c591804d001a2f0c1b68367004229c401b8c39001e01041768c0308da0f04085818f0e0a02d41198c8503b6010c04c801f0236078c03a81251452001c480800b11f10136000800d17860db40108a71182a01340b185c90bda27ec17f806f08d63382026c001006e00345e1836d14e20dd460a858d0a82008461c83a7009a293401f8aaf07ba28041608cfb051a0a4414782bb0c7a08a408580b315c2102c06c80b1022e053408c82390ece03b44c58c0f11e2096c3c584390ef5013661c800d14e2008460a854100e2280403c800d0a8229c40388a0117860d0461c800f00420db400b8103182a08d40e4846b009a001a038cc39001a29c4010854105da01c203ec00106da2fb456a88f680f7075c03a4061801a) (ReplayFast.packedGroup 6 0x3c004800b0042001447f800d11e6130c48481010036004400c85410f85002e0008021001a0014014800f002a2db401a800300360034030836d00c601a423180011a1e005400e80130012008400584c9002d002e0028029001e00840068001002a239c479802b1206004c1b680631a1e018400d8c4f03f2000c23780350016240451c820918520c7c389890911da0eec063401d8b022b0c0488b4a802b0db4031828300d2000c01f8071010a1eb2009c36d00c600a40818a0b1a3100060108005000600d4000801300c20db403183e5102a01e2009c00100120084014800f001a001400188f3102a205c47f84c300f62422000c0090042006c014800f001a313c0fc8005002600041db83b9002a1dbc05d80198052006c00280210022003c0068c4f03f200241db83b9002a01b431286790c3e1b04001846f11e623fc4838049043e01ac28281ed0031005647988ff120e2c1410f86250f5619e464340018052006c002802100260044007800d189e07e4001803508ba0ef400e803f068e1604283800107de23fc4838053002a242200ec00f02062db438840138042006c014800f001a313c0fc800500060db4034803908c62cbc5618b1d1a320c0c0b0810316da1bea008c00f120a0da447f400d8052003c001848f035a001400d8021120e00440de859f152e0af426a800d11f205cc19a82230f8e1eec0c28720801b00a400d80110b3e0af40018a970f2a06f4004848f000a00844838817102a003c0f7847f08de00d40068b8b011223b4480812d07ea0174327820f09d21b1c33d826504be0cc411f830d121216dc2a0841503321c92006c029003600442cf82bd00062a5c004848f000a0084483800f001a2db447f8369041e1c8a008c003091e00140108907041e00240018005004200a400781ef003a0cc419a88f900220edc1dc87ab0f1e06640c98197036e1c643be8751020600dc0234011800a008440b8815008200a4007800308de0d1c00888ff06d2004c3d2854112110046001847f008200d4017800d08ee0a040088059061a0c3c0db80cb004500760048003091e001401089070052003c0f7846f04ca335c33a401980060cfc1db83b90f521eac1e786a70ad5001600d8029001e00f4002401588ba015a006c01b001a024a005c003091611ec01a8a35012201f4016842c800f000c2478035004a0062002c01b000e002c00d8029000600d400a8005003a0cfc2c083d1003e00a4007801b000611bc435886d12b20c6c4c08083012601ca00fc103001e00cc23d801f0202333c41f805e803f11ec247807f08de1c441b4803b003e01bc2da885500bd007601480150016003c03f800308de007424780310baa310458e8043003f304c00f894912fa28ec4af401f804e087400f40438d0a304c10e85350c5e197c02a403188be2e3c2e687e6805b00a4001803307761c6200ec015000a00a40078a450206002c00d800308de0074020849108fe0d1c1b3806d0c3e18a406d8257005a2a5c6138a35076e10ba016c029001e009c0928c0c803b003c4c0831b12b1005e00d8029001e000c01a80170a420f9c1f4802f06da01a407b804d0a4a1a5a00bc01b000601045f18347010e06cc23583b9008900560058029001e1b1468d83d906ce005454889bf024a00b200ac01500161b141b383d90052003c0138003006a005c07e806d0c3e18a41108beb020e332c10c801987b211ec2458030802f005400583d91a361b1401f8003006a1b7c64b801708f6122c00c801d006328d4575805e803b00fc0018035054e0a5415085550ab216342c789f3050e060c0ec80df003a01341db83b9023d006636285d5076e147200bc00b003600a400b86c500fe00c200bc00b0d8a0d9c1ec8d1b007e01fc014800f0006123c00b80190dbe1ee40168129027e25946128960805b0834514804909e6261200cc003091e00fc00d8029006a349c35e808b052a0a3415980891491005e001800b0d8a0d9c1ec803f005200d40d981b9036e00644bb820b02b61efc15c87db041a1e1c3bd83b9032601da00ac00b07b2346c01f8003004a00540438cbf037225da00ac00b000600d468d80170096119400a803f00361164046805709f1009600180351a36005c0258465002a0f6400d8521165e2c741f3401787f62f6a00ac3d90d8a000c01a807d076e10b2005c003006a002c247801500c20db40348063002e00fc68c806707aa01e41f483ab00e1005e00580250006123c014800f08de005a012c0250052003c00a8003001600cc247802d0d0a040c2a38718805b000c247884300c211ec014800f1a3211dc1e6808f00a225f2012c00308de28aa00ac01b000e000c005848f0052003c01380150db2187c3148b9712f600a40078027002a1b6430f865b000611bc01240159326005401f80030016123c014800f004e11bc5cb862b12f20874067836717be0d1c0218994802b000c005848f0052003c2378015005a2544014800f0006123c237831b12f100b6013807f00921b641b4861f0c52196c5cb802d02721b94514402d9296009610e8054802b000c005848f003611bc515897e8017009400a8029001e000c2378a450f9e0024005836d00c621ac4c080410515009600d8007007e0054014800f0006002c017806106da013c68c8067079a2e7c4d180511352020411889b08017)) (q (ReplayFast.packedGroup 2 0x44007800d189e001c036861d0d3e000401a853b09de2aac2ec80750a762f44245847b102a23fc48180c7146a0e544768a390879001e0058001001200840068029001e001400d8003006a2db44798815102e23fc4818b0509860e5430e89090d3e004c23d80070a76031c2778aab1472277447640138052) (q (ReplayFast.packedGroup 1 0x2c008800700da187c32d800111e6241c0158af48003002c0048021001a00a40078005000223cc47f84c312110006001847b0052006c00280210016) (ReplayFast.packedGroup 0 0x42006c014800f001a313c002800308de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18902 : (runProg 6 (evenMask 217) (s18902,get4 s18902 0) p18902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h72 h80 h85 h98 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s18902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6010,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1065 u5 5) 21),(R u101 Z2311 101),(R u128 Z3308 128)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6717,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1350,Z2578,Z3574⟩,⟨⟨(R u16 Z576 16),(R (R Z7016 u44 44) u108 108),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1537,(R (R Z2777 u38 38) u56 56),Z4908⟩,⟨⟨(R Z772 u80 80),(R (R Z7549 u44 44) u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 Z1880 37),(R u121 Z2980 121),Z5261⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6114,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u24 Z1109 24),Z2361,Z3353⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z6758,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,(R u91 Z1389 91),Z2639,Z3665⟩,⟨⟨Z669,Z7059,Z669,Z669⟩,(R u91 Z1585 91),(R Z2829 u56 56),Z4955⟩,⟨⟨Z830,(R (R Z7819 u44 44) u108 108),Z830,Z830⟩,(R u104 (R u101 Z1985 101) 104),(R u57 Z3112 57),Z5366⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6266 u44 44) u108 108),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u24 Z1155 24),Z2417,Z3413⟩,⟨⟨Z480,Z6833,Z480,Z480⟩,(R u91 Z1430 91),Z2667,Z3811⟩,⟨⟨(R u16 Z686 16),(R (R Z7156 u44 44) u108 108),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u98 Z1753 98),(R u128 (R u104 Z2893 104) 128),Z5062⟩,⟨Z927,(R u121 Z2096 121),(R Z3181 u64 64),Z5452⟩⟩,⟨⟨⟨Z141,(R (R Z6634 u44 44) u108 108),Z141,Z141⟩,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R u57 Z2490 57),Z3496⟩,⟨⟨Z510,Z6881,Z510,Z510⟩,Z1504,Z2698,Z3866⟩,⟨⟨(R Z719 u80 80),Z7344,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1814 u97 97),(R u121 Z2941 121),Z5104⟩,⟨(R u91 Z982 91),Z2170,(R u128 Z3245 128),(R Z5713 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6016,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u24 (R u21 Z1096 21) 24),(R u101 Z2320 101),(R u128 Z3313 128)⟩,⟨⟨(R u72 Z284 72),Z6732,(R u72 Z284 72),(R u72 Z284 72)⟩,Z1358,(R u98 Z2583 98),Z3591⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7020 u44 44) u108 108),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1545,Z2781,Z4930⟩,⟨⟨(R u16 Z778 16),(R (R Z7712 u44 44) u108 108),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u101 Z1896 101),(R u57 (R u27 Z3012 27) 57),Z5318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6134,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1115,Z2368,Z3373⟩,⟨⟨Z406,(R (R Z6772 u44 44) u108 108),Z406,Z406⟩,(R u91 Z1393 91),Z2645,Z3742⟩,⟨⟨(R u16 Z673 16),Z7086,(R u16 Z673 16),(R u16 Z673 16)⟩,(R u91 Z1592 91),Z2847,Z4968⟩,⟨⟨(R u65 Z866 65),(R (R Z7824 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1995 101),(R u121 Z3137 121),(R Z5386 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6394,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1194,Z2427,Z3443⟩,⟨⟨Z491,Z6852,Z491,Z491⟩,(R u21 Z1467 21),Z2675,Z3818⟩,⟨⟨Z691,(R (R Z7208 u44 44) u108 108),Z691,Z691⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u128 (R u104 Z2902 104) 128),Z5075⟩,⟨Z933,(R u121 Z2109 121),(R u128 Z3195 128),Z5462⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6640 u44 44) u108 108),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u57 (R u27 Z1267 27) 57),(R u121 Z2525 121),Z3519⟩,⟨⟨(R u91 Z541 91),Z6911,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1509,(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨⟨Z724,(R (R Z7377 u44 44) u108 108),Z724,Z724⟩,Z1828,(R u121 Z2945 121),(R Z5111 u56 56)⟩,⟨(R u24 Z1002 24),(R Z2219 u108 108),Z3257,(R Z5783 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6030,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1100 21),Z2341,Z3317⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z6741 u44 44) u108 108),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 Z1380 91),(R u98 Z2587 98),Z3642⟩,⟨⟨(R Z642 u5 5),Z7042,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1550,(R Z2800 u102 102),Z4942⟩,⟨⟨(R u16 Z784 16),(R (R Z7716 u44 44) u108 108),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u101 Z1903 101),(R u121 (R u91 Z3040 91) 121),Z5327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6146,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1141,(R Z2379 u102 102),Z3380⟩,⟨⟨(R u65 Z434 65),Z6795,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1422 91),Z2650,Z3750⟩,⟨⟨Z677,(R (R Z7138 u44 44) u108 108),Z677,Z677⟩,Z1606,Z2855,(R Z5038 u56 56)⟩,⟨⟨Z906,(R (R Z7830 u44 44) u108 108),Z906,Z906⟩,(R u101 Z1999 101),(R u121 Z3144 121),(R Z5412 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6574 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1198 u85 85) u88 88),Z2432,Z3449⟩,⟨⟨Z499,(R (R Z6866 u44 44) u108 108),Z499,Z499⟩,(R Z1495 u85 85),Z2682,Z3824⟩,⟨⟨Z705,(R (R Z7258 u44 44) u108 108),Z705,Z705⟩,Z1786,(R u121 Z2933 121),(R Z5084 u56 56)⟩,⟨(R u91 Z964 91),(R u98 Z2148 98),(R u128 Z3200 128),Z5521⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z6648 u44 44) u108 108),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u121 (R u91 Z1295 91) 121),Z2548,Z3525⟩,⟨⟨(R u91 Z550 91),Z6948,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1515,(R u101 Z2732 101),Z4122⟩,⟨⟨(R u16 Z733 16),(R (R Z7381 u44 44) u108 108),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u98 Z1848 98),(R u57 Z2952 57),(R Z5144 u56 56)⟩,⟨Z1013,(R u37 Z2278 37),(R u128 Z3293 128),Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6086,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1105 21),(R Z2355 u38 38),Z3326⟩,⟨⟨(R u72 Z331 72),Z6750,(R u72 Z331 72),(R u72 Z331 72)⟩,(R u91 Z1384 91),Z2618,Z3651⟩,⟨⟨Z654,Z7050,Z654,Z654⟩,(R u27 Z1566 27),(R Z2805 u102 102),(R Z4948 u56 56)⟩,⟨⟨(R u16 Z796 16),(R (R Z7779 u44 44) u108 108),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u37 Z1971 37),(R u128 Z3089 128),Z5334⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1147 u88 88),Z2389,Z3386⟩,⟨⟨Z455,Z6801,Z455,Z455⟩,(R u91 Z1426 91),Z2657,Z3784⟩,⟨⟨(R u16 Z682 16),(R (R Z7152 u44 44) u108 108),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u128 Z1645 128),(R u128 Z2887 128),(R Z5051 u56 56)⟩,⟨Z918,(R u104 (R u72 Z2056 72) 104),Z3166,Z5431⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6588,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u24 Z1206 24),(R u104 Z2463 104),Z3488⟩,⟨⟨Z506,Z6875,Z506,Z506⟩,Z1500,Z2694,Z3835⟩,⟨⟨Z715,(R (R Z7275 u44 44) u108 108),Z715,Z715⟩,Z1799,(R u121 Z2937 121),Z5092⟩,⟨(R u91 Z973 91),(R u98 Z2161 98),Z3211,Z5587⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6690,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1330,(R u98 Z2570 98),Z3550⟩,⟨⟨(R u91 Z558 91),(R (R Z6985 u44 44) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1531,(R Z2748 u85 85),Z4904⟩,⟨⟨Z766,(R (R Z7532 u44 44) u108 108),Z766,Z766⟩,(R u104 (R u98 Z1857 98) 104),(R u121 Z2976 121),(R Z5187 u56 56)⟩,⟨(R Z1038 u88 88),(R u37 Z2294 37),(R u128 Z3300 128),Z5986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6013,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R Z1066 u5 5) 21),(R u101 Z2313 101),(R u128 Z3309 128)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z6724 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1355,(R u98 Z2579 98),Z3575⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7017 u44 44) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1539,(R Z2778 u38 38),Z4910⟩,⟨⟨(R Z773 u80 80),(R (R Z7550 u44 44) u108 108),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 Z1885 37),(R u121 Z2981 121),Z5313⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6116,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R u24 Z1110 24),Z2362,Z3355⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z6759,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,(R u91 Z1390 91),Z2641,Z3666⟩,⟨⟨Z670,(R (R Z7061 u44 44) u108 108),Z670,Z670⟩,(R u91 Z1586 91),(R Z2830 u56 56),Z4956⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7820 u44 44) u108 108),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u104 (R u101 Z1986 101) 104),(R u57 Z3118 57),Z5371⟩⟩,⟨⟨⟨Z88,(R (R Z6374 u44 44) u108 108),Z88,Z88⟩,(R u24 Z1158 24),Z2418,Z3415⟩,⟨⟨Z481,Z6835,Z481,Z481⟩,Z1447,(R Z2670 u56 56),Z3813⟩,⟨⟨(R u16 Z687 16),Z7168,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u98 Z1754 98),(R u128 Z2896 128),Z5066⟩,⟨Z930,(R u121 Z2100 121),(R u128 Z3186 128),Z5457⟩⟩,⟨⟨⟨Z161,(R (R Z6637 u44 44) u108 108),Z161,Z161⟩,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R u121 Z2516 121),Z3508⟩,⟨⟨Z511,(R (R Z6894 u44 44) u108 108),Z511,Z511⟩,Z1505,Z2699,Z3868⟩,⟨⟨(R Z720 u80 80),(R (R Z7346 u44 44) u108 108),(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1815 u97 97),(R u121 Z2942 121),Z5105⟩,⟨Z989,Z2185,(R u128 Z3246 128),(R Z5734 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6018,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u24 (R u21 Z1097 21) 24),(R u101 Z2322 101),(R u128 Z3314 128)⟩,⟨⟨(R u72 Z287 72),Z6734,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u27 Z1377 27),(R u98 Z2584 98),Z3603⟩,⟨⟨Z618,Z7023,Z618,Z618⟩,Z1546,Z2784,(R Z4933 u56 56)⟩,⟨⟨(R u16 Z780 16),(R (R Z7713 u44 44) u108 108),(R u16 Z780 16),(R u16 Z780 16)⟩,(R u101 Z1897 101),(R u57 (R u27 Z3014 27) 57),Z5319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6136,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1138,Z2374,Z3375⟩,⟨⟨(R u1 Z411 1),Z6773,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1398 27),Z2646,Z3746⟩,⟨⟨(R u16 Z674 16),(R (R Z7088 u44 44) u108 108),(R u16 Z674 16),(R u16 Z674 16)⟩,(R u91 Z1596 91),Z2852,Z5005⟩,⟨⟨(R Z878 u85 85),(R (R Z7825 u44 44) u108 108),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1996 101),(R u121 Z3138 121),(R Z5399 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6506 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1195 u85 85) u88 88),Z2429,Z3445⟩,⟨⟨Z492,(R (R Z6863 u44 44) u108 108),Z492,Z492⟩,Z1470,Z2676,Z3820⟩,⟨⟨Z702,Z7209,Z702,Z702⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u57 Z2929 57),Z5077⟩,⟨Z934,(R Z2112 u97 97),(R u128 Z3196 128),(R Z5469 u56 56)⟩⟩,⟨⟨⟨Z165,(R (R Z6642 u44 44) u108 108),Z165,Z165⟩,(R u57 (R u27 Z1270 27) 57),(R u121 Z2529 121),Z3521⟩,⟨⟨(R u91 Z544 91),Z6913,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1511,(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨⟨(R u16 Z725 16),(R (R Z7378 u44 44) u108 108),(R u16 Z725 16),(R u16 Z725 16)⟩,(R (R (R Z1839 u34 34) u40 40) u44 44),(R u57 Z2947 57),Z5116⟩,⟨Z1005,(R Z2220 u108 108),Z3263,(R Z5853 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6066,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1101 21),(R Z2351 u38 38),Z3318⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6743,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1381 91),Z2589,Z3644⟩,⟨⟨(R Z643 u5 5),Z7044,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1552,(R Z2802 u102 102),Z4945⟩,⟨⟨(R u16 Z787 16),(R (R Z7776 u44 44) u108 108),(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R u121 (R u91 Z3041 91) 121),Z5328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1142 u85 85) u88 88),(R Z2380 u102 102),Z3382⟩,⟨⟨(R u65 Z437 65),Z6797,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1423 91),Z2651,Z3756⟩,⟨⟨Z679,Z7140,Z679,Z679⟩,(R u24 (R u16 Z1614 16) 24),Z2856,(R Z5043 u56 56)⟩,⟨Z913,(R u101 Z2000 101),(R u121 Z3149 121),Z5420⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6575 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1199 u88 88),Z2433,Z3469⟩,⟨⟨Z501,(R (R Z6867 u44 44) u108 108),Z501,Z501⟩,Z1496,Z2686,Z3825⟩,⟨⟨Z706,(R (R Z7272 u44 44) u108 108),Z706,Z706⟩,Z1787,(R u121 Z2934 121),Z5089⟩,⟨(R u91 Z967 91),Z2150,Z3203,Z5535⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6658,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u121 (R u91 Z1296 91) 121),Z2554,Z3545⟩,⟨⟨(R u91 Z554 91),(R (R Z6952 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1518,(R u101 Z2734 101),(R Z4299 u56 56)⟩,⟨⟨Z739,Z7385,Z739,Z739⟩,(R u104 Z1851 104),(R u121 Z2973 121),(R Z5153 u56 56)⟩,⟨Z1031,(R u37 Z2281 37),(R u128 Z3294 128),Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6088,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 Z1106 24),Z2356,Z3341⟩,⟨⟨(R u72 Z332 72),Z6753,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u91 Z1385 91),Z2626,Z3660⟩,⟨⟨Z665,Z7051,Z665,Z665⟩,(R u27 Z1572 27),Z2806,Z4949⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z7780 u44 44) u108 108),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u37 Z1972 37),(R u128 Z3096 128),Z5335⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6162,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1148,Z2404,Z3388⟩,⟨⟨Z459,Z6804,Z459,Z459⟩,(R u91 Z1427 91),Z2661,Z3789⟩,⟨⟨(R u16 Z683 16),(R (R Z7153 u44 44) u108 108),(R u16 Z683 16),(R u16 Z683 16)⟩,(R (R Z1653 u80 80) u88 88),(R u104 Z2888 104),Z5057⟩,⟨Z922,(R u104 (R u72 Z2057 72) 104),Z3175,Z5432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6594,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u24 Z1212 24),(R u128 Z2464 128),Z3489⟩,⟨⟨Z507,Z6876,Z507,Z507⟩,Z1501,Z2695,Z3854⟩,⟨⟨Z716,(R (R Z7276 u44 44) u108 108),Z716,Z716⟩,Z1811,(R u121 Z2938 121),Z5095⟩,⟨(R u91 Z977 91),Z2162,(R Z3234 u64 64),Z5596⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6694,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1331,(R u98 Z2573 98),Z3551⟩,⟨⟨Z560,Z6986,Z560,Z560⟩,Z1533,Z2753,Z4905⟩,⟨⟨Z768,(R (R Z7546 u44 44) u108 108),Z768,Z768⟩,(R u98 Z1860 98),(R u121 Z2977 121),Z5193⟩,⟨(R Z1040 u88 88),(R u101 Z2304 101),(R u128 Z3301 128),Z5994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6014,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1067 u5 5) 21),(R u101 Z2316 101),(R u128 Z3311 128)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6726,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,Z1356,Z2580,Z3577⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7018 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1540,(R (R Z2779 u38 38) u56 56),Z4914⟩,⟨⟨(R Z774 u80 80),(R (R Z7698 u44 44) u108 108),(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2982 121),Z5314⟩⟩,⟨⟨⟨Z35,Z6126,Z35,Z35⟩,(R u24 Z1111 24),Z2365,Z3357⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z6760,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,(R u91 Z1391 91),Z2642,Z3668⟩,⟨⟨Z671,Z7063,Z671,Z671⟩,(R u91 Z1590 91),Z2839,(R Z4962 u56 56)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7821 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u104 (R u101 Z1987 101) 104),(R u121 Z3132 121),(R Z5378 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6376 u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1164 21),Z2420,Z3427⟩,⟨⟨Z486,Z6837,Z486,Z486⟩,(R u21 Z1455 21),(R Z2673 u56 56),Z3816⟩,⟨⟨Z688,(R (R Z7181 u44 44) u108 108),Z688,Z688⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u104 Z2897 104),(R Z5069 u56 56)⟩,⟨Z931,(R u121 Z2102 121),(R u128 Z3187 128),(R Z5460 u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6638 u44 44) u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R u121 Z2519 121),Z3509⟩,⟨⟨(R u27 Z518 27),Z6906,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1506,Z2700,Z3873⟩,⟨⟨(R Z721 u80 80),Z7350,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1817 u97 97),(R u121 Z2943 121),Z5107⟩,⟨(R u24 Z995 24),Z2207,(R u128 Z3247 128),(R Z5775 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6019,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u24 (R u21 Z1098 21) 24),Z2325,(R u128 Z3315 128)⟩,⟨⟨(R Z298 u102 102),Z6737,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u91 Z1378 91),Z2585,Z3613⟩,⟨⟨(R Z639 u5 5),Z7037,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1548,Z2792,Z4937⟩,⟨⟨(R u16 Z781 16),(R (R Z7714 u44 44) u108 108),(R u16 Z781 16),(R u16 Z781 16)⟩,(R u101 Z1901 101),(R u121 (R u91 Z3029 91) 121),Z5320⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6142 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1139,(R Z2376 u102 102),Z3376⟩,⟨⟨(R u1 Z417 1),Z6774,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1399 27),Z2647,Z3747⟩,⟨⟨(R u16 Z675 16),Z7090,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u91 Z1597 91),Z2853,Z5014⟩,⟨⟨Z883,(R (R Z7827 u44 44) u108 108),Z883,Z883⟩,(R u101 Z1997 101),(R u121 Z3142 121),(R Z5404 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6518,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1196 u85 85) u88 88),Z2430,Z3446⟩,⟨⟨Z495,(R (R Z6864 u44 44) u108 108),Z495,Z495⟩,Z1483,Z2677,Z3821⟩,⟨⟨Z703,(R (R Z7241 u44 44) u108 108),Z703,Z703⟩,Z1765,(R u121 Z2931 121),Z5079⟩,⟨Z935,Z2117,(R u128 Z3198 128),(R Z5490 u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6644 u44 44) u108 108),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u121 (R u91 Z1284 91) 121),(R Z2537 u97 97),Z3522⟩,⟨⟨(R u91 Z546 91),(R (R Z6925 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1512,(R u37 (R u21 Z2719 21) 37),Z3883⟩,⟨⟨(R u16 Z726 16),(R (R Z7379 u44 44) u108 108),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u104 (R u98 Z1845 98) 104),(R u57 Z2950 57),(R Z5134 u56 56)⟩,⟨(R u24 Z1007 24),(R Z2221 u108 108),(R u128 Z3291 128),(R Z5857 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6074 u44 44) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u21 Z1102 21),(R Z2353 u38 38),Z3321⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6744,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1382 91),Z2594,Z3645⟩,⟨⟨Z647,(R (R Z7046 u44 44) u108 108),Z647,Z647⟩,(R u27 Z1558 27),(R Z2803 u102 102),Z4946⟩,⟨⟨(R u16 Z789 16),(R (R Z7777 u44 44) u108 108),(R u16 Z789 16),(R u16 Z789 16)⟩,(R u37 Z1969 37),(R (R Z3075 u44 44) u64 64),Z5330⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6152,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R (R Z1144 u85 85) u88 88),(R Z2381 u102 102),Z3384⟩,⟨⟨(R u65 Z441 65),(R (R Z6799 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1424 91),Z2655,Z3757⟩,⟨⟨Z680,Z7142,Z680,Z680⟩,(R u24 (R u16 Z1620 16) 24),Z2857,Z5044⟩,⟨Z914,(R u104 Z2054 104),(R u121 Z3150 121),Z5424⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6576 u44 44) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u24 Z1202 24),Z2435,Z3470⟩,⟨⟨Z502,Z6870,Z502,Z502⟩,(R Z1498 u85 85),Z2688,Z3830⟩,⟨⟨Z707,(R (R Z7273 u44 44) u108 108),Z707,Z707⟩,Z1788,(R u121 Z2935 121),Z5090⟩,⟨(R u91 Z970 91),(R u98 Z2152 98),Z3204,Z5540⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6660,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1307,(R Z2565 u34 34),Z3546⟩,⟨⟨(R u91 Z555 91),Z6953,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1524,(R u101 Z2738 101),Z4314⟩,⟨⟨Z764,(R (R Z7515 u44 44) u108 108),Z764,Z764⟩,Z1854,(R u121 Z2974 121),(R Z5179 u56 56)⟩,⟨(R Z1036 u88 88),(R u37 Z2285 37),(R u128 Z3296 128),Z5962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 Z1107 24),Z2358,Z3351⟩,⟨⟨(R u72 Z334 72),Z6755,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u91 Z1387 91),Z2627,Z3661⟩,⟨⟨Z666,Z7054,Z666,Z666⟩,(R u91 Z1580 91),(R Z2827 u56 56),Z4952⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z7791,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u37 Z1973 37),(R Z3102 u108 108),Z5337⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6206 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u24 (R u21 Z1151 21) 24),Z2406,Z3390⟩,⟨⟨Z462,Z6830,Z462,Z462⟩,(R u91 Z1428 91),Z2662,Z3799⟩,⟨⟨(R u16 Z684 16),(R (R Z7154 u44 44) u108 108),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u128 Z2890 128),Z5059⟩,⟨Z924,(R u104 (R Z2058 u102 102) 104),Z3178,Z5441⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6630 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u24 (R Z1222 u8 8) 24),(R u128 (R u104 Z2469 104) 128),Z3491⟩,⟨⟨Z508,Z6878,Z508,Z508⟩,Z1502,Z2696,Z3859⟩,⟨⟨Z717,Z7279,Z717,Z717⟩,(R Z1812 u97 97),(R u121 Z2939 121),(R Z5098 u56 56)⟩,⟨(R u91 Z979 91),(R u98 Z2163 98),(R u128 Z3239 128),Z5606⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6702,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1345,Z2574,Z3564⟩,⟨⟨Z565,Z6989,Z565,Z565⟩,Z1534,(R (R Z2774 u38 38) u56 56),Z4906⟩,⟨⟨Z770,(R (R Z7547 u44 44) u108 108),Z770,Z770⟩,(R u104 Z1863 104),(R u121 Z2978 121),(R Z5204 u56 56)⟩,⟨(R Z1041 u88 88),(R u101 Z2307 101),(R u128 Z3302 128),(R (R Z6002 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6015,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1095,(R u101 Z2317 101),(R u128 Z3312 128)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z6727,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1357,(R u98 Z2581 98),Z3579⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7019 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1544,Z2780,(R Z4917 u56 56)⟩,⟨⟨(R Z775 u80 80),Z7701,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 Z1895 101),(R u57 (R u27 Z3003 27) 57),Z5316⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6128,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1114,Z2367,Z3372⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z6762,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,(R u91 Z1392 91),Z2644,Z3708⟩,⟨⟨(R u16 Z672 16),Z7084,(R u16 Z672 16),(R u16 Z672 16)⟩,(R u91 Z1591 91),Z2845,Z4963⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7823 u44 44) u108 108),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u104 (R u101 Z1988 101) 104),(R u121 Z3136 121),Z5381⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6390,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,Z2421,Z3441⟩,⟨⟨Z488,(R (R Z6849 u44 44) u108 108),Z488,Z488⟩,(R u21 Z1461 21),Z2674,Z3817⟩,⟨⟨Z689,Z7182,Z689,Z689⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u128 (R u104 Z2899 104) 128),Z5073⟩,⟨Z932,(R u121 Z2106 121),Z3194,Z5461⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6639 u44 44) u108 108),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u57 (R u27 Z1258 27) 57),(R u121 Z2523 121),Z3517⟩,⟨⟨Z534,(R (R Z6910 u44 44) u108 108),Z534,Z534⟩,Z1507,(R u37 Z2703 37),Z3875⟩,⟨⟨(R Z723 u80 80),(R (R Z7363 u44 44) u108 108),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1818,(R u121 Z2944 121),Z5110⟩,⟨(R u24 Z1001 24),(R Z2217 u108 108),Z3251,(R Z5779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6022,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u24 (R u21 Z1099 21) 24),Z2329,(R u128 Z3316 128)⟩,⟨⟨Z300,Z6739,Z300,Z300⟩,(R u91 Z1379 91),(R u98 Z2586 98),Z3620⟩,⟨⟨(R Z640 u5 5),Z7039,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1549,Z2797,Z4938⟩,⟨⟨(R u16 Z783 16),(R (R Z7715 u44 44) u108 108),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u101 Z1902 101),(R u121 (R u91 Z3038 91) 121),(R Z5323 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6144 u44 44) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1140,(R Z2377 u102 102),Z3378⟩,⟨⟨(R u1 Z424 1),Z6775,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1421 91),Z2649,Z3749⟩,⟨⟨Z676,(R (R Z7121 u44 44) u108 108),Z676,Z676⟩,(R u91 Z1598 91),Z2854,(R Z5017 u56 56)⟩,⟨⟨Z904,(R (R Z7828 u44 44) u108 108),Z904,Z904⟩,(R u101 Z1998 101),(R u121 Z3143 121),(R Z5408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6573 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1197 u85 85) u88 88),Z2431,Z3447⟩,⟨⟨Z496,(R (R Z6865 u44 44) u108 108),Z496,Z496⟩,(R Z1494 u85 85),Z2679,Z3823⟩,⟨⟨Z704,Z7242,Z704,Z704⟩,Z1773,(R u121 Z2932 121),Z5081⟩,⟨(R u27 Z945 27),(R (R Z2143 u34 34) u44 44),(R u128 Z3199 128),Z5510⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6646 u44 44) u108 108),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u121 (R u91 Z1293 91) 121),Z2541,Z3524⟩,⟨⟨(R u91 Z548 91),Z6926,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1513,(R u101 Z2729 101),Z3886⟩,⟨⟨(R u16 Z728 16),(R (R Z7380 u44 44) u108 108),(R u16 Z728 16),(R u16 Z728 16)⟩,(R u98 Z1847 98),(R u57 Z2951 57),Z5141⟩,⟨(R u24 Z1008 24),Z2276,(R u128 Z3292 128),(R Z5863 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6076 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1104 21),(R Z2354 u38 38),Z3325⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6746,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1383 91),Z2600,Z3649⟩,⟨⟨Z648,Z7049,Z648,Z648⟩,(R u27 Z1560 27),(R Z2804 u102 102),Z4947⟩,⟨⟨(R u16 Z793 16),(R (R Z7778 u44 44) u108 108),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u37 Z1970 37),(R Z3076 u44 44),Z5333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6154,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1145 u85 85) u88 88),Z2382,Z3385⟩,⟨⟨(R u65 Z450 65),Z6800,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1425 91),Z2656,Z3775⟩,⟨⟨Z681,Z7143,Z681,Z681⟩,(R u24 (R u16 Z1623 16) 24),Z2858,(R Z5047 u56 56)⟩,⟨Z916,(R u104 (R u72 Z2055 72) 104),Z3158,Z5426⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6586,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u24 Z1203 24),(R u16 Z2439 16),Z3472⟩,⟨⟨Z504,Z6874,Z504,Z504⟩,(R Z1499 u85 85),Z2693,Z3833⟩,⟨⟨Z714,(R (R Z7274 u44 44) u108 108),Z714,Z714⟩,Z1789,(R u121 Z2936 121),Z5091⟩,⟨(R u91 Z971 91),(R u98 Z2160 98),Z3209,(R Z5547 u56 56)⟩⟩,⟨⟨⟨Z191,Z6676,Z191,Z191⟩,Z1324,Z2568,Z3547⟩,⟨⟨(R u91 Z557 91),Z6956,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1526,(R u101 Z2740 101),Z4323⟩,⟨⟨Z765,Z7519,Z765,Z765⟩,(R u104 (R u98 Z1856 98) 104),(R u121 Z2975 121),(R Z5183 u56 56)⟩,⟨(R Z1037 u88 88),(R u37 Z2291 37),(R u128 Z3299 128),Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u24 Z1108 24),Z2359,Z3352⟩,⟨⟨Z352,(R (R Z6757 u44 44) u108 108),Z352,Z352⟩,(R u91 Z1388 91),Z2632,Z3663⟩,⟨⟨Z668,Z7057,Z668,Z668⟩,(R u91 Z1584 91),(R Z2828 u56 56),Z4953⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z7818 u44 44) u108 108),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u37 Z1974 37),(R u57 Z3106 57),Z5352⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z6208 u44 44) u108 108),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u24 (R u21 Z1152 21) 24),Z2412,Z3412⟩,⟨⟨Z475,(R (R Z6832 u44 44) u108 108),Z475,Z475⟩,(R u91 Z1429 91),Z2663,Z3810⟩,⟨⟨(R u16 Z685 16),(R (R Z7155 u44 44) u108 108),(R u16 Z685 16),(R u16 Z685 16)⟩,(R u98 Z1752 98),(R u104 Z2891 104),Z5060⟩,⟨Z925,(R u121 Z2093 121),(R Z3180 u64 64),Z5443⟩⟩,⟨⟨⟨Z139,(R (R Z6632 u44 44) u108 108),Z139,Z139⟩,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R u128 (R u104 Z2475 104) 128),Z3495⟩,⟨⟨Z509,Z6879,Z509,Z509⟩,Z1503,Z2697,Z3861⟩,⟨⟨(R Z718 u80 80),(R (R Z7313 u44 44) u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1813 u97 97),(R u121 Z2940 121),Z5102⟩,⟨(R u91 Z980 91),(R Z2166 u108 108),(R u128 Z3240 128),Z5661⟩⟩,⟨⟨⟨Z247,Z6704,Z247,Z247⟩,Z1347,(R u98 Z2577 98),Z3572⟩,⟨⟨(R u16 Z570 16),(R (R Z7002 u44 44) u108 108),(R u16 Z570 16),(R u16 Z570 16)⟩,Z1535,(R (R Z2776 u38 38) u56 56),Z4907⟩,⟨⟨(R Z771 u80 80),(R (R Z7548 u44 44) u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 Z1879 37),(R u121 Z2979 121),Z5208⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u101 Z2310 101),(R u128 Z3305 128),(R (R Z6004 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18902 ok18902)
