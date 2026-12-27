import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s22097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870336271843392) (lf 57349) (lf 57349)) (node (lf 106114751766697) (lf 891790796914212878) (lf 106114751766697) (lf 106114751766697)) (lf 6376087579) (lf 139104664527037)) (node (node (lf 221203) (lf 864793392700719162) (lf 221203) (lf 221203)) (node (lf 9224227824150620029082) (lf 8707863092075386617892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15772459235) (lf 3326223)) (node (node (lf 6375596047) (lf 7084387492795500675124) (lf 6375596047) (lf 6375596047)) (node (lf 869299194305118384) (lf 8191345268403510935620) (lf 869299194305118384) (lf 869299194305118384)) (lf 59930565189677) (lf 3178845)) (node (node (lf 11879653541) (lf 1153018270220443696) (lf 11879653541) (lf 11879653541)) (lf 16040845519) (lf 8121131093) (lf 878294296783290396))) (node (node (node (lf 303109) (lf 963886881576763476) (lf 303109) (lf 303109)) (node (lf 4094074917) (lf 8191147086930162090010) (lf 4094074917) (lf 4094074917)) (lf 53332555767837) (lf 141304358887615)) (node (node (lf 5838675991) (lf 6420178592157042720796) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 8781532981377116962864) (lf 68723570810925) (lf 68723570810925)) (lf 130307497435301) (lf 3178789)) (node (node (lf 6510092319) (lf 9150620998433449492552) (lf 6510092319) (lf 6510092319)) (node (lf 11953940559313576148996) (lf 9445732873716808532038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449927727) (lf 3391859)) (node (node (lf 7315365933) (lf 107764152664132) (lf 7315365933) (lf 7315365933)) (lf 7852433477) (lf 16443416757) (lf 1026927928028200990))) (node (node (node (lf 10268844167) (lf 1035953271707844708) (lf 10268844167) (lf 10268844167)) (node (lf 1466519) (lf 999883785980477466) (lf 1466519) (lf 1466519)) (lf 1135028616763703452) (lf 8658034753)) (node (node (lf 10404368998033204142098) (lf 7379472335485979164702) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905906333) (lf 9445723854422925869104) (lf 139100905906333) (lf 139100905906333)) (lf 1108016365720846534) (lf 3408183)) (node (node (lf 55528894308389) (lf 891811142845382682) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 9445804944504986124382) (lf 4899528773) (lf 4899528773)) (lf 909393) (lf 3441023)) (node (node (lf 3288719375) (lf 135804584968272) (lf 3288719375) (lf 3288719375)) (lf 14967038151) (lf 8523833451) (lf 878304193461829676))) (node (node (node (lf 1409180) (lf 783713206245113886) (lf 1409180) (lf 1409180)) (node (lf 12416622745) (lf 7305757420083579682852) (lf 12416622745) (lf 12416622745)) (lf 1843297) (lf 1157564759124213952)) (node (node (lf 4093878299) (lf 7084333445201925619756) (lf 4093878299) (lf 4093878299)) (node (lf 12819325087) (lf 1071960072789819452) (lf 12819325087) (lf 12819325087)) (lf 8121000009) (lf 3162439)) (node (node (lf 1026919682631049378) (lf 846775148047990832) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1925339) (lf 2023669) (lf 136352529252472)) (node (node (lf 1071961176731410574) (lf 8707601871202370748430) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14295834777) (lf 114852675792889672658288700) (lf 954870335466537012)))) (node (node (node (node (lf 286727) (lf 1035935129564659776) (lf 286727) (lf 286727)) (node (lf 797232803100295312) (lf 1071934784022380558) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832853203) (lf 9445872513900345000124)) (node (node (lf 945853788618670227) (lf 1135012668878323776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738222026805) (lf 7305757426680649449520) (lf 35738222026805) (lf 35738222026805)) (lf 8634112179769926238370) (lf 3293461)) (node (node (lf 122606218076303) (lf 8265006135112823734324) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231119024) (lf 8781650085962545086532) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8389500973) (lf 3342685)) (node (node (lf 3959808045) (lf 882808893070671932) (lf 3959808045) (lf 3959808045)) (lf 1513262256791076936) (lf 8389566517) (lf 900827138327379996))) (node (node (node (lf 1543626759) (lf 1117009268907638868) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 7231970438291049119770) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 105181121531399715726983196) (lf 9408965512754617893054)) (node (node (lf 10671546515) (lf 7084333436405832597532) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187757) (lf 8191246178216592326704) (lf 106115557187757) (lf 106115557187757)) (lf 1062975421309026468) (lf 3309861)) (node (node (lf 6510092313) (lf 9372063005305799114848) (lf 6510092313) (lf 6510092313)) (node (lf 125357748953282) (lf 1062970465587003472) (lf 125357748953282) (lf 125357748953282)) (lf 131407411994799) (lf 3408249)) (node (node (lf 103915728511141) (lf 999906881429028932) (lf 103915728511141) (lf 103915728511141)) (lf 121510330785989) (lf 974935) (lf 878296496611885096))) (node (node (node (lf 13490135185) (lf 1117019164512288870) (lf 13490135185) (lf 13490135185)) (node (lf 1368215) (lf 8707854079378573721626) (lf 1368215) (lf 1368215)) (lf 53332690001951) (lf 141304359002337)) (node (node (lf 87421711769747) (lf 7084360459103108497438) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 8781713125362212110384) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 3277117)) (node (node (lf 88255274414894044026257412) (lf 1062947928685772826) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13490512069) (lf 1056877) (lf 107212988088350)) (node (node (lf 61026184060943) (lf 140749501890640) (lf 61026184060943) (lf 61026184060943)) (lf 16711868629) (lf 16980599003) (lf 1116999921515298860))) (node (node (node (lf 1216014783430770703) (lf 1026907586123563038) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711688377) (lf 8191237164420267802660) (lf 16711688377) (lf 16711688377)) (lf 8657838175) (lf 3195139)) (node (node (lf 6241624093) (lf 9297942734051098345516) (lf 6241624093) (lf 6241624093)) (node (lf 17114325151) (lf 8781713131959281877052) (lf 17114325151) (lf 17114325151)) (lf 598057) (lf 3260747)) (node (node (lf 11745435815) (lf 891811144321777712) (lf 11745435815) (lf 11745435815)) (lf 6376005711) (lf 2007219) (lf 878288798956634136)) (node (node (lf 35737416622121) (lf 792711605111881742) (lf 35737416622121) (lf 35737416622121)) (lf 16711950489) (lf 141304224768221) (lf 1116999922052169780)))) (node (node (node (node (lf 9518817198302440767492) (lf 954873085252239432) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 483379) (lf 6493992588950267789338) (lf 483379) (lf 483379)) (lf 16846151899) (lf 2089087)) (node (node (lf 5704491033) (lf 1135030261064368224) (lf 5704491033) (lf 5704491033)) (node (lf 33539064504365) (lf 8707709976285125509168) (lf 33539064504365) (lf 33539064504365)) (lf 6778560549) (lf 3277083)) (node (node (lf 999886538786652302) (lf 9298059832039456702516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 999907975236288582) (lf 1614019) (lf 1614019)) (lf 138554371817700) (lf 3342687)) (node (node (lf 1342130966965354530) (lf 103366106153020) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14698586323) (lf 16712114405) (lf 1035935127148740636))) (node (node (node (lf 1237127) (lf 1035945575126450262) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123072213014) (lf 8117450182627737239578) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139103053766813) (lf 8658083961)) (node (node (lf 7895918115861830975622) (lf 8264952078723155656732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021037) (lf 990888681219424304) (lf 139100906021037) (lf 139100906021037)) (lf 1892455) (lf 3244331)) (node (node (lf 1297089473536049176) (lf 135799216144398) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 98531217785703672605851654) (lf 1071978764487606352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1076488969238724782) (lf 3187075)) (node (node (lf 130304812916909) (lf 1071964475467087940) (lf 130304812916909) (lf 130304812916909)) (lf 134705007206597) (lf 2023639) (lf 900827139132686376))) (node (node (node (lf 109962438246534) (lf 1144050657881211000) (lf 109962438246534) (lf 109962438246534)) (node (lf 4362543157) (lf 7231916400593078714404) (lf 4362543157) (lf 4362543157)) (lf 105785658228184424664121374) (lf 141304358772929)) (node (node (lf 981871590655615122) (lf 8265042151815214858270) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523358271) (lf 8707746011679214305340) (lf 8523358271) (lf 8523358271)) (lf 991335) (lf 3522881)) (node (node (lf 125906229436579) (lf 1112485875990003748) (lf 125906229436579) (lf 125906229436579)) (lf 876623) (lf 8657936433) (lf 107214464483380)) (node (node (lf 131403519221927) (lf 6493947546356924235790) (lf 131403519221927) (lf 131403519221927)) (lf 15101255833) (lf 17114816699) (lf 1026927929101942830))) (node (node (node (lf 927828394321764486) (lf 864786795630952494) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9150449853405299277976) (lf 9445624768634053771300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15101321437) (lf 3326211)) (node (node (lf 121508719730843) (lf 8264952087519248678956) (lf 121508719730843) (lf 121508719730843)) (node (lf 8657575997) (lf 8191246189211708604484) (lf 8657575997) (lf 8657575997)) (lf 893035) (lf 3211601)) (node (node (lf 15503515811) (lf 990890336124108848) (lf 15503515811) (lf 15503515811)) (lf 7449731143) (lf 2056403) (lf 900827138058944536)) (node (node (lf 4362477613) (lf 8781442890692871716878) (lf 4362477613) (lf 4362477613)) (lf 1117015867253227672) (lf 139105067049149) (lf 900827140340645946)))) (node (node (node (node (lf 1335443) (lf 1035937878545055816) (lf 1335443) (lf 1335443)) (node (lf 1532083) (lf 7231916395095520575514) (lf 1532083) (lf 1532083)) (lf 9224371956933029675162) (lf 141304358985967)) (node (node (lf 10182981046451145162756) (lf 7379508360984463310872) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35738221977645) (lf 882802289357127728) (lf 35738221977645) (lf 35738221977645)) (lf 130307497681061) (lf 3211553)) (node (node (lf 2080612377) (lf 9371954901322555981888) (lf 2080612377) (lf 2080612377)) (node (lf 1613893) (lf 8191345269503022563398) (lf 1613893) (lf 1613893)) (lf 138554371768492) (lf 3309933)) (node (node (lf 4094042157) (lf 1112518862949941308) (lf 4094042157) (lf 4094042157)) (lf 14698569875) (lf 16980549845) (lf 878300893987373086))) (node (node (node (lf 11208351879) (lf 1035951072684589152) (lf 11208351879) (lf 11208351879)) (node (lf 1515671) (lf 891797393983979546) (lf 1515671) (lf 1515671)) (lf 139103053717661) (lf 8658067577)) (node (node (lf 1253527) (lf 8265042150715703230492) (lf 1253527) (lf 1253527)) (node (lf 106115557073053) (lf 1153018270220681264) (lf 106115557073053) (lf 106115557073053)) (lf 7449927719) (lf 3178801)) (node (node (lf 11208532131) (lf 806241100657721370) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 8707863122861712195676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8657952877) (lf 3441021)) (node (node (lf 15906218149) (lf 999907980940656710) (lf 15906218149) (lf 15906218149)) (lf 52232641372183) (lf 17249018041) (lf 1116999921246863400))) (node (node (node (lf 11544002704) (lf 711654512695427100) (lf 11544002704) (lf 11544002704)) (node (lf 8120705081) (lf 8191147092427720228900) (lf 8120705081) (lf 8120705081)) (lf 9371954918371161194702) (lf 141303956119745)) (node (node (lf 1286173) (lf 9150611973642008690728) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 8707755018878469062716) (lf 12953575599) (lf 12953575599)) (lf 6912811049) (lf 3227973)) (node (node (lf 125906229502117) (lf 135800692539428) (lf 125906229502117) (lf 125906229502117)) (lf 1794255) (lf 663601) (lf 117660831580246)) (node (node (lf 131403384938639) (lf 7231862345302922264590) (lf 131403384938639) (lf 131403384938639)) (lf 15101239497) (lf 70926889361469) (lf 1144021519413788718))) (node (node (node (lf 11879456911) (lf 954862086713409588) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665754) (lf 1071946878650286116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140752589668572) (lf 3211535)) (node (node (lf 2080595983) (lf 9297996777246626889772) (lf 2080595983) (lf 2080595983)) (node (lf 141300197744817) (lf 999906875724660804) (lf 141300197744817) (lf 141300197744817)) (lf 16846266603) (lf 3375445)) (node (node (lf 1384489) (lf 1062947930162167856) (lf 1384489) (lf 1384489)) (lf 7449731087) (lf 1728691) (lf 1035935126880305176)) (node (node (lf 106114751783085) (lf 8707709957593427836942) (lf 106114751783085) (lf 106114751783085)) (lf 1794139) (lf 141304224653533) (lf 1035935129162006586))))) (node (node (node (node (node (lf 155653) (lf 963877535526600768) (lf 155653) (lf 155653)) (node (lf 97318390276241) (lf 990869989521752078) (lf 97318390276241) (lf 97318390276241)) (lf 6107586587) (lf 139104664395965)) (node (node (lf 679955) (lf 1008908580776837178) (lf 679955) (lf 679955)) (node (lf 1126003273486450842) (lf 8781713118765142343716) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15772475619) (lf 3195157)) (node (node (lf 52228882915343) (lf 8264979113515059462196) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933595545776) (lf 8707854102468317904964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792478765) (lf 3195229)) (node (node (lf 12416524453) (lf 1153019922709741616) (lf 12416524453) (lf 12416524453)) (lf 14966972559) (lf 8121131061) (lf 783712101566103580))) (node (node (node (lf 565253) (lf 1008922877850550356) (lf 565253) (lf 565253)) (node (lf 93091568025198314593337380) (lf 8707655920994969059354) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 68725987057693) (lf 140204578824383)) (node (node (lf 5838725143) (lf 7379409283991684235292) (lf 5838725143) (lf 5838725143)) (node (lf 95507501207548606221221916) (lf 9445615768031868780592) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 134705543946405) (lf 3195173)) (node (node (lf 4362313753) (lf 8412724220483030745172) (lf 4362313753) (lf 4362313753)) (node (lf 97926681115941660810297348) (lf 8781713137456840015942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523735087) (lf 3539315)) (node (node (lf 33538393350181) (lf 135802840023108) (lf 33538393350181) (lf 33538393350181)) (lf 12544308438262509879364) (lf 991351) (lf 1116999920575774750))) (node (node (node (lf 11342585991) (lf 1117018065000661092) (lf 11342585991) (lf 11342585991)) (node (lf 1564839) (lf 1062934181703188506) (lf 1564839) (lf 1564839)) (lf 1135030266232471708) (lf 70926620958785)) (node (node (lf 10404369013426501156891) (lf 8412490003615593103390) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808194401697964) (lf 8707863098672456384560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1108016365720846502) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 98416626106394) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 9445804952201567518828) (lf 5436416071) (lf 5436416071)) (lf 909361) (lf 3539327)) (node (node (lf 7449485359) (lf 129754385449040) (lf 7449485359) (lf 7449485359)) (lf 14430036119) (lf 8255135803) (lf 878307491996762156))) (node (node (node (lf 1171471) (lf 810734804009386014) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 846766895268331556) (lf 16711622837) (lf 16711622837)) (lf 53332690051153) (lf 1157564758855778496)) (node (node (lf 6241361947) (lf 7822203208151649861676) (lf 6241361947) (lf 6241361947)) (node (lf 17114325179) (lf 1153024867290447932) (lf 17114325179) (lf 17114325179)) (lf 6778593321) (lf 3227975)) (node (node (lf 1026919682631073957) (lf 846773494955343920) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 128657491869890) (lf 2056437) (lf 138551552508028)) (node (node (lf 8781505959783715618958) (lf 6936768483318561112078) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711852185) (lf 114852675792889672121417788) (lf 1008913530995081268)))) (node (node (node (node (lf 548871) (lf 1116999922857476160) (lf 548871) (lf 548871)) (node (lf 864788446912512144) (lf 1152999578523009038) (lf 864788446912512144) (lf 864788446912512144)) (lf 16846135515) (lf 9445872513899808129212)) (node (node (lf 1946361875) (lf 1008916277358231624) (lf 1946361875) (lf 1946361875)) (node (lf 35738222026797) (lf 846773492338098224) (lf 35738222026797) (lf 35738222026797)) (lf 1876069) (lf 3162395)) (node (node (lf 122606218043535) (lf 9298023803242437673012) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620096901296) (lf 8781713136357328388164) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13429788191944845590572) (lf 3162463)) (node (node (lf 1342104577880981538) (lf 1112496872717058108) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 5839167571) (lf 7852564565) (lf 954870333855924252))) (node (node (node (lf 2617368583) (lf 1135023667417153620) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675520925874) (lf 846761397710192666) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 12839492374438441861148) (lf 2105473)) (node (node (lf 14429642899) (lf 6862999529118679597084) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187741) (lf 8707755012281399296048) (lf 106115557187741) (lf 106115557187741)) (lf 1099004218327990436) (lf 3326245)) (node (node (lf 1297071879068287000) (lf 9150621013826612281444) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 125358554259650) (lf 1071977664975962192) (lf 125358554259650) (lf 125358554259650)) (lf 140203773452463) (lf 3424633)) (node (node (lf 11879686309) (lf 1112511166905303108) (lf 11879686309) (lf 11879686309)) (lf 14832804037) (lf 2040055) (lf 878297596123529256))) (node (node (node (lf 13490266257) (lf 1135033563021803622) (lf 13490266257) (lf 13490266257)) (node (lf 2023591) (lf 8707863086577828479002) (lf 2023591) (lf 2023591)) (lf 69825498701855) (lf 141304359002305)) (node (node (lf 102815008792731) (lf 7379508364282998194206) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 9445804919216218685488) (lf 4362592315) (lf 4362592315)) (lf 843877) (lf 3350935)) (node (node (lf 88255274414894044227608580) (lf 1071955127940530202) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1646791) (lf 893009) (lf 107213659177000)) (node (node (lf 3154436111) (lf 140754065293392) (lf 3154436111) (lf 3154436111)) (lf 14430150809) (lf 16980598971) (lf 1135014320024813612))) (node (node (node (lf 9961593105864873598982) (lf 810742500590780460) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416524441) (lf 8707745998485074772004) (lf 12416524441) (lf 12416524441)) (lf 6510321745) (lf 3227907)) (node (node (lf 6241624093) (lf 9371729710346070769708) (lf 6241624093) (lf 6241624093)) (node (lf 1581121) (lf 9445795918614033694780) (lf 1581121) (lf 1581121)) (lf 8120770601) (lf 3293515)) (node (node (lf 11342766215) (lf 1112497971423395888) (lf 11342766215) (lf 11342766215)) (lf 7449747535) (lf 2056439) (lf 878294296514854936)) (node (node (lf 3288719401) (lf 8117360104038119899150) (lf 3288719401) (lf 3288719401)) (lf 16711753881) (lf 141304224768189) (lf 1135014320561684532)))) (node (node (node (node (lf 1204359) (lf 963880284506996808) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 738675006653104154) (lf 417827) (lf 417827)) (lf 14967070875) (lf 70927023726687)) (node (node (lf 5704687641) (lf 1035953268285292644) (lf 5704687641) (lf 5704687641)) (node (lf 33539064504349) (lf 8781496952580097933360) (lf 33539064504349) (lf 33539064504349)) (lf 64328745918533) (lf 3293467)) (node (node (lf 999903581552459926) (lf 8265006138411358617658) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 1062958370958999622) (lf 1630403) (lf 1630403)) (lf 130307833233580) (lf 3178861)) (node (node (lf 1342130966965370914) (lf 103362079621180) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 14295916691) (lf 16712114389) (lf 1116999920441557020))) (node (node (node (lf 1368199) (lf 1135024766928781398) (lf 1368199) (lf 1368199)) (node (lf 1515699) (lf 8191237158922709663770) (lf 1515699) (lf 1515699)) (lf 139103322218709) (lf 70927023808577)) (node (node (lf 1253401) (lf 8264979100320919928860) (lf 1253401) (lf 1253401)) (node (lf 139100906021021) (lf 999895880608383024) (lf 139100906021021) (lf 139100906021021)) (lf 7449927779) (lf 3260715)) (node (node (lf 1297089473536032792) (lf 1062947927880466446) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8486466157489772093634) (lf 1153043558988234832) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1144045712696787118) (lf 3219847)) (node (node (lf 15906250925) (lf 1112519962998456388) (lf 15906250925) (lf 15906250925)) (lf 1098999269653364932) (lf 13872528070710259515448) (lf 954870334661230632))) (node (node (node (lf 109962438312070) (lf 1144052856904466556) (lf 109962438312070) (lf 109962438312070)) (node (lf 8120639541) (lf 7305703376888051138596) (lf 8120639541) (lf 8120639541)) (lf 105785658223678075989245982) (lf 141304224751841)) (node (node (lf 981886983952629915) (lf 8412616109902717845544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 8781532987974186729532) (lf 4228243487) (lf 4228243487)) (lf 843849) (lf 3547567)) (node (node (lf 99517413531813) (lf 846775147242684452) (lf 99517413531813) (lf 99517413531813)) (lf 876635) (lf 7315529777) (lf 107214867136570)) (node (node (lf 105015240155279) (lf 693632413309550606) (lf 105015240155279) (lf 105015240155279)) (lf 16711868617) (lf 9372081034554964132026) (lf 1035935128356700206))) (node (node (node (lf 927837190414786694) (lf 837768496401563700) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 990882084149657636) (lf 1531963) (lf 1531963)) (lf 141302345490653) (lf 3547567)) (node (node (lf 14832607389) (lf 9297969755648862617644) (lf 14832607389) (lf 14832607389)) (node (lf 8657575985) (lf 8707755023276515573828) (lf 8657575985) (lf 8657575985)) (lf 909419) (lf 3244369)) (node (node (lf 11745419399) (lf 1112510066051481648) (lf 11745419399) (lf 11745419399)) (lf 5302181903) (lf 2056371) (lf 954870333587488792)) (node (node (lf 4362477609) (lf 9445525677347623534606) (lf 4362477609) (lf 4362477609)) (lf 1117010369560772760) (lf 141304224719085) (lf 954870335869190202)))) (node (node (node (node (lf 1597587) (lf 1117002671837872200) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 7305703371390492999706) (lf 1466531) (lf 1466531)) (lf 1810525) (lf 141304358985951)) (node (node (lf 10182981059645553180690) (lf 9150395792063801491480) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 35738221977629) (lf 8117450194722365145136) (lf 35738221977629) (lf 35738221977629)) (lf 125909316706469) (lf 3277089)) (node (node (lf 6509813789) (lf 9372062987713613070400) (lf 6509813789) (lf 6509813789)) (node (lf 55531042054213) (lf 8707854103567829532742) (lf 55531042054213) (lf 55531042054213)) (lf 8523735147) (lf 3342701)) (node (node (lf 7315267629) (lf 891820483057057843) (lf 7315267629) (lf 7315267629)) (lf 8043744303020015894674) (lf 16980549813) (lf 900827138461597726))) (node (node (node (lf 13355835527) (lf 1117015865977405536) (lf 13355835527) (lf 13355835527)) (node (lf 2023609) (lf 8117459189826991996954) (lf 2023609) (lf 2023609)) (lf 1135030266232520916) (lf 8658067553)) (node (node (lf 1515673) (lf 8412724189696705167388) (lf 1515673) (lf 1515673)) (node (lf 139101174472877) (lf 8191345257408394657840) (lf 139101174472877) (lf 139101174472877)) (lf 6912794663) (lf 3211569)) (node (node (lf 15235063971) (lf 1112485875318915098) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 9445732885811436437596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449976913) (lf 3539325)) (node (node (lf 15906349229) (lf 1062958375723958342) (lf 15906349229) (lf 15906349229)) (lf 12618104422856248672278) (lf 1153058410315284664) (lf 1135014319756378152))) (node (node (node (lf 1278096) (lf 810733704497758236) (lf 1278096) (lf 1278096)) (node (lf 8120639513) (lf 8707655926492527198244) (lf 8120639513) (lf 8120639513)) (lf 8265145767599913156766) (lf 1157564759124410592)) (node (node (lf 237595) (lf 9150620980841263448104) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 990895278289190972) (lf 12953575583) (lf 12953575583)) (lf 991333) (lf 3260741)) (node (node (lf 810742502202319010) (lf 1062947929356861476) (lf 810742502202319010) (lf 810742502202319010)) (lf 1925327) (lf 8657707057) (lf 123158389719136)) (node (node (lf 855780697969049742) (lf 738668409583337486) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711950549) (lf 68726792364093) (lf 878304193998700596))) (node (node (node (lf 11879456911) (lf 1008905282241953844) (lf 11879456911) (lf 11879456911)) (node (lf 138001528627387) (lf 1153011673150914596) (lf 138001528627387) (lf 138001528627387)) (lf 6778806307) (lf 3244303)) (node (node (lf 6375596059) (lf 8265006130714777223212) (lf 6375596059) (lf 6375596059)) (node (lf 141300197728441) (lf 1062957271447371844) (lf 141300197728441) (lf 141300197728441)) (lf 16040943843) (lf 3359063)) (node (node (lf 3288670245) (lf 1062946277069520944) (lf 3288670245) (lf 3288670245)) (lf 14966972615) (lf 9224480056518695862450) (lf 1116999920173121560)) (node (node (lf 106114751783081) (lf 882783597659455502) (lf 106114751783081) (lf 106114751783081)) (lf 6376104027) (lf 141304224653501) (lf 1116999922454822970))))) (node (node (node (node (node (lf 286725) (lf 1008913531800387648) (lf 286725) (lf 286725)) (node (lf 106114751766673) (lf 999877188910710798) (lf 106114751766673) (lf 106114751766673)) (lf 8255135771) (lf 139104127525053)) (node (node (lf 14161207443) (lf 900825488254632000) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 9445795905419894161444) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15504007331) (lf 3227925)) (node (node (lf 87421577519247) (lf 7379562419573154644020) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151800) (lf 8781641078763290329156) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8389501029) (lf 3277149)) (node (node (lf 12416589993) (lf 1153018270221000752) (lf 12416589993) (lf 12416589993)) (lf 16040714383) (lf 8389566565) (lf 878300893853155356))) (node (node (node (lf 4630814725) (lf 1026937276360065108) (lf 4630814725) (lf 4630814725)) (node (lf 134702859460773) (lf 8781442897289941483546) (lf 134702859460773) (lf 134702859460773)) (lf 68725718556701) (lf 9445881521099734106302)) (node (node (lf 10671562903) (lf 8264852999531353325596) (lf 10671562903) (lf 10671562903)) (node (lf 95509714830349899516968988) (lf 891809488611885104) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1099008066820260036) (lf 3227941)) (node (node (lf 6509797401) (lf 9298185950421209350228) (lf 6509797401) (lf 6509797401)) (node (lf 11953940565910645915652) (lf 9445795924111591833670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 69826438324271) (lf 3252619)) (node (node (lf 59926672416805) (lf 990899676335603763) (lf 59926672416805) (lf 59926672416805)) (lf 14832804051) (lf 1040503) (lf 1135014319085289502))) (node (node (node (lf 13490069639) (lf 1135032463510175844) (lf 13490069639) (lf 13490069639)) (node (lf 1564823) (lf 1071941381092147226) (lf 1564823) (lf 1564823)) (lf 1826911) (lf 8657838145)) (node (node (lf 10404369013426366930962) (lf 8264925058224903012382) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401697948) (lf 8781650074967428808752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1108012517094375590) (lf 3522871)) (node (node (lf 88255274414894044227608610) (lf 135800021450778) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 5436416069) (lf 8657952849) (lf 107212585435160)) (node (node (lf 26941189316623) (lf 135805524607056) (lf 26941189316623) (lf 26941189316623)) (lf 9076798001593970114710) (lf 17114833147) (lf 900827139401121836))) (node (node (node (lf 1216014782356905990) (lf 837756401773658142) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953526441) (lf 8707709969688055742500) (lf 12953526441) (lf 12953526441)) (lf 6510338141) (lf 1157563659344150720)) (node (node (lf 499741) (lf 8264925065921484406828) (lf 499741) (lf 499741)) (node (lf 12819226783) (lf 8707854098070271393852) (lf 12819226783) (lf 12819226783)) (lf 991305) (lf 3162443)) (node (node (lf 6912598055) (lf 1112492473865175088) (lf 6912598055) (lf 6912598055)) (lf 1695823) (lf 2007267) (lf 139651064135806)) (node (node (lf 1450033) (lf 7231916388498450808846) (lf 1450033) (lf 1450033)) (lf 16711950537) (lf 114852675792886373586534460) (lf 1026927929504596020)))) (node (node (node (node (lf 286739) (lf 1135014321366990912) (lf 286739) (lf 286739)) (node (lf 864788446778294416) (lf 8707854072781503954958) (lf 864788446778294416) (lf 864788446778294416)) (lf 14832853147) (lf 9335178535360133824700)) (node (node (lf 3556974611) (lf 1035937875122503752) (lf 3556974611) (lf 3556974611)) (node (lf 35738222026781) (lf 8117414165925346115632) (lf 35738222026781) (lf 35738222026781)) (lf 7315693637) (lf 3195163)) (node (node (lf 122608365592719) (lf 9371810779537410097204) (lf 122608365592719) (lf 122608365592719)) (node (lf 565315) (lf 9445795923012080205892) (lf 565315) (lf 565315)) (lf 139104127639725) (lf 3211615)) (node (node (lf 1342130966160048162) (lf 891816092325429308) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 6107619411) (lf 7852433461) (lf 1008913529384468508))) (node (node (node (lf 4764852231) (lf 1144030866671910996) (lf 4764852231) (lf 4764852231)) (node (lf 1098979476296319140) (lf 8707709964190497603610) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 12839492372788973043740) (lf 70927023841401)) (node (node (lf 14429708439) (lf 7084360458003596869660) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472891) (lf 8781541988576371720240) (lf 139101174472891) (lf 139101174472891)) (lf 9003074083391570215076) (lf 3162411)) (node (node (lf 1297089471254331416) (lf 806241099852414990) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630279) (lf 1153042459476590672) (lf 1630279) (lf 1630279)) (lf 1144045712696983758) (lf 3449251)) (node (node (lf 130304007577765) (lf 1062957276212330564) (lf 130304007577765) (lf 130304007577765)) (lf 16443482325) (lf 2089207) (lf 878300894658461736))) (node (node (node (lf 92369178460294) (lf 1144040762276560998) (lf 92369178460294) (lf 92369178460294)) (node (lf 2023575) (lf 8781713113267584204826) (lf 2023575) (lf 2023575)) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 120407194837147) (lf 7084387480700872769566) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 882808886426894396) (lf 4362592303) (lf 4362592303)) (lf 8121016421) (lf 3375425)) (node (node (lf 95119098552483) (lf 1153019921233346586) (lf 95119098552483) (lf 95119098552483)) (lf 1646789) (lf 892977) (lf 107213927612460)) (node (node (lf 7449468943) (lf 1062970470351863900) (lf 7449468943) (lf 7449468943)) (lf 15101255881) (lf 17114816747) (lf 1144021519279570988))) (node (node (node (lf 96217938927759) (lf 837764098355052588) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 8781532974780047196196) (lf 16711622825) (lf 16711622825)) (lf 8657838173) (lf 3293443)) (node (node (lf 12684861595) (lf 6862999537914772619308) (lf 12684861595) (lf 12684861595)) (node (lf 4362575921) (lf 891820483728162884) (lf 4362575921) (lf 4362575921)) (lf 1925227) (lf 3342667)) (node (node (lf 15503532199) (lf 98418102501424) (lf 15503532199) (lf 15503532199)) (lf 5436465167) (lf 2023651) (lf 878300893584719896)) (node (node (lf 4362477615) (lf 8191147080333092323342) (lf 4362477615) (lf 4362477615)) (lf 1117015867253227720) (lf 139105067180253) (lf 1144021519816441908)))) (node (node (node (node (lf 1335431) (lf 1008916280780783688) (lf 1335431) (lf 1335431)) (node (lf 417811) (lf 8707601877799440515098) (lf 417811) (lf 417811)) (lf 14698569883) (lf 115457138711704186634747966)) (node (node (lf 5704687645) (lf 7379400274593406222360) (lf 5704687645) (lf 5704687645)) (node (lf 68723570860085) (lf 9445579739234849751088) (lf 68723570860085) (lf 68723570860085)) (lf 59930162274341) (lf 3326235)) (node (node (lf 999903581552459918) (lf 9298023806540972556346) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 1071965570347958342) (lf 1728707) (lf 1728707)) (lf 138554371817644) (lf 3195245)) (node (node (lf 1417261) (lf 135802303152188) (lf 1417261) (lf 1417261)) (lf 14698602707) (lf 16712114357) (lf 1135014318951071772))) (node (node (node (lf 1630343) (lf 1144031966183538774) (lf 1630343) (lf 1630343)) (node (lf 1564857) (lf 8707745992987516633114) (lf 1564857) (lf 1564857)) (lf 123709890928797) (lf 8658083937)) (node (node (lf 204823) (lf 8265006121918684200988) (lf 204823) (lf 204823)) (node (lf 106115557138605) (lf 1062946276331094064) (lf 106115557138605) (lf 106115557138605)) (lf 6913024071) (lf 3309867)) (node (node (lf 303139) (lf 1112518859862933518) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 1071986461069115472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1144045712428351662) (lf 3391869)) (node (node (lf 12684992677) (lf 108863664291910) (lf 12684992677) (lf 12684992677)) (lf 1761367) (lf 17249018101) (lf 1026927928699289640))) (node (node (node (lf 109962438312080) (lf 783709907710230552) (lf 109962438312080) (lf 109962438312080)) (node (lf 4362543145) (lf 792723699739787300) (lf 4362543145) (lf 4362543145)) (lf 140202833862815) (lf 141304224751809)) (node (node (lf 981886983818403986) (lf 8486403086197690269736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341871) (lf 891816085681651772) (lf 8523341871) (lf 8523341871)) (lf 843817) (lf 3178821)) (node (node (lf 125905692598437) (lf 891811143516471332) (lf 125905692598437) (lf 125905692598437)) (lf 1486246157188972610) (lf 1056849) (lf 107215269789760)) (node (node (lf 131404458762415) (lf 8707556835206096961550) (lf 131404458762415) (lf 131404458762415)) (lf 14430052505) (lf 2072701) (lf 1116999921649516590))) (node (node (node (lf 927837191354310790) (lf 864790094165835828) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094124059) (lf 999889283538616356) (lf 4094124059) (lf 4094124059)) (lf 17248821471) (lf 3383707)) (node (node (lf 120958896808090) (lf 7084387488397454164012) (lf 120958896808090) (lf 120958896808090)) (node (lf 96718788228421268288241712) (lf 8781541999571487998020) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040960235) (lf 3260753)) (node (node (lf 15503581351) (lf 999897535378866224) (lf 15503581351) (lf 15503581351)) (lf 7449862223) (lf 1859795) (lf 1008913529116033048)) (node (node (lf 11215908654132681343016) (lf 7231970431693979353102) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1117015867253129368) (lf 141304224719069) (lf 1008913531397734458)))) (node (node (node (node (lf 1597603) (lf 1135017070347386952) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 792718202181648410) (lf 1466515) (lf 1466515)) (lf 68725718605909) (lf 141304358985919)) (node (node (lf 10182981059645553131524) (lf 9297969744653746339864) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 68723839311925) (lf 8191237171017337569328) (lf 68723839311925) (lf 68723839311925)) (lf 134706081079493) (lf 3293473)) (node (node (lf 4362330137) (lf 8486529204579442917448) (lf 4362330137) (lf 4362330137)) (node (lf 11953940565910847266882) (lf 9445723866517553774662) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7449960495) (lf 3285391)) (node (node (lf 4094009381) (lf 891820490371940420) (lf 4094009381) (lf 4094009381)) (lf 1744981) (lf 16443547861) (lf 963877533244899358))) (node (node (node (lf 13355901063) (lf 1135030264486920288) (lf 13355901063) (lf 13355901063)) (node (lf 1564851) (lf 8707755000186771390490) (lf 1564851) (lf 1564851)) (lf 1008927827197329564) (lf 8658067521)) (node (node (lf 1269787) (lf 6420241643651337650206) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 8707854091473201627184) (lf 139101174472861) (lf 139101174472861)) (lf 131407143526599) (lf 3309873)) (node (node (lf 1017911383462019235) (lf 846775146571595802) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 8781713149551467921500) (lf 1646665) (lf 1646665)) (lf 7449976881) (lf 3359103)) (node (node (lf 1062952877965025444) (lf 120958292295760) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14967038163) (lf 2056315) (lf 878297596391964716))) (node (node (node (lf 1409168) (lf 837755302262030364) (lf 1409168) (lf 1409168)) (node (lf 12953526453) (lf 8781442902787499622436) (lf 12953526453) (lf 12953526453)) (lf 9371954918371161129118) (lf 1157564759124410560)) (node (node (lf 4093878299) (lf 6641611587432091074604) (lf 4093878299) (lf 4093878299)) (node (lf 17114341567) (lf 999902477678149692) (lf 17114341567) (lf 17114341567)) (lf 827465) (lf 3293509)) (node (node (lf 1026915284316102818) (lf 1112518861339328548) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1794243) (lf 1007733) (lf 125357412974692)) (node (node (lf 1071961176731410598) (lf 8117306060842591354894) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15101239449) (lf 114852675792889672658419804) (lf 878307492533633076))) (node (node (node (lf 1450129) (lf 1116991673299042356) (lf 1450129) (lf 1450129)) (node (lf 855787295844221082) (lf 8707854084876131860516) (lf 855787295844221082) (lf 855787295844221082)) (lf 6913024035) (lf 3260687)) (node (node (lf 2080563215) (lf 9298023798844391161900) (lf 2080563215) (lf 2080563215)) (node (lf 141300197728433) (lf 1071964470836330564) (lf 141300197728433) (lf 141300197728433)) (lf 16846282987) (lf 3408215)) (node (node (lf 11342766245) (lf 1112518862144634928) (lf 11342766245) (lf 11342766245)) (lf 16040714439) (lf 2007157) (lf 1135014318682636312)) (node (node (lf 97318524493969) (lf 8707745986390446866446) (lf 97318524493969) (lf 97318524493969)) (lf 6241869907) (lf 141304224522429) (lf 1135014320964337722))))) (node (node (node (node (node (lf 155655) (lf 1026927930309902400) (lf 155655) (lf 155655)) (node (lf 106114751733905) (lf 1062927584633421838) (lf 106114751733905) (lf 106114751733905)) (lf 14967087323) (lf 9445872513900345131196)) (node (node (lf 14161240211) (lf 1008911879311720512) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 7231970450385677025328) (lf 1548349) (lf 1548349)) (lf 15772442787) (lf 3277077)) (node (node (lf 105014032031887) (lf 7896071253637961613364) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231151792) (lf 8707863109667572662340) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315693613) (lf 3293533)) (node (node (lf 828759099802173604) (lf 1153057306105086000) (lf 828759099802173604) (lf 828759099802173604)) (lf 6510223433) (lf 8389566549) (lf 878307490923020316))) (node (node (node (lf 1105927) (lf 1035944475614822484) (lf 1105927) (lf 1105927)) (node (lf 846777897163571364) (lf 9445525683944693301274) (lf 846777897163571364) (lf 846777897163571364)) (lf 12839366271999406669852) (lf 9445881521099733975230)) (node (node (lf 10268893319) (lf 8412426952121298173980) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187765) (lf 8117459201921619902512) (lf 106115557187765) (lf 106115557187765)) (lf 1099008066820260004) (lf 3260709)) (node (node (lf 6510092317) (lf 9298185957018279116896) (lf 6510092317) (lf 6510092317)) (node (lf 116561655931074) (lf 999920069864292432) (lf 116561655931074) (lf 116561655931074)) (lf 140203773485287) (lf 3375481)) (node (node (lf 59927477723173) (lf 990899682174271556) (lf 59927477723173) (lf 59927477723173)) (lf 14295916741) (lf 974951) (lf 1144021518340046878))) (node (node (node (lf 11342651537) (lf 1144039662764933220) (lf 11342651537) (lf 11342651537)) (node (lf 2023615) (lf 1153006175592775706) (lf 2023615) (lf 2023615)) (lf 69825498701911) (lf 141304359002361)) (node (node (lf 10404369013426501148690) (lf 6862999530218191224862) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298010295745849426076) (lf 9445732861622180626480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1108016365720617126) (lf 3522875)) (node (node (lf 88255274378863047984037892) (lf 999897533902471194) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13490512069) (lf 8657952817) (lf 107212853870620)) (node (node (lf 34637904994319) (lf 130853897093200) (lf 34637904994319) (lf 34637904994319)) (lf 15101255893) (lf 16980599019) (lf 1026927928967725100))) (node (node (node (lf 1216014783430647814) (lf 900806796556959774) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953526425) (lf 882795692287361060) (lf 12953526425) (lf 12953526425)) (lf 6510338129) (lf 3162371)) (node (node (lf 761885) (lf 9150368781461153497132) (lf 761885) (lf 761885)) (node (lf 17114325167) (lf 8707863105269526151228) (lf 17114325167) (lf 17114325167)) (lf 991273) (lf 3195211)) (node (node (lf 11342766243) (lf 882803945067020336) (lf 11342766243) (lf 11342766243)) (lf 5436465223) (lf 2007251) (lf 878287699444989976)) (node (node (lf 3288719405) (lf 7305703364793423233038) (lf 3288719405) (lf 3288719405)) (lf 15101141145) (lf 141304224768237) (lf 1035935128759353396)))) (node (node (node (node (lf 548899) (lf 1144021520621748288) (lf 548899) (lf 548899)) (node (lf 434227) (lf 8707863079980758712334) (lf 434227) (lf 434227)) (lf 14967070931) (lf 9445872510601273245884)) (node (node (lf 3557007385) (lf 1008922874427998292) (lf 3557007385) (lf 3557007385)) (node (lf 68723839311931) (lf 8191201142220318539824) (lf 68723839311931) (lf 68723839311931)) (lf 7315693605) (lf 3244315)) (node (node (lf 855771350710796430) (lf 8265042163909842763828) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 990900775847329862) (lf 581699) (lf 581699)) (lf 139104127590573) (lf 3318163)) (node (node (lf 1342130966965370924) (lf 103359462211635) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14430150867) (lf 16980582645) (lf 1026927927893983260))) (node (node (node (lf 1171591) (lf 1008923977362178134) (lf 1171591) (lf 1171591)) (node (lf 1098981675319574692) (lf 882790194729222170) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 12839492374438441811996) (lf 8658083965)) (node (node (lf 14429642887) (lf 7379508363183486566428) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 9445624775231123537968) (lf 103916399599773) (lf 103916399599773)) (lf 1099008066820014244) (lf 3195179)) (node (node (lf 1297089473536049180) (lf 98415820800014) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 98530627489893313900199942) (lf 1062971565098647632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1144045712696983726) (lf 3539321)) (node (node (lf 12685025453) (lf 1071964470836232243) (lf 12685025453) (lf 12685025453)) (lf 16443416773) (lf 2023655) (lf 878307491728326696))) (node (node (node (lf 109961364504710) (lf 1135043458626453624) (lf 109961364504710) (lf 109961364504710)) (node (lf 9076653869361316282518) (lf 6936768495413189017636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 105784551419033653416149022) (lf 141304358969537)) (node (node (lf 837756402579759250) (lf 7379535385880762466334) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362592287) (lf 8117450201319434911804) (lf 4362592287) (lf 4362592287)) (lf 6913040457) (lf 3408193)) (node (node (lf 125905424130211) (lf 806241101328810020) (lf 125905424130211) (lf 125905424130211)) (lf 745551) (lf 8657936465) (lf 107214061830190)) (node (node (lf 97318524477583) (lf 1062971569863491678) (lf 97318524477583) (lf 97318524477583)) (lf 16711950551) (lf 17114816731) (lf 900827139535339566))) (node (node (node (lf 783713206245908614) (lf 864785696119324716) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16711622809) (lf 891802891542118436) (lf 16711622809) (lf 16711622809)) (lf 8657838161) (lf 3318163)) (node (node (lf 14832345243) (lf 7084360466799689891884) (lf 14832345243) (lf 14832345243)) (node (lf 70922862567473) (lf 8117459212916736180292) (lf 70922862567473) (lf 70922862567473)) (lf 7449976939) (lf 3178833)) (node (node (lf 11745419427) (lf 135801497845808) (lf 11745419427) (lf 11745419427)) (lf 6375989319) (lf 2056419) (lf 878307490654584856)) (node (node (lf 3288703017) (lf 8707655914397899292686) (lf 3288703017) (lf 3288703017)) (lf 1008923978503880856) (lf 139105067180221) (lf 878307492936286266)))) (node (node (node (node (lf 1597575) (lf 1026930679290298440) (lf 1597575) (lf 1597575)) (node (lf 1482931) (lf 6936768489915630878746) (lf 1482931) (lf 1482931)) (lf 16846119067) (lf 115457138711704186634616894)) (node (node (lf 10182836931263069306884) (lf 6420241640352802766872) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 68723570860077) (lf 7305793455477668479024) (lf 68723570860077) (lf 68723570860077)) (lf 130307497681093) (lf 3178785)) (node (node (lf 999903581552427150) (lf 9150593972437638709312) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1859779) (lf 1153030364848586822) (lf 1859779) (lf 1859779)) (lf 1135037413930598572) (lf 3244397)) (node (node (lf 3288703013) (lf 1062952878165819452) (lf 3288703013) (lf 3288703013)) (lf 14430134419) (lf 16980549861) (lf 1144021518205829148))) (node (node (node (lf 10134610055) (lf 1026943873429831776) (lf 10134610055) (lf 10134610055)) (node (lf 1515687) (lf 8781532969282489057306) (lf 1515687) (lf 1515687)) (lf 139103322218653) (lf 8658083905)) (node (node (lf 466969) (lf 9298023790048298139676) (lf 466969) (lf 466969)) (node (lf 106115557138589) (lf 1071953475720052784) (lf 106115557138589) (lf 106115557138589)) (lf 7449927751) (lf 3326251)) (node (node (lf 811043) (lf 806234503587856410) (lf 811043) (lf 811043)) (node (lf 8486430125394151096454) (lf 1153051255569743952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909421) (lf 3416479)) (node (node (lf 130304812884133) (lf 135802974240838) (lf 130304812884133) (lf 130304812884133)) (lf 52232641470535) (lf 16712114361) (lf 1035935127954047016))) (node (node (node (lf 11611119761) (lf 900803498022076440) (lf 11611119761) (lf 11611119761)) (node (lf 4362543129) (lf 8117360116132747804708) (lf 4362543129) (lf 4362543129)) (lf 140202699579551) (lf 141304224555201)) (node (node (lf 981886983952621714) (lf 9150485872852442087464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575611) (lf 8117459208518689669180) (lf 12953575611) (lf 12953575611)) (lf 8121016393) (lf 3195205)) (node (node (lf 125906229469349) (lf 98417297195044) (lf 125906229469349) (lf 125906229469349)) (lf 1695939) (lf 1056817) (lf 116561319952468)) (node (node (lf 131403519221903) (lf 6493992582353198022670) (lf 131403519221903) (lf 131403519221903)) (lf 16711868569) (lf 70926889492541) (lf 1135014320159031342))) (node (node (node (lf 1187983) (lf 900818891184865332) (lf 1187983) (lf 1187983)) (node (lf 8254890043) (lf 1062939679261327396) (lf 8254890043) (lf 8254890043)) (lf 17248821469) (lf 3162383)) (node (node (lf 1302559) (lf 8264979109117012951084) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 990899676335702084) (lf 141300197744829) (lf 141300197744829)) (lf 15906726115) (lf 3342673)) (node (node (lf 8486285992611741450374) (lf 1062946276330856496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6375989263) (lf 1859763) (lf 1026927927625547800)) (node (node (lf 97318524526761) (lf 846754800640425998) (lf 97318524526761) (lf 97318524526761)) (lf 1117015867118911640) (lf 141304224719037) (lf 1026927929907249210)))) (node (node (node (node (lf 106663500726406) (lf 1144024269602144328) (lf 106663500726406) (lf 106663500726406)) (node (lf 1482805) (lf 8117360110635189665818) (lf 1482805) (lf 1482805)) (lf 68725987057749) (lf 141304358887647)) (node (node (lf 10182981059645553180676) (lf 9297996766251510611992) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 68723839311917) (lf 8707746005082144538672) (lf 68723839311917) (lf 68723839311917)) (lf 134706081079461) (lf 3326241)) (node (node (lf 6509813785) (lf 9150611991234194735176) (lf 6509813785) (lf 6509813785)) (node (lf 11953868501719538221060) (lf 8707863110767084290118) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8523735143) (lf 3359091)) (node (node (lf 7315234853) (lf 1112497972765573188) (lf 7315234853) (lf 7315234853)) (lf 6241820741) (lf 16443547829) (lf 1008913529518686238))) (node (node (node (lf 13356032135) (lf 1144037463741677664) (lf 13356032135) (lf 13356032135)) (node (lf 1466535) (lf 990876586591518746) (lf 1466535) (lf 1466535)) (lf 1135030266232520860) (lf 8658034785)) (node (node (lf 10404224882845128286226) (lf 7084324430306089467934) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905971869) (lf 8781641067768174051376) (lf 139100905971869) (lf 139100905971869)) (lf 131407143297191) (lf 3522869)) (node (node (lf 1351717) (lf 882803943590625306) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9445804943405474496604) (lf 44535120453701) (lf 44535120453701)) (lf 1056879) (lf 3383707)) (node (node (lf 1433647) (lf 135804450734160) (lf 1433647) (lf 1433647)) (lf 14430134471) (lf 8389615675) (lf 878300894926897196))) (node (node (node (lf 11544002704) (lf 864776900026302492) (lf 11544002704) (lf 11544002704)) (node (lf 12416622761) (lf 9445525689442251440164) (lf 12416622761) (lf 12416622761)) (lf 9371950412022486253726) (lf 9482770506747171569856)) (node (node (lf 6241361947) (lf 6862972516317008347180) (lf 6241361947) (lf 6241361947)) (node (lf 12819325103) (lf 1062952873400860732) (lf 12819325103) (lf 12819325103)) (lf 827433) (lf 3342661)) (node (node (lf 1026919682362613922) (lf 846773490995847216) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1925315) (lf 111830139851395718072385586) (lf 126456924602470)) (node (node (lf 1071953480082833550) (lf 8191093037137563779086) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16711852233) (lf 114852675792889672658419772) (lf 900827139937992756))) (node (node (node (lf 1204243) (lf 1135006071808557108) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261234) (lf 8781641061171104284708) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15504023779) (lf 3293455)) (node (node (lf 4228112399) (lf 7084360467899201519662) (lf 4228112399) (lf 4228112399)) (node (lf 141300197695665) (lf 1153029265336959044) (lf 141300197695665) (lf 141300197695665)) (lf 1941613) (lf 3539287)) (node (node (lf 11879653543) (lf 1112519961656279088) (lf 11879653543) (lf 11879653543)) (lf 13893165199) (lf 8389599349) (lf 1144021517937393688)) (node (node (lf 106114751783057) (lf 8781532962685419290638) (lf 106114751783057) (lf 106114751783057)) (lf 6241869851) (lf 139104664527069) (lf 900827140743299136))))))
set_option maxRecDepth 524288 in
private def p22097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe045b74c3b864e30e62ce84a6986f0e7461ac34d064d30ce010814b013a122c1ce832a986300d400f4c2f864e013c1e58334985b066c6144c2b87820cca614c1c1185219e40334c298d5e13c40e086e5001e0632613c4f1026a19c43764b7189e21b925a8c1c116e22d42610cc21031930963348c238e02109a610c6b70dd9307e0e6818c983b0fec3764c1b86a610aa24dc49b094615ea60cc39f0649305e1ce8426982b0ffc5f64c13896e088a608c18100992f5e1be8334979712341924b89838201a25a8c4f10382063a5a6c5d105c609fa5a2c38106f62b8456a81c916b11cde0818bb50e6b001c032473382fe0614127473186fe00ec038472d80120632392c6770e4707045ac47218382019a30bc02f169918561bd8b88863f0c3418f4323861a0c8a192c30d06490c76186831c86430c3419043bb8b520eea2d9c5a916a1168e2d185b28b4b169430b43318b4a1852111c30f0661083e1078222865f0c3c197470b85962d12369c21917ad1b2e1c08bca8d8f1b4c36342318e5a08c2338c6cb0ce11ade36586b68d571b2c35546958d961a52340c6cb0d011b9639986e480231ccc00846a38e661a8a375c7370e411ba639b87348cd71c9433546e38e4a1b8a334c7310cd1199e39886668dcf1cc4385455f8e46157a1aac6e906a91b9637383548d871bac1aa46698dca0d52118c6c30461004633480108ce319c4008466d8cda0042335c66b0021199e333801096b30dcc5ac4bab8b5e2eaa0f0c5ad03c12e0e2d78b8286770c4c19d433386260cca44dc25911350a1610c82848507086414146298b5a18a2312c5ad0c490e6e18a839a864f0c441934089843a0222262c5af098913262d784c8898316bc2604b478b5e2d1a261c5af0985131e2d784c686730c4c19c433586260cd2244c31709110cae188832a827b086c09e43c58b620f12602c3851809303e1be83629803102c6004ba786f62e9a606c1cf049d302e18883ab0655302618883ab069a0c9a603c0310066093a5afc5db08551b06118855f16be1b02602c03903b201ca601c105049d3006204857a97ff15345894bfd8a9a2cba5fdc0bb00992fae0c787bd8cde1a4a362c2310da61b12346c7330d191c7618a836286530c4419447058e0a1c7436d46ad97d61ab23d4c2db17f6045a0f4c7a90f8607a43de428184320a025fdc23906012fe61c7857a8e431c842af4bf781ba03a451f4bf5802a05725f9c01502b52fc638186f097df03d402d46838e661a0a342c7250d092fb604080c48d171a2c5f5c7310da92fa60b481dc84ff086413f4be78d161cc434b4be5805e01dc0394be3805e01dc0284be188ee10fa34fc6cb0d3d2f7e1b18bdd89fa13ec2bd4bdb85da04ba5ecc311069a0ca25ebc5cb04fd2f5618b857a97a7099c180471397021c4a5e8c1bf03191b2638e86c8979f0eac21e469b8e3a1a6a381c7330e052f36203845c9797101c30f847308b92f26017807700e12f1e2d885ad08bd2f162d885ad08b12cee2378b3a8d23123c0a445f78e3a1a422f5c5eb0bee15ea5e1c03506920cda5e0c21d0436007a387c5b50af51af638786bc977f1bdc3848389069e109a38cc70f0e312ef61ad836108b52e4e2d682e31725189e2d686268457085c130822a84fb086413e4bbb826a12445bc46ed8dda0d525dcc6d70de109f6170827c976f0b7418147158e661c5213cc3d108bd084610882788e7f08e411a810e8e7b1cfc39e4bb58802040c0604bb3848a0c225d8c08101811b5e39986d6975f0734565473b8dc61c9433d46d18da21b4c39d4bad85ca076a5d5c16d09892ea62ad85510a8e2cd25c8c5ab17212e9e1e0845a974b0e942bd4ba38b5609b45c84ba185ce14c22ddc5ab04da16ea393c5ab0b751bee39386fa8d7f166c11646738ce61afa5cac5af17291c9e39f87268e571cb43954b9f8b2e1822117c217045d045610b825d04550446088824502292e7633986d0973709742d08b99842e08aa5cbc5ab0b222e5411b85ba8e3f16ac2ca82630b7519d633a871f0abd2e5623f84c4972717443134b918b1e16ea5c7c5c50af502c6058824e971b08642d685d10af508a610b8228845b085c11641e18b8a18920efc1df048607825c5c0990db61a1e38e86868c1f10340684227842e089a305c60f0ac6182a2b2c5970c1a15bc25344af843209f2254c5af02e21214261430b895215942574307861608d418342ff8b3a129217cc2ff05f2093a5c4c3c106692e1e0dc805c8e2f1c5c36cc7250db10cde1898336970b06ac02e4b8382ea11fc2614b4d80e201cc028804f015a0b941358b4c97031cc43564b7f8e3a1c125bec30d092a0c8235ac30d092a0094190466f8cde1ad25bdc4f506c52de6012830d064205245bbc6dd0d531c3c3544b75881e15ea357c7330d5d2dce0e4806696e3019c5a9cb530d5d2dbe209836296db13cc0e1818c96d700940bd8b698922051a5b3c051009e2d96135818696c7099c1844b618776157c37e8b5f8e6e1c82370c7310dc12d760df820896b706040284b59805a019a5a7c2e90b8a2d3a1a8c351031919de398867696af1cc43454b558d1a2d4e39986788d4b1c943524b5187160eea5a7c5ad08aa19243134b4d8b5e05b41274b4b829e007a5a4c5ad0a5605d42644b4782da130a5a2c25105120bd20a6c14d003d226e12882571135) (ReplayFast.packedGroup 6 0x264405a8ad5041e01dc30bc34b0a4f0dfc01a83370c2e0cd2107c9f7016a2b540838acd041e149c56d86fd15ba19c601a831306961852293c0ef081a016c03e8a8b0a4e2b741bb81011712016c03e8a8b020e2b3401186728a4f03bc02d807d151601840ca840d016a2b541898107159a008c338836309da314418f86dd0daa19bc33b852715c2072439688a28a4f00d429348c1801a0632451c37916e5083e4fb80b515aa00d41898a2b01f20d2c30a8add0222317445185f70cfa219c03e8057190e2a2c0f388c0816b041c56680b5041e27dc03b8cc315ba1bf456d8bd181de016a37ec39f184a1c14629420f841e01f45458107159a1bf456d8c250e4b1c9436a46fd841e01f4545802d016a041c566802301de103437e8add0202324c339c6790cfa1b5c34d831f073a19ca37ecbd1016a1034077802d041e01f454586fd06e6041c56680231896183c07b80650cf21b5c18f8c51873a32aa625c40d01de26444ca801b010e0d8c27d84710dbd2f46107807d151600b45708b4583922d6433d86e318251bf60838acd00460d643388add0202324c33c867d0dae1a6c612831f15b60e740778673887a118423b8cb1025d19c61ac8023168a19e436b8c25063e2b6c1ce80ef195511f60e68b58841f0dcc01680b5020e2b3402d80ef15b6309436a86770dc2088c10787231515083e61286dd0d5201740ca8023041e33145c2800d15be298c24a84d5028d02d60838acd145602d44fb86fd17922f94172807700ba06540178081004611f40ec81d715162f4433880090ce52f4603b802f1322265412780a50216013456e818718ba10041b781b90d2617dc5e88ade88fb28ac05a89f70dfa01dc02e847d15c12fee12481dc8dfb041c566830d06ca0e0c1c28add15c2317420085f709e60d52339c077005e02ec02681830df911f651580b513ee2f241b88673021611f456e467397ca01dc4c889950ce6334237eca630dd731a45bb8b6a8ce700bc0fb8bfb181919c618680bb009a060c5318c69026a312a23ecc5d0d2a10040838acd00460c3462886ed14c613bc0dc8ade816b28ac0838acd131e264c05a420f861a33145c28adf0ce2298a05ac0f906e600b404080231882019433c867b0cfa1a0c34686d70dc61a6c64b8c5d0182088c1978403080a11f418f83a10dd6157c37e8673077602d404b8135041d3306241833a994b04d400846df887e10f42cc85c70af5149e20383c108e20cec29384588ce304d424a86710dbe0c8262ec081194930960118c5c820f26444ca8c0915b630dc660802f00ee016c02e80f519862b74617834d06520144027815504d630941c28c05020e061a612cad506de0c3c23283fb15c230946684c2f805e0d241bf8c2e99870e0c0848bc89983330c6608349064e0ca42ce803513ee302456d8311132226541be8335066e0e3c23f8bdd0af618541e3836315ba105c080846501ea04444524cc3998227dc6048adb15c20d2401a8c370622185456e8cc315be3344662c07d18b5330e1fd837909de1c24629800b198933066048adb069a0c9c194859d13ee2b540168373198228ac61b8311132226541d38cc317ba331a661c9f715c22b546618cd18a862a2a661c07d170a01746618a628a0707342814ccf8202119464e4ccd882e10546644ccb89f63152664c497093a15ea663cb6f0e122b72612c07900ba06cc56f84ef184933165bf83548e13314c64986810e11330e0ca81cd183e2d4c5ac4cc18102310a65fc07f04e6035265ec3ab19770d1c1934c41861e00b407c8011188132e60b88485027932de238843a98a331a462886d5000e2d5c6524107805e01ec0388051020a041c3994cb5817602e41274cb38e662fea1bac3750cd132c61798ae2981b01c46068072995f0e6c2bd4cad8636201a655c471087930361728c0c995315345454b5b805e01ec5ad4c5388ca314a653c151003d329607d84010181328e23b843a9807041c6014c4387fe03e462180c099432f745b74c9f96a601a2645c31319153276649812d19371a6c33e4c998cee324a64bc0b70256094404b4c95807e093a649c377192502660408098992704040324c9189ea2dba647c2e10da5023609a8197028602343354c8d83720182645c4f5181d32261be837b15c22b740e48c8786ee040c0344c8589f2320e27b857a9903056c0ae849f173131fe11181bf096214c260fc4f3026a307a63ec6e50e1931ee188836298f313cc3724c5186e23142637c37718dd31de00c815c98eb0dcc25b81cd0e77088c39d8b5898e710542bd471d8bfe17b4600871d0af531c616f86d298df040c0324c0b8942302a636c385179131ae194832706c6125c24e8391082215ea634c34118bd319e1a6804e98cb17cc2bd4c6386923186250832898bf12441904c5d873e0c7a5b4c17916d1316e0d9805c8c53128419542e385c617443144c1386e2304a62cc4f50a25315e2fb835498ab0e9c1d7857a98a70fec2134c5189220d0419084b70daa1b841114c3f987e311a389c495026a142c389818c989f0e4c0444c4d869200d40274c4b8ce21b7a624c61f08b1311e0408c4581c603025e8c66f09e20d54007830f15aa017401d837f032a2f440394c438bee19f40324c418cf20192281c06b16a60632280c39f0046140c280842d0e0a306261fc68b183130f609a818c96df)) (q (ReplayFast.packedGroup 6 0x17862df85e08e7b16142df85050bbd160e16f81da8453166c11442538b06094a198c73d0661298e0108a6284630de464f8c1e805717f421f4029805200ac1184d4d85b60c126a5c26317313526131859504510d561b983549a8f181428a4d45826a2de26a1c75b003d2ede134864f176d35062c885ba9a7f1a04388426b84d6093a69ec2b9060d34ee0798d2e9a7303bc0304b6d826a2db2301c6030af534de01d801e9a6b0f0c25f824e9a6715ec5ee831716f934c60da805c9a5f06d4030418f89e6063a113c261044d30ae1bd8c2a9a270f046894d2d805a304a695c0bf023a0a8a694c44107b210fa693c35f003d349601480fd00c932c62ca822a83af075c6584d23802a12a419b4d21806a0cda68fc47f09813476110887e9a371a4c68cc66f0321345e12f822699b303a45ed4c9582fa04e40ad4c7f893e12642bd4c45870601c2197c373065d1b0e24f849918010d5601686770dc231fc03340c589e2068413a83550d8617dc33780c5001a331a5afc3ff1889263e074846507f62d7a22dc02f00ee2f942298cd8841f0fec373867708ca324c0808027041d0cbe3708677005a0cbc03283b508b5185618983470c2916ce203898e8147028c2d9425384a6168a01ec03d19292b760778adc9a2b11bc2348b2e9a27101c1bd84588deb1bd41c44c0f8626303a688c03b06fe0cd2687c2670609343610283069a1703e405f4d09851621d2678c373065d23f61b6838891f300240a148f591ea276424689e091eb124424789fc91e703cc03048d78aa6153c54a48d599e2235c26888d4919f040c13a88ce91db23b447e88f3051223e2476c8ed11ea0a5447748ed851e0a744764d0786da019a39bcb570cee0ddc39b4d058bee1bd2681c17b0442052a680c6a50d1d33fe055801e99fb153467dc55915f533e62d0822c99ef02a400f4cf586da01a2035c02d06e601aa46cc023063d234e46c88d299e70d842884cf189ce135449048db89a6139427488da99df16bc2d6852c99db02040708ceb990e33a65aa8bb491b3139427484dd11b1339e603805291a7234c26f84e7123d234e46b84db11a5116e07b845a99cb1cd40604ce399a20cfc670c6f10dae309266fc3fb06d21b9266ec3c90669088e016822299b7013c028816916c93366027805102d232d202fc0f3035e017a197c02d065d335e1a48526982b305404e82950859311e1ff8c4699ab1c142164cd3863e1c142134cd1867e1c6a663c4f10321004e009840d01de03543078061087e0b8415886d299630e140394cab870a2f92654c71f02b5171e2e385c906c5325e036811699070b54198418f8386063a624c33f071130a615b8304984f00ec1bf807297e300d419a83d1009d2f7e15f822a977b13d428a46278b8a189a5bec40707020d8a4c7c477131d2b7e5de845905d2189256ec40d08792b6e1398ad5881a0352566c38118910ec628c85130b8e320a1d4c4f909ee0ec41d4857a95171a0437b4a6381020ffc6134a2b810231024fbc0f900c91c6e23583888d571aac38d499395d22bac5738ae50c3e0e042038458931f17e421d46ad97e210ba164c6ff077504de33b86b8816b02d406c86ad15be3234531813500b601f4545807713ee0704030819505922b3409b8b6b0d4219c433b8add0d8f0ddc08080688d5b02d406c805b00fa32a22e1c31317bd157e01286ad16f9124e09a802509222dac5bb8320871b1ac43528b6a859302d40738c0915b508460098052838f104c08b4137816a039c56d8ad5042204dc60481c6842302d406c818d80ee016a09bc9f7005a0c3c05a80d901b6039c5158adb081a016c030807d032a2a2c0e087230cf21abc09b8a63026a00840c58cbf002104de4fb802d06e602d406c80e715b6016c03e8a8b0e4619ec371832f0cf21b5c35781c100c2065406d8a2b081a263c4c98c8d15be2d440c68273000a04dc06a80d301523024566832118520c7c249838d0b8631442af81170d8e0b241084b5183360dcc5a84c8f8cf21b5c18f4c8986ee100464986810dd9041e2cf810698fb04d40a34c7998fa113a625c48b0baa145a460c5cb05011bae01286ea8d6f13c437686950d6e2302606cb77028d2da63518b6a95c30dc463c4995981a042e085807091832304060440f8822103c6644991804a12541924743805a0dcc03241c587860cd2083c159045102d64c88107159a02d419e81c500ee149c1a08ad488a72f241728be4821b0e0c0868bc8841f113c1da8334838f0d0456641c593ee02d419e8107159a083c56a803516d22a2c0e38add06ee04040e28adb073e314c23283fb0e0219dc3738069089e07241da8bd715c107165b48a8b038a28ac077840d062602d40838acd004626444ca8453073a0e941d6874300d207245708bdf86fa2f7a3a1c6790dae13741924453887a11dc2ab8ae2838f083c3388ad4838b00d405a833d020e2b34011830d131e264c04080f90ce22b741bb8c5d08021a3c5ab85f70d1a0d5434286970cfa1c3464b8c89190e324c19a81c9038a071c01483b50d8a113c229874308d217041984b73839201a25b4c035016a0cf40838acd004601f46628b8500b601740288adf14c6065424a813516d21a84354867116ae1b7456e8c1918ba2b6c0778a2a831b13c40cd818c8e5b0704278818c8ce7035464780d0841f041c5668341016b) (q (ReplayFast.packedGroup 6 0x36c26f2c41906c5378e24a87169bc30ddc334422b8b3e08aa6efc035067137762d6852e9bb716ac2d686629a6b0df433286610b72188401e83351a6a0cda6ecc1d50c4214ba5d2c3ad174910ae232842a9baf18f431d812e8d830b2c3604dd585ae0ab43694dd3862e04ec00f413188d20bcc0984dd186822c526e7c5970959371e12e824e987f0ffc61f418f84ea063a1c6c4f3038604d41c68c3c9b570ffc1cf8daa9b83070c27981351841078632581e08e2f0c8438b850a92e703746db86990d1a25ca6c2c543166934ce2f485f51a6532de21d8bff8792196a4bfc4bf067525f606e897384ea36024a8c6f10dae317a0ecc4070baa32da0b7c38b0d810416082816f12de15344e2416f820a2ffc2ac897d02de14ec4bf416f92fa01dc6558c6d037e03dc0ec816f0abe25420ecc97d00ee16b42d5856b0ac2091c11d83010a9e261c331865d00b610dc306416f9a7606d44b9805901da361449d410597fe04140b78ab503b236fe29b8ab683b332ac0df81d90abe29520eccc6d070a36fc5598dc1014a1bf4558848d03b13706559838508a631b403b811317a21bf45584dbf870a114c03b8c0512da00bc6e38cb5009936d66da86dc8abf157c32f416f8a9a04145ff816e892736fc597416f82de29dc1eac197092505be03b8dcf166a05bc59783d51b7f1bf459443d59a762f4405a8d9f148505be03b89c3005e0c641c18cc3021a371c5e48be508b6290c0268dbf01ee0f9c1ea83e102de36146e08b289b9f01dc4e1802f06320e146368c0508a636fc0c18dc71b7a300c59780a914861bf45948d3b00ba02d418084af029a0bb413a87ee820b152c0824bfb848a2fea389c4f10e252fae5f580be8d171a2c62e4dcd87ce0f8421d4dcb86ce0da45544dc588d62aea0ecc02f00ee013402e815500b603bc5e481d901521d740a64dc1880e016c21d845917be07842e2815f0bea12945ea848106c507662298113179104166dd8bff1b96041436a8b570dba1aa403b81d90ab22b0c2a08ac91b820e14602817908a637140c38a5b0472009424881350226051c0ca819d00b203b45484dc592f21b545ab8183180631745114dc180ee00bc5f1804d07ce0f8437e8c5d157a2b7451141d9820a1b740ec81790d5201dc2ac89791b8e296c0128491026a051c0ca805c83b30e0c5f2810d00ee00bc18c8dc103b237126e0c04d1b7e32d46e08978820b04146e5cc6d1b8904160828dc98ab22aaa6e3c0770706043401b8dbc98bf009462f4105820a37162ac8dc38a822b22082c077005e0c641c28c0508a615644bc8c6914b636fc6de80a9020a288c0118c2506422af469d805d152212bc0a6827509960c5c5d587f89b83013465a8bc112b605ec3a54dbf809a32d410b821b0ad215dc252815e9b7b060c0be824e9b6f03ec6db4dbb805e0c4c03b8bc10c2d197e278819f1879115e22b865e9b7300640ad4db781ba2f6a6c4c37f1b112ffe5ff85af0b620cf40178339068a0d044db4db5834a13c46da4bb181b62ec26dac66f0d5231f40f58c3c9b670ffc6d54bff97fe0d140178bc1062636c61a089b49b5f12543ae4dad8d56142a6d5c0df084d36466c884770bd217d45d28adc9b530bcc234812e9b4f353c611c3fb08ca039c1cf8c229b4b11c420380f30879368e077840d0881368607681bc9b3f066406e8275031e1ef46c047198e32142a6cec0fb0802113a6cdc40118ae31726ccc0dd0189365e073839f18a5034e077840d01a536561e3844098f30fec2328c789b2303bc221c47708852ffe6c8837f068a0d045ff8aa49b270b6c1804d91867a116a6c7c4430bea3002221c43f08860eb46004d8d85e204ba694c3591a5133e610b821b02c1042e0178cf8806f00dc0854d8b86c214526c4c5af0b6200ec19d4d878e6201526c2cc250d16311a67bc5af06751cc60c2807b184e074c0e7873106fe0c4c0eb802f178235dc19d85af095233da5dccbb919390dd61fd84f306e9360e1ff83fb148126561c1802f00f626526c0c40101f6030a6bfc21d0432035259dc467167531ce20b8c729afb166c5cc4d7b803a056a6bcc5630ade12aa6bbc5b1015a093a6bac25d1a9933de0178cf70e65340e2cb84aa99f301ec0394c0d804a3032668c0211a0528ae1b98a2a9887037c6214c3f804630fa389c19f0e2531061b98c40846307341184bf186ce33425a8c34b17e1236e0168b508a030d4c28048d591b62352614c25d1851325e1728c9698d300946344c1980463062111c37304452e6e15b8b9a84c3098467c4bdf8b362f7a6b9c35b0a2935c62068c0e97732ee41904d6f8cde331a6b6c3fb089d35ae29184509ad319ac33d4d678b3e12925d0cba10a592d1e23f8b469acb0d1464e4d6380fa2e126b0c34906513386670871a9abf101c65b46fd81ce1bf26aec1bb00b92d160168b4495c732d40294a95952a2b8a682cc9d15d7341462e4a958ab22a546628aea9ab70dec1b14d598d4a1ac264ec369193910ae1fd842a9aaf0d8c5eac31517a9317606d8c5c9aab025444c4d538372145a6a8c5530169026606d809895d7152c5754d4f861e0fec1b786689933326437746f5884e0da45bf86f4993f0ddc1074c0d981a0c8264ec467071131c61b6871a86a307041a8872098270d0c60941d7805e01ec0eb453582023272158c2b118e114be29a835b0a5d) (ReplayFast.packedGroup 6 0x259c5e08975047a090410b802f006a24b408b896902020cfc4654883842e0c4c18887df12d20cfc4b3487b842e218c18887e112ce0e7c43d479990f2217c146839d0f3221ee23b89708f331e6406c80df10f624e23ccc975047a086c1208217043a01dc496811702021c243cc8027003d21ee11e8241043208740678077022d21e623a828c90c701145e0485f851a11dc23a885d92ea25c42b4857901ce21741ce83b31ba2009c01787091259217610b8879073e30d44b3485b92ea08f412082171272044c07d88628b1316242f042938ce225a2146c29312c208f41198301051a086410b885b12e211ac441887b0512221a42dc28d047a08cc149830112c2039442d821b0482086410e80ef10ba220c44087530242219400f802f021d2176146823d04660a4c180896101ca216c07782751271216e10c821710ba216c144885e85270a3414980f300b50a4e4b8846b051a15a42bc829312ce0ecc1cf888e8527086c10e831100b6007c076802712720204017892d06da310a146c28d05262272458c1bb00c1227603b892d06da25c423580e7113a009c022803512d2338c4b38327073a1c244ba88a5127222ae0408c42914b104c0768d7e913b25c42b485791ba22f044b383b3073e208a149c28d052625d423380f3113e24e406d889c913f10346bf489d92ea08f41208939022603ec4524293851a101c2bb856901e634ec21f8d7f179e253c2fe86051272259c4c18979095a036c237849511750a364b0828d08de11ac233898312e225d41498127024204a444f8289051e101c10b8c090ce2259c4b4833f0a9625e42fc889d1b9a244244fc9610432085c44f88c7115608f412080ef00ee043a44fc29d1162086c10c821d0bf21ff444f8041003d0a4e146846b12e2119c4ba840708de260c4b0823d04660c0410c82170526240445885f9087e245415088b285270a34233897508d625c4237898312c208f41198301042e0a4c45a897901ca22b402b81a111dd22d6203823d04660c0410b85f9087e242c14b805711dd0a4e146846b12e211bc4c18961047a08cc1808219042e0a4c1488295116217e445b88b380ae23b2458c54b12f10a364b0823d04660c0410c8217051a24244898293052222d402b88fa851b086410b828d12060a6c14c88b300ae23da146c21705120a3414588f100ae22c25f2c23f047a086c10e802f003e0d5c0ee8be4857f0afc0b14c278d2e04b2085c0e90215300e6ca843e8907120c2614b338b3e15ea56fc12d1ada1b9c34b4ad3965a11945994893877e224a355c2890255052635581488c0712443014a37835e01724cac39d15b9224e0438df68d6f0d6c23883bd15bd1a162ea842e8a1b0e0c6af84070a1907de07d8c5d0802361a0ebc6b10d661a142fb86c91a5626520e9c0f71889064e0068192821b315c623410b8bb610ba03dc59b045d00de449803700f6075c0e9810b136501ee03d810b806e15b42b08cc5094e2f6203dc03703a615044d1403783a600bc0eb8c03006e37444d84037980601ec0eb80370216043466b8cc5039f152c591410d980600dc0e9807b03ae2bd41bf8c2708a6073c6ab410b83a601ec0eb8afd19ae2c5201bc1f7006d04266598c5c806f075c0e98c0314da2bf40eb81d3198a2c2c0cf830f005e01ec1b38d9d16120e0c01b8109021a042c0388733146e06fc07b804d0102036c35b865f01660ffc3588b050d0a017c4ca8ad29b3b0d9c278830f1b3628dc5e88b051a9e1c044c7818d01da2b4a601cc03005e36746e8c311178136760e989a1198a14ec4d64c039b3a07de03d805d035e016c017834d18122f8c07a818502fe07dc601806e9b3b33140e985371a37150457d4cb39b3a1a543884b5b869a32d4027499580420394110809692bb10040708275026a13cc0ce8d1b17d91cc6110814886d7067c63e41d39126074c398836b03ae29e40eb81d30e620dac662854b15051cc619e8b5b17c61cc44adc345068229ba1b5c1d3198a0dac449853714ed0dae29d836a912701ec5c2436b83a601ec5c2836b198a00bc03d895d12b613cc4498a81070600dc086899491270c3437e8d9b14fa2f4450a44c78f7a02fa0e9c02f00f6075c0e984c7067a0144398855f868a3742263c02500f6131c24a86b50dba1aa444981350abe067c63e8b79037e05e411080b5035e08224caccb31329224e2a584c783a6331403d81d7026a124402e8195035e2de41108ae883a733140e9807b005e0cf402887310a6e124e1a283411625074e29b8cc500f6075c24981cf03a6355c2638541027e0c641858b13096e12444494d57805e0c4c6c48d57178232d2249ccc5005e01ec0398365070637fc5e88541092537fe1868541165e35145214d03862e0d7c28a8d030a25361e346870d08a1355e03d834b1b0d35162798d9a8bdb089c02a450d8bda17fc2868d56886310c428b4603844235122f8c5f10c052cee2358b3a9bfb11b459340c3817e030c0068353032137ee26582229bf3071c06a4df7874a0e6a5d3c55515292d7e2038ba68e6b03e439a8b5e98930d9c624420b85ae082a6fac5d9085d37ce07c8b5e9be304043a14deb849e37ac1058def85ba14ca6f5c1d11bd537b610b821b02b504261c1810900e137ae0ea824e9bd32d6429082229bcf03e46f34dc7842e371a6f3c275198e003405f4db1868a)))) (q (q (ReplayFast.packedGroup 6 0xd045574907875a357a39ec02d14c51b4602a8051006632d22f2c671155d178e31e828f05ea1b4439e455d8bc615742f2452b8a562e0a464c90d120e1134464435b86b20d6c2e9498d8aa614ec5494979806a0d246268051079625d65a38dde92e3326464e4969869200d40294589852a162230bc8890c2d259e1888d02929f0c3c57045279112149a4a6c19716d904ee24c813a9127105444940a5814a325a4a5c04113851b7e1b086de841f083c05a44a78102038c675420f92962b442538cbd15ca129c338848907f60da44a58ad106920c9c1ce80e718a61c0433b820f06fa0dfc57489f9020219a4446c51d00d1083e4cc899708b6083c4fc44a792962b44604834d065230d41d383af073a2b6418883430ab22a4401b807d13f2016c5c2802d094e11fc44684b715d203645728999132e03d43848ca10911252e4b38ad9129e12241a2886513f20db46708ae508e225a451688ef0cee1bbc1c4846f129625346b18a6492d30d1443289f906da33845728bd100fa252a4b3c94f12ab19c4244494f90ca27e44a78a9112a73594377867706da04045c4494f9aca1bbc33b86f10dae1a341a2886513f201f46498001063e0e7c5728bd118ba28b24a6c489129a2b641e08541132525360408025006e27e409a8c4092971564548473b805a187c1c085330a5a06fc258873a8cd30ddc33b86690016324a1a8c001000a0d424a4c22309960c824a3c3450169250603b802f070a30142298b5a927b219449cc077170d11ce37884730ddd122605a8939016a331449e413b827612f4244493f80f2041249ec559151d24e62a58ae6926f06e428949339742076a496c2f3152924a626a822292370de45b94919802a014248bc2e503c504de0e081370e4124560738cce9227040c6238b550e85244603b8bd0921717e45f0490986560184287844089030ca4193859d0902129a482c3810a61240e1888c6a9203104c1898d5a8d5706ec47944738d1a19dc39a40978d56025a1dec473080e2b3430f83bd1a6632da47dc1bb11ef17ec5de48f19ac230e465d448581da34ba0b8c171090a1312477c0f90e8523b660d850a9197065c6e044f789ee232c48b86371251232e31a8645123513de320863f0c622462053c0a5014e01c2244c4f7091122ee1ef8cdc815302a40648c4e8a9f153c54a48b786822d1245ac07305ca01c2459c5f9177902ae1cb80ab011100ae23b802a914301044d0489f85ba0b5c2e9489d80760dfc19b48998d1a0302447c1ad0955086e10d82170372056a444c21b043a0c4c69b487f89ea2df243cc1870099219601b8104826f04dc0fa434f88d6008c670839f069e334a431c36719c52186176875490bf143c256479983da1d3a348c2ed0f0d197e450805710c1071e07681c682932d4c32f40418ab20102085c1b910f103c62458bd8817b05242854041808203c443180bd0a9624ca05ec5770ad202f4348810b00fa216c29a8799004e00b46e88bc1137625542568daf13391e6642d867706da086410e8065192603dc42f89410f3226e242fc36d0cee019407b8c93061e217c3654535835614d242fc219043a035c1fc84130cd213c44e7410b8dde1a442b9856900fa216c36581c701b203b430688651112042c4dd8bf11359042e23587010d2e0db410b888f10be262409685db0216024c43f488f88d6338c1cf810b131922262a589cc90cb0d3403e8b850aee15a4253832890b304d4398c0210e611b2e03e805d00b606bc07a4691817a08f41208293021e252436586a100fa017c5c2805d127a24dc0ca81350042088434846cb852619dc42c8101128e0a4c4a485730ad208f4119807d00be216c49e894108fa252c365894d0c0e0c142eb82f1111121663a1885b128102f6432823d048202f408780db01f202f403e8859146e03d2432c23d048202f40878865110f03cc441c1af00c1219607c821900fa21945c2885b04ea254c4c6813510fb0084515487b96e219e20e3c23d0482086410e80cf038e35fa43cc21b042e12840b04863998a010242fc219043a03dc07c8101127e1e644d4485d8bb6347229ac1811bd90a362ed889081e300dc02040d3861e2dc2020c04110b625a40788975047a090401780771ba22f944b38c6d067e1bf40898bd112e1010642d896901e225d4020828d08c208f41208219043a24b408b8101005a1d0c33c87030d1a217462e85351272024c06b80d307f2109c4b8485d8432087406c80db019e24e242dc21b043a0c4c618429381de227a078c29306ce0d0c078802f1ba221744b340f186ce03c44b8892d0e361bdc10c821d10b521760788ce112e1216e34086950e6a1d0c49c80f70f33104c06b40f188e20a32020c799130608f41198309042e217c020887510ee0bc44b0886312ce0cfc4b4867110b62174078889e90c7218c6e8404190be220c3cc823d04660c2410d8217043a010400f890510c700d41a189688083220c4c1821b042e087403b801f125a00d4020896910c60d0c44c48639106086c10e801f006a25a41b6802705e22584091811d00ca19dc3778343042e31c445780f312e1217e11e82330f320c241468461042e0cf442f886300920c4c3ee876d12d204741b383890dde19dc3a180771259217e3cc8983047a08cc184828d042e21d41f2864110f91e6643c885f051a1e6443d8883064e) (q (ReplayFast.packedGroup 6 0x7040a48722806700cc0284903862a0c4421f83b282a305442cf8217194e349c45a88fd8ba62f52476c2dd0c9e0c2216dcab5032e29da037c2db05b201ba445c1811115235e2a58abc91a3041454f48b586ba007a446c40d08120222445cbf500a109e613c847890af0d7c28b47898f1e007a37fc789003d01be017806e87c32eac1f043fd8aa62a6a1f0c3fd07c1185e30b80e9041d185e10780dd149117062e080e901ba28c22e0cacf01be28a20b9c2d902e6371a2a7c03f06fa25fa051c44d0145149e107854f016912a66ef833506fa12a2286c3110949116e16d80ce884b0c4c26240cf819e043a1fec4cb09ba136c49043bb8916136c1dd43e187c2134c272892a87c3247c268891c819f37e406743bb8f72137c421426b884a108c41141f78a2a12920b5c16b154214ec54c416b8aa614f457e4039807201ba0b3c16b02cd01b60b4806d122d059603b8c2e8183059454683bb15120ff454380b5067e03044f1802d12e207dc24440c181820eec5448165151a2f4450b80b506ce0f84187896512c2116c13583831526351424443e1816a0cf40b28a8d07c2278c30b85c087c30cf41fe8a8707762a24060805d032a05945468bd1142e25944b08105127a00bc5278c69092204d436a8c0d16ae05e462e804d09120f8428643fd82ca302454643bb8696059454680c1016a00d4338848908ce2f44293804f142e278c05980db063f03e439b8c2682cb02d418f8a87068a05944f1810501822e1c5278c5f0db21bcc476871a863f030402d841b01ea03640b289e3185e330c54484891b960d0c38d86f10e060b4e61b8c5282cb22345448343111a2a2401680e7063e2a1c1b6846b0182258c4af8c7112e21bc437787030cee1b845ac87431a4a33c411182d302ca0d344458327073a109c1fe83bb07ba1bfc42b80b70d89223618f8a87068e0c7c54380c1189a02cc4aa80e7063e2a1c23583fb020204b434c83270e06305a18fc36d1119030605a807713c60db40608a8d063e2a1c446c34519c1221608083fb06da11ac33c870d1ad601a239ac36d0d321a5c66f8677111917260008970863f02d418f86ef0cee1bc4346870300ee278c18880c1151a25944b0836d186a0e741d383af0e6a039c50b8c53091219c46508a8908fa2a4a18fc0b5063e17021dec0e70e110c7e03b89e301822a3405a8c71067a0ca4193896512c2125c2a083430aaa2a4c5448a9506fa00d464588bb18aa0cd42e785c9078e196a060c0c118122a1a060c0b500ee278c060888503ef25944b0833f0c2e083c46b83bd1319030603b89e3016a12240fb80c1151107de03b89e3091202d418f81f708ee235c107431f80ee278c05a8489069607dc1a2831e8c2f302454381f70c2e22d2442c67115110c7e244846718122a1c08289e3193a04044b886f111a2000436b8111132a0c7a30bc02d12e212242a08a9309ea185a0fbc36d068a03045448101193a1bbc33b806915d62212014c36d061a07dc309802891db0d9c1b488b592aa2a2244ac02d068231d239dc37319e21cec1da83611599221650b840d1916073454947bd80ee017235fc101123509ae1c2802f180a013c02888b5014e09aa356c36d0daa1b6433b86e10de61d0c67884490711185e1b383430e762e9a0b3c167003d18561bd8615068e240c01f848318550dd6186837483c705a40f145e5870a2dea2e0c54b041d052e23586ad0e35051621b82bd0c1500160a58005028915d613a897d026a1ef4663456f80d62d4c0c5450389e6140a292ca4b02022752257c5750ade1062243c7030e2a23b223dc0251bc511ce00e813d0aea15bc2438de4880b1154089420b895e0b7c105440386da11cc63843d18e862a2c62443a189ea0e0463d42d5805a25c2060c02d067e25c2013c0c105aa009c6048aa285ab2ae41d080271546016c06c8ac107a20cf41a18327155e0e7461782d513e50f461d080271546016c02e8d3d08d6016c06c8c35069a0e744458885177e0f743408c4d18ce215c557802f023a1d0c4f943a180ee2ae40138aa30622260c4c389f306da302461a834d15820e741d383af01ce030416a8aaf005a1c245638ca11156289a16ac67106fa2b1c6298c9f0e01030656585411571025e1b08354804f24345608ab905aa03cc54a802713e624f403b861714be01745578221032a0cfc5dd4027921a2b0416a80f3152a009c513808101b62ae4011830d130a260407c8029158e17943388aaf145623bc33c867b0cfa1a0c34686d70dc61a6c06080bf11b20c8467884050806025c1d0847b01422d8216ac027144e24345608ab900460c344c2898100b601dc4f98029158e101c2f284710ce210f4557839d191e23ba014c0f906da020406d846718ba1cdc6cd81f719d617dc34b85c105aa149433e812d1906324c05b80290e81009e55c834515722434560891113e603bc2068023004e1184233843d158e0e74338831f155e1b5419786770dc20e046f48aca804f2ae44868ac1122227cc1b68d3901de103447e86f10dde1b5c33b88d9073a2b742208471158e25c40808027005a01a4557834b0d7e0f4419a837d175d1afe02981530d7e02446aa46bf912a024c457415384be054c35f490d957224345638993868a1bf2486c90d184a1b6c36c8b7f0de62ae4638846b13e636ac6618a268bcb0cfc2f2490d8ce2) (ReplayFast.packedGroup 6 0x6ce1888313055a22841ab835f19de10dc0d9862d137106ce1af81b30a2510de038835f0a2a215c10284368c5b0d7c18b83570e3a17145cf42ad80e20d7c188835713520ab4309ccef13650ab61888313133e16b42d5824d0b5e0d741ab801b096e2124426862d0c66184c425880913560ab415e8bc7006e116a26cc84b09b21eea4e4ccb5182126a618888a10361227e1af835d04d2227c1824995927e20ec31c883c927f18ec31f884e91b7205431d881c8f9b1f3431887c890c3218431b864110a1218640786311015215e35a880d0c72202a35ac6410c7a213a23dc641107510de3b086390ec50a2e5d5875e813336ac04c811f188d091618b831105161edc26f84e710820914424428b862e0c4426884d509961ee412287b484fb134413cc4d50f71099e27387b6848b16440d641b58996202203dc16d099101e62ac802680e30d7400d831300e201ec58b8079166e06d449f8a0b04ce009c13c8057048a2a5418382ed0f0e037452380d504e6236a122cd2f048909e61898071162e01ec03c81b5127e282c016837300c209e447980ed165a22ac523427984ce09e4013426780fa06d60388079166e0c4c58b807b00ba06540da8b85035e29ec54a834108f506d602d805d00e201e459b8313162e01ec01381051a7a282c3aa82ed016a06d4122c14914f501e61338c5b1aba091403c802684cf01f401382670376015c54a830705da03943c34267804e099c13cca95060e0bb4518426780c201c44e489cb00f61aac0768857165a291c2458c3f01f21ef4505424580ba016c62d8d3c8453168411742278fba0a543f7420b995a20020a2c7b509ce210a03dc07106222bfa03cc861152901c62ac8027198a15640138d630ab2009c03e807080e701cc3e182910fb901ce14582890f7d01c62ac802700e2017402d81af152a01e413e80730ea61d5435a89a90ea22f4414a860b0ec501e62ac802700ba06bc54a805b00820d7c18b801d002e0d5c00d83130e9201e43a9807b0eaa08043a5820b0ea20a543b1860b028a350c233811f0e8a343c1338245048e090c16e8deb09922f34515875e841735240fcc4e70ec101ee08e8289041501e63a48559004e01c402e81af152a01e402d8b4d03f21d5408e807b04171d14113875083f301740d78b4d0eca1d3c54a835f06ae080416b853304161b4c2918bd10ec62cfc2ed8b4280f71d241ae801d002e0d5c00d8121023a0a746a187450ec610dc13c407980ba06bc0fc875500e61d2408e8745044e1d44144829d0ea60ac43b1407380b609f43a9828f05121d8c3a8860b045203bc39f4071802e0d5c03c807100e6017402d8b8503f226540d787550ea62a5414782890ec601ec3a84a4f80ba0ae402d4a3183321f0a48cc00d028506c61af81b11231231e0708023118d28b62cb84a494572c8425b8b40944f08e45d94a178cee27e60e68cf493e7103464549e386de00b40808065139f326c5ed49cd9a8232a24e3c21d010e31fa4e1c237173232524ddc555004d26e60ba8b950a5926d666a8c188da32a840e089fe87db16ac1f6440f881e0ca20d6c4ab035a1292261c2430c42130a0c2c37707f630b20bfc07d0da206140bf8c0716b51b461a686d093531cfc6a646078b8a163c32386068a3b18ec28e499985b207fc5e949978b96183215bc5910949045615b81148b131954447451d883e1572159c51d0b11032e06582e105652656157827c931b09941008300930f0b3417a498584ba0ad41804885880e10fa3b6c34d00a50cee01e833a8e73164c4474091812a02443b641418f021e140a0878e8a3b1ce439582528a371cfc6c941758a5a05d4299417182e2131418b801e88a30fec1b6846b110a337c28e851b00d234fc228498388da37d2460c025118126061a584bd1a4125fe6048a18866716c42d78332822f08e411a8116881f103c1d049199232145242bc9190376215a4b6c5e70be62f52492c4b7101124662f7860117a9231e04083ff073e309436a86db16ae1a1c5bf8c14910703b444148c1892231f244cc36d00ca2a2c638488b87f6378237dc41301a11bd6188848116dd08ae23183fb0de901560c0888b12320154115815a812f0e0436a8097065d1bce22881bf0c2214ca25fc5590a96030419fccc5041d0cde44c8678865f0cfc36a86d9065e1bcc2308c48807f00fc25f83368b0317bc2bd40a38b02028c37d85a2911f09a439346ed886a11e235ac2b71ae915e62ca8d4a84fb032c13e42638b2a098c11640af815e33fa159c2b311810ea664684a10c520ea421c8d528aef223c288437189e60dc4376457389de0de43764535834211ee09a849509e21ad423d8b790dba0a546b741c792c2228448e81c7198a252a0e3c4ff123a00dc4b085770ad208f41208041125e14d42568957092a067c0e3810f1286231c07c80b5035e230a0e3c04109fe15cc2b485790526071c4de860d016a176c1d9892492cb1b5c63449638082216c4da4961817a24724afc3df07b2199205ec041006e14d403e8cc512ae01744a58135032a06bc27880b5118e0a4c4de8bd90bb60084110848b0179231e497823d0482086410b8943021e03e413a8221118d24961cf892492ab00b4609492b8082271a490c0411369247e5a98d06923b01044b649178d5e30f226bc4d710851cf618783730e7924360e0892e8293))) (q (ReplayFast.packedGroup 6 0x1423dfcbab09ad1e2600e8017003614143c4476f862e0c445184763862e0c5410b8b328ebb1dbc3ee809310011d3e5a68226859b1f0c14e87be844f1fb4113428b862e0c4c16687c70ec2134414544258b5616b432e42cd859a05a43ae842509961d7a26bc4d7099613444214425862e1092299c10515f50b361ab835f059a14cc03d875f09961d743e382e389a21d82166c76302c20b3432782e28a43070c0e689e885c71d84171835f062e0d5c18985e285c7213403dc317062601ea166c76302c220b41af801d002e0d5c00d87550e9e07b442382cd03521934298875f1a86148455b846715890b363a781ed059a0d7c18b835706261d8417185e3975614c2171c25905c61d4c2f1875d168e2136268875e908f1d540f681c702c216b418b83150c3e186c2bd84750eaa07b40b0882d06ba007400b801b0cca350c0d485930ebe10ec3ab8521083e2afa056c315062602b41e2425b84b6168a420caf506862bf241ac1b30a7e2064270884888af18f418a8313015a0f1423a84568c7b18f40b0880c8c23058430888528f8f0d7c18b8311048a16440aa81f68a0f141c3e387ca8a0f142428388448c4b158c312482d86260c5c4168bab0ebe060426884cb0ec209143ae482d84021d84028c01700a10806273874a80a308040284449889220d2407c52110991f4e28f87d28fdb0a7414787da8fc70a3c3fc47af85960a3c17a477f8f5a0a743d7473989aa2102122c3170622091214bc4e7052d15c62738792881310242b843a985ba203a13cc46104f1063e0cc818e86e30c3c1b8410b82160ea2254c03509511c7e1be89808d6f09a447646a588e22d7a036c1fd00d916262c78588807f0df401f41e185ba07820b0c5d502c118ee6ed8d34811b1a94046463988ca2b7a317c1a11bcd15c62b886b6869f039c1a744cd852636421d8c1a319a10a160b0863d101a0a140ff8762850b01c40b0883d127e0d7c1ab83130a622e5c42281a909be1eea0d4c31706262eaa0b0c07102c226540388639145601c4308816103520b741428309046e099414bc317062609f42628848850b05843b0807102c218bc1d88611035228ac1af820510c214542848297050a1332317c161145618bc0ff87608c5f058451580710c2206a416e830906260c5c5a4884904ca09f2142c2dd0ba20a1415580d0852f2d3410782970ff506a631c885082c305841ed8a2b04d216ac30881ad0352227c182823d05ba2f542c883e5108d06a60b083db145618440d482a7105a1fb41f480930efd06a6515826911da01f4527416194561ce4038871f11b628ac13486110c5e23b42d582dd060a07940e381b10c7627340d481610b220454492463b835a01c431d87738ee6208a38fc3eb07be01c4532871f0c761f8a532c0710c76208c0498774945718f40388a2b0c762012515ca650c7a28ac3ee863d07b620041f480930edd28ae38f8a6491fb0c4418a8a2a8c5f18ec41f461180e21844317480f86be0d7412382d711f918be318862f109d18463088071101e2a241ed8a8b054e2a343f58a8f87d2024c3be42a7842e0a9a546c62f00e12a2e317882a951318bc31a883c854f16ac1af835d0b2a2f542e982a70af1203e31e880f00e11ad6415831b108918f635a863d06262a246a08b970f7613544254a898c7a21140d68a89107a0f9440e831b07b620aa544c63d151220741f581290ef92a2642281ad067a0c6c41585930b760eea423c81f108e0c6c4164773863620da048c0910fc2023c3b9480f8c5e203213cc2790c6a203a543c279100926a62c784e39352133a131c2631a5e15e2068c35d0036035427180d094cb215c0384a63862e0c446b34a5f862e0c4415b42798c8a18dc41f4161803a09e40b0447b8c8a11ea35ac6b500e128c62cf84ac9457164c1d949cd862e0c442c884ac8a1b0c5c28647978c6e1e5a31ec63d00e1272e1af835713570b646f747c78a0a1f1a492c05b040a0182430c6390f91138e22a8b92835b06b403883110a92155457d43bb8f7620742718844828b0eec0a24225862e0c4400e830b094a08940ad47d78b320eca3e6c0b504ea28ba368cb4d0ff518b61af83170622145428881b7048916de36881cd038627922bbc309101513ae27184eb108514fe18b831310822eac3da44d79092136c420426784ce21220d6c071035a0c442ab85551531133e2d685c517a906ce0d984d7102d06ce26781b2899b06243fd42ad883e1e32122c591095508061f5804c8367133440d41ad855a06cc1008313062e13041af81ad0a26144429f84cb048a13445d188428a7f0d7c15681b3040206b42898511062e0c4c2608841048a136c5d1884884030c4c18b84c100e20c44119823d131226744d8830505e224920d6c35f00e206cc0d6851512ce14fc156831518fe18b4100453f862214fc4d9420180e206cc0d68967040200744e642799a82056a100c35f00e206cc0d685150b960c4c18b84c10f9a218413c820109a22142100c63104021fec0fd81890fa909e64248631109908063188278835b0c4c18b84c1062206b4287859110ae080412243b18faa18e43eb41b383660d5c1af8cef062e0c44189871f135226ac11b826d0b6e13145ea83b10a5a17142bb43b1862e0c4418a8d7b09560ec24d5c35f17221c9c2c88510935308cc2b487268c67206c21bc4e70f61) (q (ReplayFast.packedGroup 6 0xadc168805103e613943dc8047073a1dec08e87a308ae0fca0f6c1ed130d0cc603d81f7056e0b44198880d128e0a245a687fc86630b4410f874f128d0bf628487c88543087c15082cc85cf056c18542d18ca204660b0826c81a319440b0805105ba081469e8b63144e1e54068877d023210143d242b780f609b403d82b709ca20ea15bc1f7091601ec1c3828b056e02d414a86d0856f0e1c4ca80710cca0d7400d82fd056e0ae4154843f01aa1e4c21180db147d0ade1af85150f92041428488f300c203b45948a43140e03e461f41e786ba079a145c4e500f507de03d81f709ca1fa20fbc3170622167c0fb8159095509b6272884e83ef167c1af8317062207da0f3c59d1205078e3f9831b0fed06263c5831b0f1d05de0bb8cb48243165c267408f8f3602b4409407b811e1ffc136881500a20d7c1ab807b031207cc0f687b10f9e06a4296806d02421e6a0c4c26d102a023c3ff864500e201ec33086630b1e207c1688ddb062e0c540e3896d0bd615ec2de85cb0fe20cc43ef812919621dc203dc08f04da20543ff864500e20d7c18b831500f62074332818903c613fc28887c70b221ec45c682550fe20a3c3d786cf0dd214742ae8811083623f20f1c08f04da20543ff864500e201ec332831706220adc40b81e309be1ec20f1c1a9099620620c4c07b0312023c13688150ffe191403886651bb60d7c18b831503ca07cc0f687b10f9e1f1c1738511020a078c30c870e8313023c13688150ffe19140388665103a0d7c0e381f30f621f1c40b85110a0a252a03dc189011e1ffc13688150c8a01c4323807b099d06261368815011e1ffc32280710c8e206c0e381f30871023e1368815011e062414582dd0c96079c11983088873154c3d84437857a0aec030428b811e207c13688150c6a01c432a86330c6a01c432a85688313023c02881ff040a1f3c3e28dd503121fc20f3c64b099e01c42c7863f1035023e028881d02c20a2c327881b011e081c21b408f903a0584145808f0f9e193c40d8313062e2d242688818811f17d440e81610516193c16e808f060208dc1328297062e0c541898239046e0f1430f84c8811f20740b0828b0c9e206c2bf826d05ba18ac40a835f050e10e43b8825b011e1ca428a87c50dd214240f38ab508d6157221cc81d02c20a2c32784388beb20740b0828b0c9e09b42fa8439887218ca2fac81d02c2193c1fa408f803a005c00d898505721f7c04786fe8873011c028428b851610e43d844ad83de2062145c81d02c209b432d81a90f8e12b440c426d851609b42b4c81b0aa70c5c18984d117562062136c28b04da154c40e86531721154e14581a9103217543e384ad8996205a145c7b1086e206c145881d02c2193421cc1ef09aa2062145c4371036194c03889a9103e18dc2c487fe82a7071c0f283088197007400b801b07ba1dc4091828b0dfd028e414881b0636210a03dc317062615a42cb87bf03f501460658071014601ec028875502a619045a787610e920fa408e87448537055425641e182aa217a0a9c0cb00e201ec3aa86370ec9032e0a984d10195054e05180510ca61d82093c2170b3615ea065c0a300a219240f7875e814701ec3aa812700a2007400b801b1a8618c403885f9024e014414d84390eae0c5c18a80710bea17a40a9875104a2078414487530432032c5c6857b0e921d942d885ab0eb2028c3b041e180a2049c2f485f50bfa078214dc12700a20d743a3843d0b321d2c03885fd0bd217e40a98751053607860f0820f1aa2071a158c2990f81054e02881270bd217d42fe8317062a085c2bd823b1af9049e303801d0036005c6a1807b0eaa017402d80510c8a01c46ed81270ea22f7c0a9804c824f01ec3aa864500e2014402e805b05820ac4093858f0c190ac6028805d00b60b0415882890aa602d2306c07b0eaa014418b8315038e03042bd82890b961d4a303c07b0eaa014402e805b058207945c28c5b0c86352430586070b1e1d443158765132e183416887530b7a0cc2321c01d0036005c6a1807b0eaa079402887610c8601c40938751042e166c2678662824f01ec3aa87610c860144129872f173a048438587490ea6032c093874686630a2438580b5041e1b3429d83308aa7154c107804112d90ac6028875305621e6223dc47b100a18fc405474b8c621d6a13cc279150d18c603d86450ea9078600e801b002e350c028835d062e0c541ab84cf0af61d945e281e10911178e11d8247060110ce31a863110750c0e21987d685c71664267428b86220c5421c83b283f70c5c18a8267028a16bc0f78597171d07e6318863f107d07be18b831302ea130203dc05103f60b740fc85c50b5a01ec0bc8317062a07bc2bd85970b1e05120f7c0510466071c0f281ef06060aec3a641fb83f201c402887650c6216243b041f980f6014432a81f883c30a2c3e1407b80a21d2c0fd81e100f61d943af85e30caa0b8a2f1c05100e218c45d1876083f71d2c0ba89cb03f60994028864b061107ee1af831706ae0c4c0fd85e28a47148c407476f849608fc4b6428b888a111c0568758844b05643b7410786be1444083851484030ae41124051840201443b04201851608022b8c5710f0108961af851504491dfe3bf87ba84cf09f41334297852e09f43db47c388961d220bac35f002e0d5c00d831302ea05c429640518516) (ReplayFast.packedGroup 6 0x16ac1af835d003a078c180862d0a1a057c05c85d317aa252c020850712ae0ae40488140824b1ce43da4121862e0c4c26b8bab0289047618b8311145904660948778819f04840fd8119019e09e403840cf8232033c0fd812100a204746ed812503d205742f3896d024e01040f880b482bb07ec0908119023a02542c780cf03661434028804b003a015c0ae41b383f6048408c811d03d204940678d49036507ce02b8050836701440d981f180ae01ca0f4c2190b960a820d9c051016a156403e80c0824b04640fd8ddb019e02540288317062a0b042fd85eb047a08fc0e3894b03ca04140ed804b033607a208cc11900a2048e02580948233033c15e811903ca0c1c2f1812303e20aac4b64123819e0af408c81e5060e195418b8311145a051208cc0cf057a01440fd8121012a00740e380d5060e178c32a896d00ae0464180825d02b60a2c0a240d580fa0142067c1fb0242035408e8925019d0466028804b023a0c5c1898118819f07ec09080d5023a0254028804b062e0c4c06781198486272c2648266819f0254028804b01aa15c40fd812101aa047421b8301047206cc0828dd506ba0c541ab801b0626033c22e83c50232039424440d5853606cc0fd809500a20d7400d865501aa0864120823d038e35fc020894303ca0414024804b125e033c09181f301f204943b440d5853616ac0d9835d062e0c5400d82a10bd6172c2f480d50552185c2a58250855304841548094853707ec090805100e209e414d806082471e343ba8123100906ce0fd812103660abc038858904f10abe2d5835d0bf217ec32a896d038e35fc02082510d2202d20d9c1fb024204740d980710bf607c4155896d124a178a155c233038e079418042a980a2012c3c081ef09aa1e42136c04b00a107ee04a805100960f9413681fa854316ac2c78bd485370aec686407380e61fbc15887da85170c5c1888dce836301044ab4121812a014402581b104da04840a2426d802e006c189823f041705c414b41b18b1e191c271415386ba0d5c30d8458812b028c0288017036202540a986110c7a1adc103805282a7028c2c780950362005c2dd8052812b06c40388095014601ec1f1815304da0fa4145850f04de1dcc322820a85170144308863d040a1ada136c15301460d7c136858f0b22145a137c2bd198a0c1a0a9c1b1014609bc0a9863d0b1e09b20a9c0a307c605842d5807b062e0c540a9857b14be163c35a426f8ac609b6051826f0e4e06c6189807b014636c404a85ab00a206c44b6805706be1452131c263101a0a843ee426384c61fac14c87ca84c70a7c16641b183620c5c051807b062616d418884a50926025402880570a0d06c6189807b10ca0c5c05185b506221294323817503de157c291805100fa077c0c4c4dd0fa1025605185ab00f60d7418b8311062a006c18980950b1e06c43238db10af625b42f585cb0bd20354145849302ea12942af81890a7609420d8c07104c606c40e385511295098e0d8807106ba071c0a980411afe250c179878701ba22c405a41b180e2028c04a858f04c6133c2c4827907d20f6c04887970f0d025605185ab04da0254308863d05ba09a435b815303620c1204ac263014616d42d58317062601ec6d88443051609b4646824512b6062404a8491104909b613180a30b5601ec18b8311062609b42498db10b6a110c252828b031202542468824812b0c6c04a87e485170c4418a83b284db028c03d8051062e0c540b086110c7a0b7413486b7060a081452f82c70d6a164c5c6426384c6028a128cbf70169087e07688b081730aa405c41f98fd220a404a879283ef1eb43d980950f0107ce3c081f30f0d07c6123823d12d9078e11e83a883c3298c188801d05cd028e051807b03de1394269884882a708cc11e8152836710cc0fc8850823b11ec331807082370c5c18984eb036620d429f8bab09c21ee208cc119107e11243d3411982321e7c223879c8233112c226882e81730aac03040a380f6047405c84e5014502e608c80b9023a0c5c18983e0817304741af81e10a22078c082899500e2199416e807b002e006c189849300a6141c5e980b905720aa422d83bb091a1e2441b811b0f41078e0f0899500e2199408e835f0a2201ec0288313040a078a08cc1e100f60464328807b023a07841af8511062607c41ee81f7043e1414249421f89b6213a0fbc8070eee048c3c741f180a201ec08e81e106be1444189805703c7141c24941e186220c540f1830303c6192403881e1023a190405141e383c20bac08e85ad00f60c5c18a847b00e207c40fb82e30bd61dcc1c380b505122d340f141f780f60c4c6d841f18b5a1714093811d00f60c4c3f2831b0fc236c417141e185160782093c317062a049a0f0c11d0146202c17182dd0c9608cc0a9411d80f6139408e8121038e079411e823300f607dc2bb8597062e0c440f981f10f7207843e441f7824208643fd85ad0b8a1d8c3f48597062e0c44324864b1076202c1c381f303e20a2405a87b90f9217ec14d411d80f60c5c188831503ee087c15b82d10662047414588290b3a2e3416284350765047603d82b705a20474272880a823b07dc03d82b705a20cc41368857023a1394128858d050e024c3bd82cf0d9e1ba404a839f0f2617842ae87fb055e0bf2167c05103da0bd43ea82cf0f461154052411d80f6))))) (q (q (q (ReplayFast.packedGroup 6 0x32e11281208173007403881ad06ba0c5c188831505fe16741d985f907b2240a058c35f0b3216742884091812202e2056c07106be0c441ab8612814b01c418889a2814701c40d685fb062226244c5896c812b09f4047c26d003901d62da8bd4805703cc015406d8b6e2d6200ec09500ea047400e809500e206b4028835f06ba005c00d85ab0b6a16e41f483cf0c9a194c5ea81ef02ea174c0298115019605a403682df016101d618b831309ca134c274884917561ee200ec08f00e206b408d811d01aa04942da8bd5003a18741d48660803b0c5c189808f02360d5c08e80d500e206b409285b517aa048c2608095022a0c4400b80a30196186c00e83ef00a602b43e381e300ea02942db8188814b01c402883110406141c68d401d80a2007400b804702ed028e18b8313011e046c08e80d500e206b409285b517aa048c260831100a20294330812901462662094c05103fe005c5f48052814b023c08d811d00e206b409285b517aa048c0288017014a32d402981fd17d1029608e808f023601c40d681250b6a2f5430d8317062a2e34327831301aa048c2608311012a0d746518051002e006c0b4805309b2029406b81290af2028e31684a5014504a603880510622089c09482c503662b3a094c0f500ae0b0a092c09500e206b4047835d0236047406a8ca309ca01c418881e11076057c57b411d812a01c41888313133a0d0c4d0411b8b620fb206ac09501aa2f5415085970235035618a8071035a0c5c4b68357012a023c028835d0622005c18985630b8a12940ba81ef01460fbc0298115019601b40fe80d4822b01c418883131081032e29187d30fb1028e028804701a102560f380cb062e0c4404a8125022a1f1c25284ab0372058204ac07b00e206b4065809512da133c08e80a2824b2054065809500f62f54047881100e206b41ae8311103a328c20f8128822b01c40d6864d0147028c40b40cb80e206b42da81e68147132c256408f80e206b4092808f0b6a167440d84db102d023e092808f07b6079a047c0a3024a01ec5ea80710622205408a82e3103e032c0ae8af9088e112c047415d80e207c40d640cb824a028c03d8bd5022a01c40d6896d102a032c231815d03e3054c1e481e79036139c21c415d80e20c442a58b06822b049440a80a300f62f5406580710622048c08a815d08c61504584415d8146049403d8bd5022a0c44065881500e2119457c411580e206b40a9861b17fd032e0928071035a18ac18885bd022a0f6c23b83dd10362bdc3b880cb103a15fc12d87290dd2152c2ee40cb80e206b432b80cb0ffd04560388311022a04a657b80710622048c2a08b04822b049440a8071035a0c5c18985e9024604541f183c909821dc440981531032057440f864f02521ffa0aec0710622111c28f8b08822b049440e835d120601c40d6862b062e0c5440d86650cb604545c687df05661fc2092c15d062601c4188812509ca2674051801715da07842c983e317aa014c0f1854b15e507861c3883a824b014418b831303c20f8c02381250246130446a4125814601c418881e111420f8c0928bd483c30d0c0f041e380e206b41af83170622179c28a851102aa12aa091c071024606b20f0c15d002e014c051831100e226840f181ad00a20d7c18b831503c21f1c2ce81e70cca0ecc1d48265040e0c0415c8d4705fd078618880711342078c1af851103c22bea0f1c071035a0c4418a8599076617a45ea41e180e20c4402885070406153454c415d80e206b4188831507b611dc1d981258b3a046a091c61902e9033e0808450814701c41888313133e02541a189a2812b01c41af831106ae16bc2d68cef1032207c28f89b280f701c418888a080e3014409180a3012a01ec03883e5028901c606780710c7a109405183170626199433085b501a21314260823f0c322f52068c1250996137c3db4095867a0252051c051062e0c44068824509560c2c051859d0b3e259c02581e081a3057404a80cf01a20144025816102b20786028805703ee139c0fc416186be14540f0415f9052107c427415d819e01c431e85b50a1a0d7c0dc851481a3033c038863d12be0252038c09502be048403880d1012a01440f180cf02ba05840af865b05ba0c4c0f88205057226341808237172a0a5a0f8c35f062e0c4428a82fe83c701c406880cf03ce0254090815f87be01c20aec071019e057442783df0129057606781e3019e06a40af40d180e20f6c1ec80a281731e2c048876701261e12038c0b900e207c40ae805101a2081c10281fb83c204820f8c2dd04d2193c18240d180e202e416e801700360c4c5db8301046e0994105407181720b7406780710ca203440b0882b03e21fac614806083e319440b080cf151e033c02881fb0145078e27387ba80e302e406780710c9e028c0f881e283f7213c273804b0f7507c632780510242012c10041b3836620ac3ca84211079078e0ae831103c634bc18541e3817201c43278120836709ac156878a82bf1344425407185ba033c03889950d6e223c142862482bb033c0ae805106be081428a415d8172033c1af86b7014609b428a86b705ba005c00d831303760c0411b820a8173033c0288611017219640518141809607bc13340b9812a014402480cf0172196c30840d588ba2fec1e240b9819e18442da80cf00a2012c15380d504d2) (ReplayFast.packedGroup 6 0x4d46b4422589e2322210bc0dd01f223bc13a81fb0cf1030e07c827501ba030a10ac02d12e2150452c816d14b9084e36a8c24841706940d1820e840f156454f40978a822cf453e8c690d5a025c59c42058ab22af20b9cc690d5a05ca101c0f9040a009a0b9c5410ab231a455d8097157d006e63486dd0daa1aa4370801b1181056e2ac88d681430e0405040318702080a00ac015006205cc0ad420588de0f42101c41109fa0512100c105160507fe1268247021e2f1a0fec13503962a7c03e8bd110fa28d20e5c1cb0e4507ee34686af018507e603e805a814f01dc05341f780ae22ba0bbc177004e0bc406041f3880e0e0c0a241f180de26320f7c5ff120d07b630280f3110907a623a802683cf069c2ed80e9090d078e01b818d1b421ef20f0c03719862a720e5c1970382245c33c413383b614ba001c6f10dee1c0c341869f085e000c14e8132836b218c58541b390c629aa0d6c9fd006e2a7a0d4c9e110ca29aa006c00d0e61062e01b83fc810704d40e580110d8a020c16441898702057c0ba417785da24b20bac38119de2dd40a2406d80da27fa057c0b30ed9005e00b80ae82cf005c0b34171802e17920b7c017192105b600b887e82d3005c6534161802e2f020afc0170b8d057600b8b7c82b3005c6504153802e2dba0a6c0171695051600b83628283005c0a6401f802e007a094c34d18c1049e0ce8c1e824b345c2f64123891602c2090c34d090102c6278819d0161047666a831c823733a463740c78382031a081c221015b0d3461a80ad10ed03562218d8f0bd22e9421e40c784ea10040818c870cf21a3435780d5018d04661a6840e822b0e7c18687030dae1b942168c1909da312a04fc1b90942027a083c39f084d0356006818a800b0a7400240a7802e2f441c28453005e31b46028b8710fe044c11c80a710f1034600b8c6d0bca033402d40cb8d5e253205cc39918fd02c66d68858815b0ebc11740a58b5e377204dc19d0135028e0ce88588143187c4dc409f86560e74030851701b21a1204dc1cd123e307a04ac3f700e60fd2049c213042a199a048c5a104be08b2047c16d172901ee61d832880eb105c2e140738b3a2fe2038c54b1585014606e862e8007027c001809a803b234c5ca88d480370d0c494401780f601c40d680170caa006a00bc0170afa007403d805109fe14341ef801700e621142c5882a80e7005c2c385851049014603d8071035a0144039864702e901ce02880170afa01ec2d5807106be0c440398511135a048c5ea405180f616ac03881ad06be0c440288b0b136225b4288807380f601cc1af80170afa007428685150c5a024c03881ad07be16e4083808e80e701ec03881ad0caa01ca028c01d00a201ec024835f00ea024428a8511048a05641ef808e812301c41888d1a80eb0c4403888a100f616ac0d6896d1a35005e03d8071035a005c03a86470caa01cc40381ef036901d603d801d00e206b4028835f0126025432783df054e024402b851500e9025600b880d00f616ac00e8071035a0d7418b8311062a0c4c1ef83e50b6a0f4c21d8801100a1984401838b083e2e342d483a315de269c4d287ef0df22f542df8675024612d42608808812701ec1f5801c802f007400b825504ae09b403d801d07d61daa00bc01705d6006e03881ad00f601cc323801d00a207bc00d407380f6163c0f485ab00e206b428685e70146143c0938072802f005c10b807b0b5616545ea85bd05d6007403881ad062e0c541f283d30cc2054c0918b8d003a01ec1ef83e507a6024c2d48317062613041ae843b00e20c4404a8b0515ea26bc58483b70772119441c87f5097612d43604095803a01ec1ef83e507a6024c2d48317062613041ae843b07d601c41888095096e12cc25c899b15e22bbc23287f50eea208c16580a102dd02561ae843b00f601c4188884b1072209c3fc8537083e0a3c581862d159d024e18b831309820d7421d8071062220cc410882f1062107c57784b71609005e175807b003a005c2c8850d0c5a0f7c1f58092802f0074028804b002e0342049c35f011e1454131850d0a0e083a047c1f3012101d600b807b003a01c40d680510b6a143400dc04b01a1005e03d85ab00e206b418b801700360c4c0f78171098208fc30c807480f7007403881ad06be0c4c04780b1014a02542d780ad07ce144432e8d1f0c321d8c1ec807b0ef61fa4049882880f702542d7835f011e02942888071035a02c432e8313003a347c30c8763015a0f9c31583d900f62f542be875d113614ac0d485a30e5e2e7427387ab0efe07b2056c0a5016201c433281ac812b02c404a801d00a22024056883900920462056c095109202c44048259014a212c2bf808f09fe01c40d6862b06be1444212865d0b461ca437480ad0ec616f42e887e30bbd02b604a801d07ce1de43f3809307b2209a052c08f00e206b418888a112da02b42a080a48163023c03881ad062602c43b780b903522e540a240b980a202e41038266817301c40d680b106be192c1ab852d011e17ec18885e312da071c2a189b08163007402880b10096099a058c0b906be023c03881ad019614542d6801d00a20c5c00b801b062613040b88619047e2f5405881f300920242065c25d06be145415a8106817300740a08050811f02e404781fa8173032c00e805100ae012409080b90121)) (q (ReplayFast.packedGroup 6 0x6c00180ef081a0eac48440658ab209a42a58559000600b400d80ef081a302454f897115860e041978c5111b1000e0018d630a960194001809700da027c0dc87bd04ad027e1008a0c80db019407e8343040601b4016806502de15644b88aba812f000c094806d82b60196001836700ca01b40d5807d198a06041a1854b0e361bbc33b834f03ca06b40168b5d00cd01b61a1834f04be152c032800306ce1c6c377867700da15640d6893913c901b61b380631be200b41038067015a16da032c0031ac6152c1a1836708d60e2437b869f0de21c0c001825f00ca04a403680938ab209a2036c0e708d60104036802f0f7a063463680f7019204b40a080ae80db039c49a8c35075e0e9c1ce815918a6283a032c34306ce11ac1c486ef0cee1bc43818485005a019407b806d094218a40dc8b8718c2027c025836109f231dc0b180d70b4209fc11a8b9880db0d0c1b3846b07121bbc37086771a5a01b43918ac880db0d0c1b3846b07121bbc3708cf1076a19dc016806501ee37c43918ac308260e0422f861f1375000e1a1800300da096403680030036095c0498077012e080406880fc812f13fc082818a8127006c001806d0126095c03b818d01da03c2049c06d0006277401b824500db000c00d836700da025c049846b0e361bc436b8c69006e331444188f513fa079c4fa4093812e01b400183670e361bc436b80370125025e036800300360d9c04b871b0de21b5c634817300ee152c2ac827d03c203441fd894f154105ce1b3871b0de21b5c63481218ab2279204bc01b06ce152c0d4871b0de21b5c049807701a215040d94093984a2762036c01b0a9601b4049888300fa3314081820e812701b42a5800300360d9c38d86f10d061a8c049821f012e01dc078c55904cd025e00d821f06ce1c6c378870308d6156406080e9044230d41a683af073a08bc6298983121e07a44f6409383c627bc0bd802104b6083c0768061032a020e0788c7c80db152c001806d198a00dc4f0406d86ce006c001854b0e361bc4381806d0ab20a5a036c06d00ee1ef40c680d11b4101b64f080e702de0b4c4ef40038a96000c0368097010633140494097812e2c0a049c17304c5020e2a58003010601b62a0806d012633140da409380da0d9c38d86ef0dc2088c258867716b206fc37886d7005a25c40498c69198a2c1c297861f0aaa2c32036c3670e361bbc33b86f10dae15040318121036631a403641b390c629b2090c3670e361bbc33b86f10dae00b44b8801b012631a410380ad82de1c8c54e409386ce1c6c37886d7005a25c400d81b302de309453440038a96000c04980ad198a000c04980fd8a8202de2ac8abe815b150459e40938006152c00d82d5016e331400d854b0006024c16a80b71106083c110807d015902de102816f0ab22aea049c0030107152c53e8559198a295a001c54b005a006c1b388990e3625c407b80ff01fa1bbc33b86e116b2088c67884b10b4e0ed410a808311060cfc37886a301fa03fc001839d0656122c05140838dde19dc5ac83b5042a150404981c101062b22049c6ef0cee2d641da8215037e07040908083869a0c9c1ce8003043e0302001c6ef005a0c3c010809301ce19dc5ac86f108d6000c05b808282432b0c0908904842b150410a8217198a2a0a10bccc51502104c1c0855508be187c54242158a8208540e08a5c842b07040feca5b02de296204dca5d0c062a8200dc54b042a085c00d8cc5006e275200dc2171ac6085c6628215040628540168887041e026c526807d00ba06544b8822d02ba13b400d8c0903f9085e1018559042a288c14d8b8700ee085c4e8429b8ab2080c35580c1042a284410b89d10f7a0654301897e842f0b54510816d0a82289210ac54b0406085414d807d006e221c5c2805d041e065410b89e1026a0884604829d93c227f447a8b788537331410ac2031812156410a8a9f04fa008c14e42158ab2080c35580c101ba08545c3807701020a8414d89e48543008c14e8d0513da05b4147429d91de19e433d86d70dc6252210ac55904061aac06080dd0102085414d89e5014e1504550429b91de046c33d8a9d0dc605b44aa8aa0842b156410186ab0182008c10a828b051e1ef40ca8603052f150452e428f8a8227c2145c0a702da275c4f6828589222ee210ac8ef042a259433c427d91a227ba13cc4f5086205c2136c1990185080e12f82030d96156446b86cb143e036c040824113d623bc07c811b0cf219ec55d868d0dc62ec44aa83f907422afa135c66d06a63462101c54b04be080c5818cc504c7156454d425f8d96156412f82630a96288a131c5590406097c50c826304822742131c3670e361bbc33b893b123a00b44b8847d14420464512425f8ab2080c131836704be152c54f42698a96370a131c36704c6097e235871b0de21c0c12f426782060302131c5590406100c12089e484bf30dc6d9425b804203ac0d182211232068c1108c3284ab0084652420384aa358c4318255040624f412bc55913d5080e2a582050a8232342ac8abf01ea287c47d820284ab218c12a825704b3152c66280371419095e2a0825510c6056c2ac855513d62afc01388fb01ea063212ac86304aa152c662809684ab05cc122c55914ad090603b8d5d17dd08e60708081026a09d4335868f17d9046e016811a845b331452542278e46) (q (ReplayFast.packedGroup 6 0x884072809d02e2001c64980ac82eb008463e885902f603020b8c6a716fe314c2ac8aa8815b2c640568aee82872a9c2018a1a8237046c529819914c1046e0ce81970181045e2ac8aa682270d141ea410b83c610641ca854e820f3064382810682070e7c4da40d18ab22a5a063cb950a5d00560c08015139102166038085003d0196010813504ea067411c808104d50036662800c802311a46c6400d800613d40088c8d037203640068d3911e6057445980b501f601944a28a1d1482291c068846913c6274a032c01101f600340dc88f311660c1c001817709ea057469c80c70216019207dcb870436010c0b040c7816a16c4126823b048e15842b585ad1382044c5cc828101f6232445f8291119901960088c8d001a06e447988b3060e000c0bb80b509ea057469c80d900ca031c068c1710d8609e2063ca050222034407d88be80cb000c06380651565031e001811b0682040a008c00d00060044063840d02e203bc4ed89e917a2018410f80b504420bb40728117115a242c6864117845e16842ff8440818f004400180c7014e27a2063c011000613d40ae86ab014e276c5028c09016a06644e989fb026a25f46808b6a8023000c18784f5005a004452a815d018e10340a280ef081a2acc4b7891d00c6018410f8195192602d433c802104aa088409a86a300fe050c3078ad50ce605e408b82e1087e110469483dd19cd031e001801109ea0574559802d143a31bc33c868d0d5625f405a4011818e10340018c0901de087c48580b503320044001832d14ce256c0f4414196ee0ec2008c021005a0c3c0a087430cf204d40e080110ade056e03f8ada828300b418780f70c1e01fc11340c789ea057400180c7148205043558679016a1a34357826c818f000c27a81010e8619f434d80c7032a22cc0ad8d470169056e0d18a1314f603746d440c78d56000c08087430cf21a3460480b5018e28bc3e680dd1b01031e001815b018e284a0adc02502b505ce11e82aa82372be45178aff08d225ca08cc03102e903c6179846d025d02666498b26801b003400180f1198a2ac2006ccc501e2046c04c800306e600b408c80b501d622ac50e816f15660fec2328101192619e433e87030d061a8c34d812917b230d40978a5509160e7401082210852027414f800c828300b40018c9311de290208dccc5023504761fd811c8237000c0788a99068202640168373023202d44638a1d02de1bf45594119843e22ac50e40f18282046c04c802d06e6000c39086790d1a079408c80b501e205cc0948a72823326fc4de821f147e046462e8b268283046c0c48099005a0dcc001818b02e606c44ac81190e42070453a867d094e1a6c509821f028202d20c5c02d06e6000c0ca819900c202d4076819703c10626094811a828304042328cd88237062404c8003028229cc57b8025023602d40d1815a8237000c47d811a8283062404c802d06e6000c0a0834114ce079c05a81a302f600b41b982ed026d050604c800303ee00b41b984f5000606ec10f88b1177a03642ea81e70006062c0a083811b05079e10f88ab145d062604c800303ce2bdc1a0800303722ef427a8513093e12644de8189164e323406c802d1926040433e869b1b5207f459641e7837213d42898499093e2ef464680d9013200b41b9800303ce0d044d081890e422be433e846502021a6c4f18da9016a23ec57f41e78132000c0f381fd91f607de05a82ed0205079e0dc84f50a26122c04c802d06e6000c39086790dae155c0f3409989fe02620f4c00314f60bbc08141b59af206d2081c1990205079e5968c1915fd078e20c84730732007a0f0c8ab142506d625784190ace12aa0d9c8f71901062e1aa821282e700840adc17b005a0dcc39086790cf61a8c3718c7d09ba37ea081c02d06e61c8409b867b0dc624a2064c9330a610266001815b140e3314064815b000627a40018a03013227ec498892f09ea0cb40738103067a0ca463083270916125c4ed8c5502e623ec30c85e7016a26e4176822107620d6c35382730d920a8a0b9c5571415040e50180e7126224bc094834d186a2f644ed83af074e33240b98d5d020602d20b9c9db0aae282c47d85e7016a08bc5de822103ed02661a08c250db62dfc34386d516ae0e7c01186fd013228140b789d282c733340a2415b806e03340018533129627144a040cd82e205641c28bc9031a033407a408988e6007c1cc808882b306ec3de4141873e0d0466a8c2481e3066455840c98192000c01b8cc5140d0326064800301e227a4001819713b5046e2ab8b2c81fb13d46468bbd0bce23ec677851318fe105407a40c9800603240788195140e0344030805d18c2128427a804b057e354a064c00301fa000c07889fb01a20d0406440fd940624f457b40d181a227a2078c1950f7903460cc80b4819327ec5038c2511f6087c36d8a0b13a62dfc2368daa815f15644dd40ad88260e8204dc477004d025e012828480db0cdc3a140658102046a00dc5e70cb9000e03281f9000603bc1a1801a80cb0d0c001801b00ca15640368911051d01b62ac80650006006c077891100da2794011854b04fa3234145406d9812000a032c003003603bc0328c8d0ab2025c03680610d56065406085410135025e2ac8003003603bc0328c8d09fe05bc03086ab032a030403682d503fa180c54e406d80ca) (ReplayFast.packedGroup 6 0x179c2d58c7f003200f427a8079001a24840a8864713720d640028c8d0a1e17ec2fc804b04862e5429782e505be15e46dc80d701e9012e2d581430af23252023c4f50191005e2f38c7f011e055c0a784f50142143c32986470a5e021416f8097008e010c025814d002e0e4c1f740198a1e13d432383df07a616e44dc8359073600640d9407982a2001403c826f1919007600e82370272320203cc121001a00f4490800509ea126424f811900f102160428c7e80f300f40068151198a0014287849f094213d4053817502fa34e4066855700f105f630484790b8a13dc03c4175894201e424285570199029e5c88b97046e08d431380a682df374c65740c784860b7416c80c682a300140dc8bbc810b060c0a780851b79050e65a85b919cd03365528a97068a033209dcce700a609745f940b98b5a173c2bd839507220fca053c9b90a5e0e140ed4017872e005a03cc079162d005e00b83c4807b216c01e40998696050a01ec03d000a04ec1be84f501321c7401e84f50a22001404c813b093e3004645409986fa13d4677403d86fa029c01e8035017200140db837d19f204ec1df816e807b001405381b711ee0df427a803d013206040c189ab0611026627a837d007a26ac04c4141828211bc2348dfc8133001405381b71bda021e1be803502160d2c01f8ae2807b001405381b70132055c0a7803d010e17bc13d82c2807b001442d817d03060df401e4099800a029c09d849f013200140db8ded06fa00d4085834b007e2f5c02983bf015632d463f85ef0c4609ec0a882c2807b00d4085834b007905be27a8cef0a3218042c0416d86fa00fc199803c82832cec56940fd88ce371201ec03d038a093a053c00510b6323464581b906fa13d407e80f5082e029a090c00501e306e462c40b986960cd2043c37d006a042c42d801f0172322a00dc087138e186400d409986fa00d4085885b0131025e0788096823702ac00f410b8b6233da00dc01b18ca1972078c0f105223422078c87305322202066caa91a0a286a053c513173e362a04ccc731915025e435886d051221ba044c347081d00160028083806e029c0664005810600144f98c8b06fa00d41a58d2117ae02ac65c88b4800b0014041803501120c646628097140629cc5588491013228fc07c867101e213d46078111021606d405a88a7023621a204cc005043e02d40728005012e280c5398089004a020c2488cc5156205ec0b7821f016a068c04c8b2702020bb427a8c0f082a105c4df885b006a04bc6d4812b08c22cb4059834b0e3e014c01f857b030e16d42f982650cc9026634c86970d4619dc0a380090131025e0418671012d03c606c88b104a1025e04b808309ea303c044831906fa00d40da834b17ae0e5420c815f19e5025e662800501060df410f816f016a03a404b89db14aa29d408084650241025e002821f016a03a40b7808309ea303c1fc8cc5011212440788491012e2aca078c465020d0226002808306fa13d4662885b0112303c54c8a6713f62bdc1fc817b02ea28bc07c80df028202d447d8aff17622f9c07841418282037c07c837708ca05b46db4175998a2a6427a821f02de02d457c80e903460bb4080837708ca04bc34e86970d7a1b9c37981f4828319c457c411b8346015c461409782823062002c083000a046c66285590ce20d144eb809713d905b634c86970d1a19dc672411b8106046c4f9816d0d56001427a8c0f07f233142ac834506da03040ba8a2114b203e406e8c5f0daa19dc5ab8ce482eb0d1464e86f10dde1b5c62f8a1101ba1cda090cbdb0696327c34b411b800a020c66281210ce2156408d410b8376042a08dc34502360d142018c7112a228420b8c34b17ad04860028cc502de15641a280d102372aec04b8a5681a30d141a740058106331400280d118120482068ccc5008202240904005810600144f9816d022230240b689f3198a00d4068833d17ae0ed42ac836d153a046c50c40d18ab213d4607840b181205b435589f3198a2a7406080d1143100160418041011200d400281bb043e19c4085c4f5181e0df40da851702be042a002c0830082022427a8c0f07f2331401a81710b8219c40028175031228cc2018b0083131bdc34f86ef0202119c39b812f14520bb450c41718106010404484f5181e0fe4662803502de062c002c33d17ae0ed40b8810103121c3438887030d461a7c2ac846714a2030454d80e9085604bc26e84e9053e00120c5ccc501060104044816f02ea1bbc37384f5181e0fe401a834b17ae0ed40b8818986da0404233844e82eb31c413141718ab22a72044c4f5181e0df40b8808906fa0d24199840e811313d4607837d006a0d245eb803f078602220b8cd6106920ccc666414388ee18ea08dc46702110346141834b119d030e07288ac815b17245dc4083801a33140568a6f14022a940bd81970382020c2ab81f5162e0bb447d80b4810704d40cb817b0d761ae435186af0cee2dac1a8808315d902b666280ad11f602ba056ccc5001a02b42ac8a52815b003466280ad0ab2279a056c00d198a046c05680d102da030a068c0c302de034408983450285030e068811309220d140128bb9155102b618c8c3517b230241ce83af092e122c02084f5015a04640ba86a116ae2e0425f80e5018605c451d40ad89ea054c01081750d421a9c33b8687097e)))) (q (q (ReplayFast.packedGroup 6 0x318c08b8671008200d4030810f012a15ec2a080e70ab2297456289f118a608ac38480af09d21c1c00085e70d5235cc0048195028d014e1a48329197600d41ee83c712ea014a063c1170ce2152c06381031591031e3388117018d043e1a48327065200d45e18335168e043a08bc34900fa0ca44bc8326821f0f2c02940718c5600a201dc3471a220efc01d837f00e20ca2083cd39015504162f88c02820707942ad801a81870c1c06140a58b66029207ac1271ab2125405140f184ea03e40fd867913ee002400384c70321032613a84f3039a27e433c868d0d5e064c05f40a5880e07cc1c1847103de10245e28c8480e3029403840138026032206fc19d046103560ae803108e213ec5d28adc8123067c048401381de1034449837b078211c44808013178a330436f40c986f60f0420381ff0d4a03240a2873f05d20cec08782490905033e35480a2819b03e429240c988e2344a030c5b100c1031e2a28028817300142aa8028816b14e401440a7891e02c2052c333093a029201ec347007902966428162807b0dec199803c8143020401183ff01be041c60c8c3f023e2e2a02dc8e11152015c438404d805e07c402d804c813f176c24a8991013e1b741a98718813f33544c8409381d21194049409799860902049c101139e1afa046c17b091e008461e8d5906d5020e0018b1d14e221745924071866a348c08d406f804a0282035c68100d500a6041801b00e2009c55a806f011a01c400d8027010601bc55a81c704fa000c5558a9f08ce0da44bb897b0126288c0148109014a2b22049c003155603bc04f809280df2ad40018aab157a025c1a3806f064e27bc1ce809987f6119c07383bd084e002c38080cf193e0df45644097956a264c54f408d800632f45554083812e00e4041406f868e01bc0464097810630242a58083003601c455889e9012e2a944f4810106ee0fec2328347064e0e740738427077a1c040058c9f014e0df455b4097861e025a041c0710036009c04c854b010502961da80a88107029455881c70106100450e80ef013e36fa041ca99020a27a41bb830d038e123405a8a1d1b3613bc55b8083153204144f48377061a366406040b5804611dc0e380ef15ba027c1ce8ab7064a13bc33486d4814b152c5588a99020a27a455281010e8619e436b802d08ee0c342788c89143a2b741ce802317950266038801b0132152c54c810513d204041bb8a99061a0fec05283b5014e2adc054c03502e1029e4f485730d02148403440a582020ddc2788c788133152c00d807115322a94186810513d2025e080836f07f621ec3a140618b5e0ce200dc01b19fa1564082809900e2153459b8a0700c2290c04b8d3b038233b405a409794ee01845218105140e02944798195038204d404b8c86814b29dc012810500c2290c50380b50416037439b86a118ba020411085f719d619f40f588f9192501860828a0702020ddc20680ef004602940308d3b0382065405a806905da039433c867f0cfa1b5c35e869b03ea04bc095817908c202cc21f8add0ce60e74108833d09be0c8a052c0ef081a018401581bc814312546da8990813f00d423b871f06fa042c06a40998036153467d854d003601c404c809f12a62ca204cc559020a15340388a0706ee04040e080690cf21c0c6cb409796d219e2044c0eb020501e60018b1a8037156400d406f868e0ca419384a300f1006e038854d00de2c4c0448a7718122ca4187803902f6281c080802d0e86245400d867a80df27140378d84811302245898c09165211940738039140e278c04b820e807301dc01c40979a62121403b8a431226281a04ac03507260e3c254801e811305945038101138a30240378b29166a119435f81c90cfa129c34d8a4319b2121410740799b1222241bf803b1a22227445d83c7079611fc03c809480df32ec1d383491ac2216c38f808900f5016e0378bd280730d341948c3500ba016c0178be318ce05545b28cdb02ce02a401c408f805a0ef2019cb95011e00ca048c6af026a09540ad8cc6810b0ddc1fd81850012002c278819b03823082039c2610122014a038c073010a01c2046c329064e227423f8c388113126c01a859d17ae01d603a8035079602ac0a68968810b15640394083869617f404c82fb05ee05b203cc15f078e196c2e680b9028901ce5fe8ab280970dd4611404981ca0042023c5b100e5011648681c68087070c0e3402988ce00a201ec0890c29006e010808c80330de42814017833e15d2006c24b048e076c0524005810600140788005007a054403c85fb198a003432580c70a1e17cc180804b046e04ca006c4f5000a24dc662800d007a24840a880790bf617e40028b87191a006400b80850086053424c801b01e9005e01e8019000a01e4006892102a217ec2d58017003b12fc05a401982a2143c3de8005191a2e1c01e8079001a24840a8850f093233142f385f30bf617e400c801d008a021463f80f5008e105400d86210cc60f341ec816e808f0014006803d1242054403c85e70baa17e466284f501422e1c64680d9010a31fc2fd85f30a1e006400e804500960124250833d0932122c4e180f5008e105400d83650da6076c0b480d70a5e09c45a78d7707e20e7404b8117161d025e0a58b11023a2bb2042c96b0ab226da025c4991386131200cc005001a00f4490815100f2) (q (ReplayFast.packedGroup 6 0xfc054871f006a01f409e811b0155007e1be803502160c2c1968963069619c438f80a9007e0efc1e1804f00ae05940f58b67003e053a02bc30b009e02a41e183bf06961c7c338832d12c600fc01a8b6706fa042c011801f091a0df40f4815502f6027a00fc13d003e041c4468057020a06f2027c0a907860ed41be834b1a4200fc38f8671006a042c196896303de05940b4807d06ee12440418b51009e0f2c1eb807502c611a40848923021e0e7c5e8814e83df12340f7834b007e1c7c09e832d12c602ae05483c306fa0d2c690803f0e3e19c401a810b00fa020c00f8b51009e02ac1eb888300ea00740a0860b0296249a0f7c07d069600fc38f813d015200d408dcbd10235078e6b1837d03c60d2c33881e90286056c042812e83d307a40b281eb993e308a0f4c4f1061a123460c86d51116153408c41e799fa056a0f1c37d0696348438f8671006a042c0f1814f02be059469d81c1003a33b407282ed021e35c45e88d3901de13342948d0d1151078e33881e18a9200a20bdc17b0349038607080b083b7154401441b5844a03220a5c5d70bb6052a070c48d091e02ca062c1b50265003e13a840103420ddc04080e1176a0314349800f1add06960d2813506d6356439641d580ca00720e8c149018d073e0bd80c0838b053c05c8149013d06ee5d6858301ad06de42a8057112d03c60cc80f0811b066c046401782f2048404d801d002e040a0dac535013d06ce2ec8162835b0614034418f81f2063a03fc07f0df506a6441801c832f2d54034401b9752006a026c2b90099035614980d4808f216c023401b83ca006a0c9c22f0b3616846d14191850e03e406e80870a36016a0c7c10101a103c606e80f08197032c33c4041891601020c5c18f01f9062660f80ac830f02cc4ae8116800300046c1418580021482022c001008905f600082da82f3000459a4175800225120b8c001138905be00089be82db00044e04169800229da0b3c001162505960008b2e82c7000459b415f80022ad20adc0011531055e0008ab682ab00045584151800225ba0a7c0011651053600089bc82970004596414780022c9a0a1c00115f504e60008aec8267000457b412f80022be2096c00113f504ae00089a2824b000457e412180022cc208ec001165504660008ab2822f000451741138002274a087c0011485040e0008a4481fb000450940eb8002250a068c0011481033e0008a3e819b000451c40c980022872063c001162903060008a6e8173000458740b780022a92059c00114cd02be0008a74815b000452a40a1800229ea04fc00114e5026e0008a788133000450440958002276a03cc001140500ee0008a06802300044f44003805a31d2000c54101320d140008003007624f4008403b822600ea008c011000a0d3c53f403b806e0d140088005157e025c37e8ac480071564000803701320d142a08011000a24f43558a5d013603042488078800315040008011198a00142ac89f0800315642a0803b002200140008cc5191a06e455080d9068a000c5568671158a32743778737144a34e41a78abe810f197c45e403b8ab2004401d8099010e15040028a5d012a2b1204dcc5f14b900ee0438541000619c40088005007502660438541002200140008559154102561a28094810f33140084079819e1b72008c5590136152c043886513de000c555867115860d2c03c8011041e34ec55e839f01310046043809b0021005610480150419026e6b18079810e0d142a5807914b6021c43289ef00062aac3388ac3012b12440564011868a039404388650a9627bc0018aab0ce22b0c080846706960d3c64e8d05157a1bdc511869f01de004404d88b880f301e4043888711060d1400180870a960d3c58d8a490ce2341459c407980f2034404340798a96083c0438865000201e40d4822100fa01740ca8135068a0a7203cc087068a01f42a5820f012a29f403c82210696049443b409580fa021c432854b17a201740ca80950ce20d2c08880cd10cd0256001836d01ca152c51e80f91a0a03c40648b1f09da057459140878ab2152c00081ad00062bcc01a8a9f00fa0db4338834b160e013c23381010166021c48a80e70c72002c09683b50e6a2f5c58540878a96000454f807d035a000c57980350696013c0598671160e119c58181f917a2036418f8a3480eb0be4261866280c3069c1cf80eb013d00560ea81d10029015603e81ab00a9014e1cf80a08003018402980b9000101863388074808f0df45e184bd006a0d24030804717ad01d62a58053000200140018dc8808f0ca419384a3012a01d402340838786020a029c00900a5020e399808680a7358c60480bd000200140fc807d069a30d419481250d96120403d856500a6054c2b6871f08fe083c0bf8dd900f21bb40a088910bb2020a029c34d06521b2c03e8125186a07e405e8001000a120403d856502a615b438f847f02fe3764376814100a60a3429340538006224456b85d7010500066048000808301040934039806e00e2020cd590145002603e8a368003150400480010006331401dc559155900262a080010006073a000c041018e00ec08b8001016e150c06383490652045c245805318c619c40008a5713d603f455d8101142e1a844f581df039a028c46280c1043e0442000c041018e00ec1a48329093a125c2458cbb073a) (ReplayFast.packedGroup 6 0x1e17680e9003e008411081a306f2049c359866f0d9219fc15288a3000e002c04e841d119500ae000801d0056057c01ec537003d00ae00f853d0126000c0b24001807a00ac00680030002087c00d4001807a000c00f802b031e246c33c87030d1a1abc01e8003031e0004015801f1762043c0688d97022e04a44a680fc807b00ac29e801e8057007c1bc803d007e03b4015403f9a5e02b2019c033003d00f600f8379001a018c073803d01da087c0c281df02be13c409a819f0f0630841fd8033023100f600f8379005703241ff80811be61a54015815f0ae6002c01f402b8192007c031803d02320614253401f801a007c081804702f2087c00e800d008a0484080846500a6055c66c86970cee00aa029c00d008e33140bc4047801a007c0818047110613c4006804502420fec00e898f0cd21c02023c00d008a014c0904045801a011c04d801f020601140014047801a011c1b98377018e19c40904047801a358c0ab854d008d014e0428156808f003400f8103000605e40908c8d0372087c1fd80d9003a04042328d630252055c0928bdb022a1a6200fc00d008e007c09084a71ac607040ab4047801a026c0718081003e04845da868f0db2011c09284911831011e006808101c6007c0908bb516ae1c04169401f801a0ffc338801f018d0116022800d110619c40e88156808b003404d801d0bb6029a019c537000700f433881670066000c0874033801a00cc0bc4003800600f43388167001a05e423e86790d5e01140b48047009f150c0af404791060152022c13f024e307c0d4817c80070cf401e867102ce00340018178804f009c066403d807a331402286710a86056c44a80b6808b00340928671001a055c0e080c716b219e436b800d0abe309201eccc5007a011400e8129008e11f433c86af024e150c05640478ce2011a022c03d043e19c402280478a8602da022c379005a150c01fc8ab019100f6006892b02ae00f40638373005a00fc00e821f1156040a01fc1c116b219ec371802d06e60664176813709d224a2019c3ff01f20734035837080630734363402b83821b1a013c67101a1005600a8124801b001401580270ce2003405b854d02cd00360068015069a00fc0168373006600c445580ea806722ac0ba4031800a0dcc0168015008a0c9c1d783a7004e00c4194838118aa2f7423f8145120a0fe40df8032808b22ac0874033805a0dcc03380d30cf1003601f8027002a039c20980050056018c0068033043a0864119823f12c222944a580450376035c6c9801d03360bb402d400d80c6003201fc00500560054604814f0a9a055201ac41b0d9500ce1a68153064e00c4665402b802a00ac60486ca805700540138005069a01f45c286f4804f009c00280150e3e011c47840278056009c00a8c35073a0014019816502ce023c0a74033800a0782013c015069a0ca400280bd1ac6002403e801d00f61594019856d02fe3764013805c8057302400a40298d020c3460e4027829606cc0a74015800a005200fc08101b603e40364015803e009c0f381430256228409c830f005a00a4099807d06e613c40278117110600742ed802b0356060400a402b81c202ca014c07d1ac6017c5e880b3003a019408b4027803e014c0138029029e057c0b387230cf21b5c2498c248053007c0158029016e02e401a80c0805300ac014801d00b2018401f4059838a0552014c02900b207142468725183101660168023061a02b40aa84950e7a067c09a8c1901921b7436a841301da19bc3338cbf198d00a601481c502920214057402b805601ba02bc08101b6342a015c54d00460554015801d0bb6068402b404f87fe03e4086402b805a0dcc4558485019100a608c815509e2369a013c30d004e057c0b3802d005205a4015815d09da072a015c16902be05940808c930cf219f4346869b18ba043c69c81bd0d1a3174087840d0056058c12a8da9011604c2014c37302be05c469d801d01ca00a40ae80d509da03c4087402982be34ec00e816513c63454014402780ea12340118027009e007402c80b70182073c0d2404f80c6013a013c07500e2009a03acd3b003a008c0f0805900df153405b405982ba13ec0188407070206842388bc50a9a247402b8ba503b1015e278848d06821c5a027c0f30702101c238815d1b4a00c45e2888509f62e942ea80450e2606c2013c05703b600b418680ad0232009c24a8101009e06d202bc1db016d014e00f80571ac601640a781690926309424886dd0d52014c051801c80b30c2c2468059001200740378061183203044ad86d50a921b8405084750e7501662468059003a01bc03085db015e0fec044406f81720d040624059891a01f40318883035e04440c78059118603640378c19187e140436a80d11a9e0332037c09f0172051c06783410d16317a02ec47902822242029c88300a6043a02bc30d003e015c0b3807d1ac62f4402f802d02d207540874057803e358c01181e5038e0c2c24680570702101c2388bc500fa057402f805d006213b427d801d032a2e946af85d50e2e02c44ad4057891a018c03e8bd10222063c434400f815e003c07e404f833e13c40168743009e19e406c8090809f1d0c33c867d0e2a1a6c6eb850a807f15340564035873e01ba00fc1e3065a258c185801f028602cc2478021006a05ec0ad40358696))) (q (ReplayFast.packedGroup 5 0x3024092400f80060d04011848d06421b545ab86dd0cde000c006807d17a2221c0818051003900060068001023a002e29b8002800f00040038003001a14dc08e4007800604040038d3b110e23cc0ca800b003e19e4357853d0311002e0018445001a13fc00740078006111400684ff000e002c007c01b02ad002e001800d09fe358c03e8bd1002d001e00e8003000e111400580151ac601f45e8800e802b000c27f80b48017000c07a801c800f001c001800d181205aa003cc09002a358c03e888717a2061c00e4003800e000c66280010016003408e81550056002c0008155001a032c08e400b80323314006813f0d560074005840d1a72064c0ca802102ae242c17682210185008603186ab003a00340ef818512160c1c0bb80e500b5002e66286ab003a003400581030a860322005c0dd00150066079801d01de0364662800d0016040c06484f301be072c0808026800700340bc8001029e001c00c81650202008403e888717a2000c00e4021801a05e4003813f02fa08c200cc001029e30240a1800d02f213cc003867102ce00b400c801d110e072c0af40198002053c0038025061a04d40068179024e067403286b10032043c33580f701de01fa003c007004200040a78d3b003a00340bc8379039a00a469c810f04ea03e40cb805680530034003802102f206ac0274021800200845c3807d00520552015c0310e46051c33880b880530034000854302390086031800d1ac606e469d81df003a34e46058c8d01b2008408180c9022e0614176819900b6146c45e8101116e009a010c1b91a76358c00e8d39191a0364005c08101f2018c00681df04ea02fc2fb867d003e055c17681c10015007e03183790359002e0cc8190800f001c0b48cc5036200340318001013e004c060802d08e207b400e809b015a228c33c86af001603bc0c5400b815a101c48585470141001e0b48001013e02bc006809b0202331405686bf0cf219f4346869b18ba03f4077840d043e242c00e80490141000e4ae810e8003000c01a8000800700046628003003a00cc00f803d02ca012c0a18d63069a05a402083288007220c000c007001602b401584ff000604640808001003a037c00f400b800e00ac27f80030232040400f837900c604a40c2815b09e600a40344007805613fc00f8001003a024c1768063001a001c00581df191a03640dc80fb0392000c094816d025e06641cf805b11c60c1c3d48b9b0c56021c46e80ff00420c0416b82dd11be23ac13b82950b4a23a43a086550e56094c4734021846a02ec0c1813b036e0f6408f88e48017007c0498003015d001e000801d003e001c344866f024d) (q (ReplayFast.packedGroup 4 0x330c01b804b0a860462005c001001e002c01b8157083621940178009127a01dc3de818d012e056404d804d0242007437e82ed04420cf40398874801f00144328006801b106c000800704822192000c00102b6003c0064001806e0002007c00519f90006000812c8017000404c4009800e0024005800f10ca004c04d80110006025c02580ae8023002400580130136001c0078865006e02b40ac801d00ee2f4400880fd1b3e02ba009c007001e21940ac801d001601dc01b801302ae00545e880110192257408c4015800e00dc005801302ae003c4328003012e012c08c4013800e003c3de81950016004c09a8dbb0dd6031a009c007001e1ef40ca838c802300bc0b080a4801f30d4005800d824a001c01b854302b5002e0048c35000e001443280b3028632ac0df84f1006e02340ad4009986a001c01b893d02b601dc5c38cfc800f000400380110012153401d40098002001404c80070a860042003c001198a00ec6b180950012007400580070a6a0d34096400b867a001e0008d63012a331401d8009003a069c03e822101ca001c03c8bd10226020413a813503ae331a003c0010bb6018409681230651000e08e854302aa000401b8078800300042a680028003002c0068157001e0004003800d00c6071c0098120801f000400680c7001e) (ReplayFast.packedGroup 3 0x1003a001c0ac886500190006001800b000a001c004893d00010016003802f006e0a1c0568199122201dc07e80e50f7a09d404081bd000a026c0e184f31b3e2fac0e980ae80030eac000400b8006002c003893d0019002e005809e8007000c09f8287000e002401b8c09045200044328005001e08f411f81c71256010c0b982ed0442077447f400f800e000c604800110ca0014143813f001208a41d683a5006e24440c680770f7a0134110800f05da055c0a880c9190a25740f98118801f01dc43a4003800e002c0a6800302de001443289410001002e003800b001b00e4000400b8632001c000800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22097 : (runProg 6 (evenMask 217) (s22097,get4 s22097 0) p22097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h68 h70 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s22097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4520,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1238,(R Z7137 u104 104),Z1238,Z1238⟩,(R u37 Z2291 37),Z3202⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4838 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1496,Z7558,Z1496,Z1496⟩,(R u121 Z2519 121),Z3390⟩,⟨⟨(R u16 Z733 16),Z5587,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1653 u80 80),Z7754,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2760,Z3742⟩,⟨⟨(R u68 Z1027 68),Z6489,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u101 Z1998 101),(R u57 Z2949 57),Z4128⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4592,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u10 Z1324 10),Z7338,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2342,Z3246⟩,⟨⟨(R u27 Z522 27),Z5059,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,Z7650,Z1518,Z1518⟩,Z2586,Z3488⟩,⟨⟨(R u16 Z787 16),Z5780,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1735 u38 38),Z7790,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u56 Z2813 56),Z3835⟩,⟨⟨(R u21 Z1104 21),(R Z6538 u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u10 Z2137 10),(R u121 Z2982 121),Z4232⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4676,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1385 91),(R Z7372 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2380 u102 102),(R u56 Z3282 56)⟩,⟨⟨(R Z640 u5 5),Z5212,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1546,Z7677,Z1546,Z1546⟩,(R Z2641 u116 116),Z3574⟩,⟨⟨Z898,Z6258,Z898,Z898⟩,⟨(R u52 Z1821 52),Z7848,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u56 (R u52 Z2865 52) 56),Z3883⟩,⟨⟨(R u21 Z1151 21),(R Z6612 u104 104),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2201 108),(R u57 Z3116 57),Z4324⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R Z4770 u8 8),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z1423 91),Z7513,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2435,(R Z3314 u120 120)⟩,⟨⟨(R u10 Z677 10),Z5420,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1591 91),(R Z7710 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2661 52),Z3642⟩,⟨⟨(R Z934 u66 66),Z6450,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u101 Z1901 101),(R u121 Z2930 121),(R Z4040 u8 8)⟩,⟨⟨(R Z1198 u85 85),Z7092,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2264 108),Z3181,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4536,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1250 u120 120),(R Z7150 u104 104),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u101 Z2307 101),Z3207⟩,⟨⟨(R Z455 u74 74),(R Z4857 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1501,Z7634,Z1501,Z1501⟩,Z2537,Z3418⟩,⟨⟨Z765,Z5601,Z765,Z765⟩,⟨(R Z1657 u80 80),Z7761,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u56 Z2768 56),Z3749⟩,⟨⟨(R u21 Z1044 21),Z6494,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2033 u8 8) u38 38),(R u57 Z2953 57),Z4152⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4612,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,Z7343,Z1355,Z1355⟩,Z2352,Z3263⟩,⟨⟨(R u91 Z550 91),Z5104,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1528,Z7655,Z1528,Z1528⟩,(R Z2590 u116 116),Z3495⟩,⟨⟨(R u16 Z796 16),Z5851,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z7805 u104 104),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,Z2845,Z3859⟩,⟨⟨Z1132,Z6550,Z1132,Z1132⟩,Z2148,(R u57 (R u27 Z3015 27) 57),Z4256⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4700,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u91 Z1390 91),Z7385,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2389,Z3293⟩,⟨⟨Z645,Z5236,Z645,Z645⟩,⟨Z1553,Z7685,Z1553,Z1553⟩,Z2646,Z3602⟩,⟨⟨Z908,Z6282,Z908,Z908⟩,(R u68 Z1848 68),(R u56 (R u52 Z2870 52) 56),(R Z3984 u8 8)⟩,⟨⟨Z1158,(R Z6626 u104 104),Z1158,Z1158⟩,(R u108 Z2252 108),(R u121 Z3137 121),Z4360⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4778 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),Z7526,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u16 Z2445 16),Z3319⟩,⟨⟨(R u16 Z687 16),Z5429,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1598 91),Z7730,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 (R u52 Z2666 52) 56),Z3666⟩,⟨⟨(R u91 Z967 91),Z6458,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1960 37),(R u121 Z2934 121),Z4056⟩,⟨⟨Z1206,(R Z7110 u104 104),Z1206,Z1206⟩,(R u108 Z2268 108),Z3187,Z4460⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4556,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7308,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2316 101),Z3211⟩,⟨⟨(R u10 Z472 10),(R Z4887 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1505,Z7640,Z1505,Z1505⟩,(R u52 Z2557 52),Z3446⟩,⟨⟨(R Z772 u80 80),Z5615,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7771 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2800 u102 102) u120 120),Z3757⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6502 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u121 Z2096 121),(R u121 Z2974 121),Z4172⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4632,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1377 27),Z7356,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2365,(R u56 Z3269 56)⟩,⟨⟨Z560,Z5120,Z560,Z560⟩,⟨Z1535,(R Z7661 u104 104),Z1535,Z1535⟩,Z2594,Z3521⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z6140 u104 104),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1788,(R Z7810 u104 104),Z1788,Z1788⟩,(R Z2855 u120 120),Z3866⟩,⟨⟨Z1136,Z6562,Z1136,Z1136⟩,Z2160,(R u121 (R u91 Z3041 91) 121),Z4276⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4728,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u27 Z1395 27),Z7502,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2406,Z3300⟩,⟨⟨(R Z666 u69 69),Z5270,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1560 27),Z7694,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 (R u52 Z2652 52) 56),Z3619⟩,⟨⟨Z918,Z6356,Z918,Z918⟩,(R u37 Z1880 37),(R u56 Z2874 56),(R Z4000 u8 8)⟩,⟨⟨Z1181,Z7056,Z1181,Z1181⟩,(R u108 Z2256 108),(R u121 Z3144 121),Z4400⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4815 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1446,Z7538,Z1446,Z1446⟩,(R u108 Z2462 108),Z3327⟩,⟨⟨Z707,Z5436,Z707,Z707⟩,⟨(R u16 Z1622 16),Z7736,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u37 (R u21 Z2710 21) 37),Z3690⟩,⟨⟨(R u91 Z977 91),Z6470,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1970 37),(R u121 Z2940 121),Z4084⟩,⟨⟨(R u56 Z1216 56),Z7116,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2272 108),Z3194,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7333,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2325,Z3239⟩,⟨⟨(R u10 Z481 10),Z4981,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1511,(R Z7644 u104 104),Z1511,Z1511⟩,Z2574,Z3470⟩,⟨⟨(R u16 Z778 16),Z5737,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1712,Z7782,Z1712,Z1712⟩,(R (R Z2805 u102 102) u120 120),Z3816⟩,⟨⟨(R u21 Z1097 21),Z6524,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u121 Z2109 121),(R u121 Z2978 121),Z4204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1381 91),(R Z7362 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2374,(R u56 Z3275 56)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5150,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1540,(R Z7666 u104 104),Z1540,Z1540⟩,(R u52 Z2601 52),Z3545⟩,⟨⟨(R u65 Z859 65),Z6246,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,Z7834,Z1815,Z1815⟩,(R u56 Z2861 56),Z3876⟩,⟨⟨(R u70 Z1140 70),Z6582,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2188,(R u108 Z3097 108),Z4304⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R Z4751 u8 8),(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u27 Z1401 27),Z7507,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2429,Z3309⟩,⟨⟨Z671,Z5405,Z671,Z671⟩,⟨(R u91 Z1584 91),Z7702,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2657 52),Z3635⟩,⟨⟨Z927,(R Z6372 u104 104),Z927,Z927⟩,(R u101 Z1895 101),(R u56 (R u52 Z2878 52) 56),(R Z4020 u8 8)⟩,⟨⟨Z1193,Z7085,Z1193,Z1193⟩,(R u108 Z2260 108),Z3174,Z4420⟩⟩,⟨⟨⟨(R u70 Z382 70),(R Z4829 u8 8),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1470,(R Z7544 u104 104),Z1470,Z1470⟩,(R (R Z2485 u80 80) u104 104),Z3384⟩,⟨⟨(R u16 Z726 16),Z5452,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1641,(R Z7743 u104 104),Z1641,Z1641⟩,(R u101 Z2734 101),Z3707⟩,⟨⟨Z989,Z6482,Z989,Z989⟩,(R u37 Z1974 37),(R u121 Z2944 121),Z4104⟩,⟨⟨Z1229,Z7125,Z1229,Z1229⟩,Z2276,Z3198,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1239,(R Z7146 u104 104),Z1239,Z1239⟩,(R u37 Z2294 37),Z3203⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4842 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1498 u85 85),Z7564,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u121 Z2525 121),Z3413⟩,⟨⟨Z739,Z5591,Z739,Z739⟩,⟨Z1654,Z7756,Z1654,Z1654⟩,Z2762,Z3743⟩,⟨⟨(R u68 Z1029 68),Z6490,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u101 Z1999 101),(R u57 Z2950 57),Z4135⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4596,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1329,Z7340,Z1329,Z1329⟩,Z2345,Z3252⟩,⟨⟨(R u27 Z531 27),Z5063,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1521,Z7651,Z1521,Z1521⟩,Z2587,Z3489⟩,⟨⟨(R u16 Z789 16),Z5796,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1736,Z7794,Z1736,Z1736⟩,(R u56 Z2815 56),Z3841⟩,⟨⟨Z1106,(R Z6540 u104 104),Z1106,Z1106⟩,(R Z2138 u44 44),(R u57 (R u27 Z3003 27) 57),Z4244⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4684,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1387 91),(R Z7374 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2381 u102 102),Z3283⟩,⟨⟨(R Z642 u5 5),Z5216,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1548,Z7679,Z1548,Z1548⟩,(R Z2642 u116 116),Z3575⟩,⟨⟨Z904,(R Z6262 u104 104),Z904,Z904⟩,⟨(R u52 Z1824 52),Z7852,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u56 (R u52 Z2866 52) 56),Z3886⟩,⟨⟨(R u21 Z1152 21),(R Z6618 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2205 108),(R u57 Z3124 57),Z4328⟩⟩,⟨⟨⟨Z300,(R Z4771 u8 8),Z300,Z300⟩,⟨(R u91 Z1424 91),(R Z7514 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2437,(R Z3315 u120 120)⟩,⟨⟨(R u10 Z678 10),Z5422,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1592 91),(R Z7711 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2663 52),Z3645⟩,⟨⟨(R Z935 u66 66),Z6451,(R Z935 u66 66),(R Z935 u66 66)⟩,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R u121 Z2931 121),(R Z4044 u8 8)⟩,⟨⟨Z1199,Z7107,Z1199,Z1199⟩,(R u108 Z2265 108),Z3182,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4544,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1252 u120 120),(R Z7151 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u101 Z2310 101),Z3208⟩,⟨⟨(R u10 Z460 10),(R Z4861 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1502,(R Z7635 u104 104),Z1502,Z1502⟩,Z2541,Z3441⟩,⟨⟨Z768,Z5606,Z768,Z768⟩,⟨(R Z1658 u80 80),Z7766,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2778 u38 38),Z3750⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6496,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u57 Z2067 57),(R u57 Z2954 57),Z4156⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u74 74),(R Z7345 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R Z2353 u38 38),Z3264⟩,⟨⟨(R u91 Z554 91),Z5115,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1529,Z7657,Z1529,Z1529⟩,(R Z2591 u116 116),Z3496⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5854,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z7806 u104 104),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,Z2850,Z3860⟩,⟨⟨(R u70 Z1133 70),Z6552,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u108 Z2154 108),(R u121 (R u91 Z3029 91) 121),Z4260⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4704,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u91 Z1391 91),Z7389,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2392,Z3294⟩,⟨⟨Z647,Z5237,Z647,Z647⟩,⟨(R u27 Z1554 27),Z7687,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u56 (R u52 Z2648 52) 56),Z3613⟩,⟨⟨Z909,Z6286,Z909,Z909⟩,(R u108 (R u68 Z1853 68) 108),(R u56 (R u52 Z2871 52) 56),(R Z3988 u8 8)⟩,⟨⟨(R u21 Z1160 21),(R Z6628 u104 104),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 Z2253 108),(R u121 Z3138 121),Z4364⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4800 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1428 91),Z7528,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u16 Z2450 16),Z3321⟩,⟨⟨(R u10 Z690 10),Z5430,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1606,Z7731,Z1606,Z1606⟩,(R u52 Z2667 52),Z3668⟩,⟨⟨(R u91 Z970 91),Z6460,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1961 37),(R u121 Z2935 121),Z4060⟩,⟨⟨(R u56 Z1208 56),Z7112,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u108 Z2269 108),Z3188,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4560,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7312 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u101 Z2317 101),Z3219⟩,⟨⟨(R u10 Z475 10),(R Z4889 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1506,Z7641,Z1506,Z1506⟩,Z2558,Z3447⟩,⟨⟨(R Z773 u80 80),Z5656,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7773 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2802 u102 102) u120 120),Z3810⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z6503 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u121 Z2100 121),(R u121 Z2975 121),Z4180⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4644,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1378 91),Z7357,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2367,Z3271⟩,⟨⟨Z565,Z5131,Z565,Z565⟩,⟨Z1536,(R Z7662 u104 104),Z1536,Z1536⟩,(R u52 Z2595 52),Z3522⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6158,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1812,(R Z7811 u104 104),Z1812,Z1812⟩,(R Z2856 u120 120),Z3868⟩,⟨⟨(R u70 Z1137 70),Z6564,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R Z2168 u74 74),(R Z3075 u44 44),Z4280⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4732,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u27 Z1398 27),Z7503,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2408,Z3302⟩,⟨⟨(R Z668 u69 69),Z5376,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1570 27),Z7695,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 (R u52 Z2653 52) 56),Z3620⟩,⟨⟨Z920,Z6358,Z920,Z920⟩,(R u37 Z1885 37),(R u56 Z2875 56),(R Z4004 u8 8)⟩,⟨⟨Z1182,(R Z7060 u104 104),Z1182,Z1182⟩,(R u108 Z2257 108),Z3155,Z4404⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4826 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1447,(R Z7540 u104 104),Z1447,Z1447⟩,Z2464,Z3339⟩,⟨⟨(R u70 Z717 70),Z5441,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u16 Z1626 16),Z7738,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u37 (R u21 Z2716 21) 37),Z3691⟩,⟨⟨(R u91 Z979 91),Z6472,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1971 37),(R u121 Z2941 121),Z4088⟩,⟨⟨(R u56 Z1219 56),Z7117,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2273 108),Z3195,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4580,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7334,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2329,Z3240⟩,⟨⟨(R u10 Z482 10),Z4988,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1512,Z7646,Z1512,Z1512⟩,Z2577,Z3472⟩,⟨⟨(R u16 Z781 16),Z5751,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1726,Z7784,Z1726,Z1726⟩,(R u56 Z2808 56),Z3817⟩,⟨⟨(R u21 Z1099 21),Z6533,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2112,(R u121 Z2979 121),Z4216⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4664,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1382 91),Z7364,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2376 u102 102),(R u56 Z3278 56)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5172,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1541,Z7673,Z1541,Z1541⟩,(R u52 Z2604 52),Z3546⟩,⟨⟨(R u65 Z866 65),Z6248,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,Z7836,Z1817,Z1817⟩,(R u56 Z2862 56),Z3879⟩,⟨⟨(R u70 Z1141 70),Z6590,(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R Z2193 u44 44),(R Z3100 u116 116),Z4308⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R Z4755 u8 8),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102)⟩,⟨(R u27 Z1404 27),Z7509,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2430,(R Z3311 u120 120)⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z5409,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u91 Z1585 91),(R Z7706 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 (R u52 Z2658 52) 56),Z3637⟩,⟨⟨(R Z930 u66 66),Z6390,(R Z930 u66 66),(R Z930 u66 66)⟩,(R u101 Z1896 101),(R u56 Z2879 56),(R Z4024 u8 8)⟩,⟨⟨(R Z1195 u85 85),(R Z7087 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2261 108),Z3178,Z4424⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z4831 u8 8),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1477,(R Z7545 u104 104),Z1477,Z1477⟩,(R u57 Z2497 57),Z3385⟩,⟨⟨(R u16 Z728 16),Z5457,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1645,(R Z7745 u104 104),Z1645,Z1645⟩,(R u101 Z2738 101),Z3716⟩,⟨⟨(R u52 Z1002 52),Z6483,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u101 Z1995 101),(R u121 Z2945 121),Z4112⟩,⟨⟨Z1232,(R Z7129 u104 104),Z1232,Z1232⟩,(R u37 Z2278 37),Z3199,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4528,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1241,(R Z7147 u104 104),Z1241,Z1241⟩,(R u37 Z2296 37),Z3204⟩,⟨⟨(R u65 Z447 65),(R Z4849 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u85 85),Z7565,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u121 Z2529 121),Z3415⟩,⟨⟨Z761,Z5598,Z761,Z761⟩,⟨(R Z1655 u80 80),Z7757,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 Z2764 56),Z3746⟩,⟨⟨(R u68 Z1032 68),Z6491,(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u101 Z2000 101),(R u57 Z2951 57),Z4140⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4600,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1351,Z7341,Z1351,Z1351⟩,Z2348,Z3259⟩,⟨⟨(R u91 Z544 91),Z5066,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1526,(R Z7652 u104 104),Z1526,Z1526⟩,(R Z2588 u116 116),Z3491⟩,⟨⟨(R u16 Z790 16),Z5805,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1737 u38 38),Z7795,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2821,Z3854⟩,⟨⟨Z1108,Z6545,Z1108,Z1108⟩,(R u108 Z2144 108),(R u57 (R u27 Z3012 27) 57),Z4248⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4688,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1388 91),(R Z7375 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2382,(R u56 Z3284 56)⟩,⟨⟨(R Z643 u5 5),Z5228,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1549,Z7680,Z1549,Z1549⟩,(R Z2644 u116 116),Z3579⟩,⟨⟨Z905,(R Z6264 u104 104),Z905,Z905⟩,(R u52 Z1830 52),(R u56 Z2867 56),(R Z3976 u8 8)⟩,⟨⟨Z1154,(R Z6620 u104 104),Z1154,Z1154⟩,Z2222,(R u121 Z3132 121),Z4332⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z4772 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1425 91),Z7519,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u16 Z2439 16),(R Z3316 u120 120)⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z5424,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1596 91),Z7720,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u52 Z2664 52) 56),Z3661⟩,⟨⟨(R u27 Z954 27),Z6452,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1958,(R u121 Z2932 121),(R Z4048 u8 8)⟩,⟨⟨Z1201,Z7108,Z1201,Z1201⟩,(R u108 Z2266 108),Z3184,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1253 u120 120),Z7160,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u101 Z2311 101),Z3209⟩,⟨⟨(R u10 Z462 10),(R Z4863 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1503,Z7637,Z1503,Z1503⟩,(R u52 Z2553 52),Z3443⟩,⟨⟨Z770,Z5607,Z770,Z770⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7767,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2788,Z3752⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6498,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u57 Z2076 57),(R u57 Z2956 57),Z4164⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u74 74),Z7350,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R Z2354 u38 38),Z3265⟩,⟨⟨(R u91 Z557 91),Z5116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1530,Z7658,Z1530,Z1530⟩,Z2592,Z3517⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6122,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1765,(R Z7807 u104 104),Z1765,Z1765⟩,(R Z2853 u120 120),Z3861⟩,⟨⟨Z1134,Z6558,Z1134,Z1134⟩,(R u108 Z2155 108),(R u121 (R u91 Z3038 91) 121),Z4264⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4708,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u91 Z1392 91),Z7395,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2401,Z3296⟩,⟨⟨Z648,Z5247,Z648,Z648⟩,⟨(R u27 Z1558 27),(R Z7689 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2649 52),Z3614⟩,⟨⟨Z910,Z6290,Z910,Z910⟩,(R u108 (R u68 Z1859 68) 108),(R u56 (R u52 Z2872 52) 56),(R Z3992 u8 8)⟩,⟨⟨(R u21 Z1164 21),Z6662,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2254 108),(R u121 Z3142 121),Z4368⟩⟩,⟨⟨⟨Z334,(R Z4801 u8 8),Z334,Z334⟩,⟨(R u91 Z1429 91),Z7529,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u16 Z2451 16),Z3325⟩,⟨⟨(R u70 Z705 70),Z5431,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u16 Z1620 16),(R Z7733 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2700,Z3670⟩,⟨⟨(R u91 Z971 91),(R Z6462 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1962 37),(R u121 Z2936 121),Z4072⟩,⟨⟨(R u56 Z1210 56),Z7113,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2270 108),Z3192,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7317,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u101 Z2320 101),Z3233⟩,⟨⟨(R u10 Z478 10),Z4911,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1507,Z7642,Z1507,Z1507⟩,Z2560,Z3449⟩,⟨⟨(R Z774 u80 80),Z5661,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7774 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2803 u102 102) u120 120),Z3811⟩,⟨⟨Z1095,(R Z6504 u104 104),Z1095,Z1095⟩,(R u121 Z2102 121),(R u121 Z2976 121),Z4184⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4648,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1379 91),Z7359,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2368,(R u56 Z3272 56)⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z5141,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1537,(R Z7664 u104 104),Z1537,Z1537⟩,(R u52 Z2597 52),Z3524⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6160,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1813,(R Z7815 u104 104),Z1813,Z1813⟩,(R Z2857 u120 120),Z3874⟩,⟨⟨(R u70 Z1138 70),(R Z6570 u104 104),(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2170,(R u108 Z3090 108),Z4292⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z4737 u8 8),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u27 Z1399 27),(R Z7504 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2418,Z3303⟩,⟨⟨(R Z669 u69 69),Z5377,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1571 27),(R Z7697 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 (R u52 Z2654 52) 56),Z3632⟩,⟨⟨Z922,Z6366,Z922,Z922⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u56 (R u52 Z2876 52) 56),(R Z4008 u8 8)⟩,⟨⟨Z1183,Z7065,Z1183,Z1183⟩,(R u108 Z2258 108),Z3158,Z4412⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4827 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1455 21),(R Z7541 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u108 Z2467 108),Z3341⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5443,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1628,Z7739,Z1628,Z1628⟩,(R u101 Z2729 101),Z3692⟩,⟨⟨(R u91 Z980 91),Z6474,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1972 37),(R u121 Z2942 121),Z4096⟩,⟨⟨(R Z1222 u8 8),Z7118,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 Z2274 108),Z3196,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4584,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7335 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2335,Z3241⟩,⟨⟨(R u10 Z484 10),Z4989,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1513,Z7647,Z1513,Z1513⟩,Z2584,Z3473⟩,⟨⟨(R u16 Z783 16),Z5774,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1733 u38 38),Z7786,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u56 Z2810 56),Z3823⟩,⟨⟨(R u21 Z1100 21),Z6534,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2117,(R u121 Z2980 121),Z4224⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1383 91),Z7367,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2377 u102 102),(R u56 Z3279 56)⟩,⟨⟨Z618,Z5208,Z618,Z618⟩,⟨Z1542,Z7675,Z1542,Z1542⟩,Z2632,Z3550⟩,⟨⟨(R Z878 u85 85),Z6250,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1818,Z7840,Z1818,Z1818⟩,(R u56 Z2863 56),Z3880⟩,⟨⟨(R Z1143 u85 85),(R Z6606 u104 104),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u108 Z2197 108),Z3105,Z4316⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R Z4756 u8 8),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z1421 91),Z7510,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2432,(R Z3312 u120 120)⟩,⟨⟨(R u16 Z674 16),Z5418,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1586 91),(R Z7707 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 (R u52 Z2659 52) 56),Z3639⟩,⟨⟨(R Z932 u66 66),Z6392,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u101 Z1898 101),(R u57 Z2915 57),(R Z4028 u8 8)⟩,⟨⟨(R Z1196 u85 85),Z7089,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2262 108),Z3179,Z4428⟩⟩,⟨⟨⟨(R u70 (R u68 Z391 68) 70),(R Z4835 u8 8),(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R Z1494 u85 85),Z7554,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u57 Z2503 57),Z3386⟩,⟨⟨(R u16 Z729 16),Z5462,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1647,(R Z7746 u104 104),Z1647,Z1647⟩,(R u101 Z2740 101),Z3718⟩,⟨⟨(R u68 Z1018 68),Z6484,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u101 Z1996 101),Z2946,Z4116⟩,⟨⟨Z1233,Z7134,Z1233,Z1233⟩,(R u37 Z2281 37),Z3200,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4532,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1244,(R Z7149 u104 104),Z1244,Z1244⟩,(R u101 Z2304 101),Z3206⟩,⟨⟨(R u65 Z450 65),(R Z4852 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,Z7633,Z1500,Z1500⟩,(R u121 Z2532 121),Z3417⟩,⟨⟨Z764,Z5600,Z764,Z764⟩,⟨(R Z1656 u80 80),Z7760,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 Z2766 56),Z3747⟩,⟨⟨(R Z1037 u116 116),Z6492,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u56 Z2028 56),(R u57 Z2952 57),Z4148⟩⟩,⟨⟨⟨Z88,Z4604,Z88,Z88⟩,⟨(R Z1354 u74 74),Z7342,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R Z2351 u38 38),Z3260⟩,⟨⟨(R u91 Z546 91),Z5067,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1527,Z7654,Z1527,Z1527⟩,(R Z2589 u116 116),Z3493⟩,⟨⟨(R u16 Z793 16),Z5841,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1760 u66 66) u102 102),(R Z7803 u104 104),(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,Z2843,Z3858⟩,⟨⟨Z1113,Z6546,Z1113,Z1113⟩,(R u108 Z2145 108),(R u57 (R u27 Z3014 27) 57),Z4252⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4692,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u91 Z1389 91),(R Z7376 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2388,Z3291⟩,⟨⟨(R Z644 u5 5),Z5235,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1551,Z7681,Z1551,Z1551⟩,(R Z2645 u116 116),Z3596⟩,⟨⟨Z906,Z6274,Z906,Z906⟩,(R u108 Z1846 108),(R u56 Z2868 56),(R Z3980 u8 8)⟩,⟨⟨Z1156,(R Z6622 u104 104),Z1156,Z1156⟩,(R u108 Z2250 108),(R u121 Z3136 121),Z4348⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4774 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),(R Z7523 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u16 Z2444 16),Z3317⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z5428,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1597 91),Z7724,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 (R u52 Z2665 52) 56),Z3663⟩,⟨⟨(R u91 Z964 91),Z6454,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1959 37),(R u121 Z2933 121),Z4052⟩,⟨⟨(R u56 Z1205 56),Z7109,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u108 Z2267 108),Z3186,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4552,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7164,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2313 101),Z3210⟩,⟨⟨(R u10 Z471 10),(R Z4869 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1504,Z7638,Z1504,Z1504⟩,(R u52 Z2554 52),Z3445⟩,⟨⟨(R Z771 u80 80),Z5610,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7770 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2797,Z3756⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6501 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u121 Z2093 121),(R u121 Z2973 121),Z4168⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4624,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1358 u74 74),(R Z7354 u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R Z2355 u38 38),(R u56 Z3266 56)⟩,⟨⟨(R u91 Z558 91),Z5117,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1534,Z7659,Z1534,Z1534⟩,(R Z2593 u116 116),Z3519⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z6138 u104 104),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1787,(R Z7809 u104 104),Z1787,Z1787⟩,(R Z2854 u120 120),Z3864⟩,⟨⟨(R u70 Z1135 70),Z6561,(R u70 Z1135 70),(R u70 Z1135 70)⟩,(R u108 Z2157 108),(R u121 (R u91 Z3040 91) 121),Z4272⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z4724,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u91 Z1393 91),Z7501,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2404,Z3297⟩,⟨⟨(R Z665 u69 69),Z5248,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1559 27),Z7691,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2650 52),Z3615⟩,⟨⟨Z913,Z6354,Z913,Z913⟩,(R u37 Z1879 37),(R u56 Z2873 56),(R Z3996 u8 8)⟩,⟨⟨Z1180,Z6678,Z1180,Z1180⟩,(R u108 Z2255 108),(R u121 Z3143 121),Z4384⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4802 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1430 91),(R Z7531 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u16 Z2455 16),Z3326⟩,⟨⟨(R u70 Z706 70),Z5432,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1621,Z7735,Z1621,Z1621⟩,(R u37 Z2703 37),Z3689⟩,⟨⟨(R u91 Z973 91),(R Z6464 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1969 37),(R u121 Z2939 121),Z4080⟩,⟨⟨(R u56 Z1214 56),Z7115,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u108 Z2271 108),Z3193,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7332,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2322 101),Z3234⟩,⟨⟨(R u10 Z480 10),Z4952,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1509,Z7643,Z1509,Z1509⟩,Z2573,Z3469⟩,⟨⟨(R Z775 u80 80),Z5735,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7775 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2804 u102 102),Z3813⟩,⟨⟨(R u21 Z1096 21),Z6522,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u121 Z2106 121),(R u121 Z2977 121),Z4188⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1380 91),Z7360,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2371,(R u56 Z3273 56)⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z5146,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1538,(R Z7665 u104 104),Z1538,Z1538⟩,(R u52 Z2600 52),Z3525⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6238,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1814,(R Z7816 u104 104),Z1814,Z1814⟩,(R u56 (R u52 Z2860 52) 56),Z3875⟩,⟨⟨Z1139,(R Z6572 u104 104),Z1139,Z1139⟩,Z2181,(R u108 Z3094 108),Z4296⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z4741 u8 8),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u27 Z1400 27),Z7506,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2427,Z3306⟩,⟨⟨(R Z670 u69 69),Z5379,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1580 91),Z7699,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2655 52),Z3633⟩,⟨⟨Z924,(R Z6370 u104 104),Z924,Z924⟩,(R u101 Z1894 101),(R u56 (R u52 Z2877 52) 56),(R Z4016 u8 8)⟩,⟨⟨Z1184,Z7083,Z1184,Z1184⟩,(R u108 Z2259 108),Z3173,Z4416⟩⟩,⟨⟨⟨(R u70 (R u68 Z380 68) 70),(R Z4828 u8 8),(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u21 Z1456 21),(R Z7543 u104 104),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u108 Z2473 108),Z3382⟩,⟨⟨Z724,Z5447,Z724,Z724⟩,⟨Z1636,(R Z7742 u104 104),Z1636,Z1636⟩,(R u101 Z2732 101),Z3696⟩,⟨⟨Z985,Z6481,Z985,Z985⟩,(R u37 Z1973 37),(R u121 Z2943 121),Z4100⟩,⟨⟨Z1228,(R Z7120 u104 104),Z1228,Z1228⟩,(R u108 Z2275 108),Z3197,Z4492⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4588,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1307,Z7337,Z1307,Z1307⟩,Z2341,Z3245⟩,⟨⟨(R u10 Z485 10),Z5000,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1515,Z7649,Z1515,Z1515⟩,Z2585,Z3475⟩,⟨⟨(R u16 Z784 16),Z5776,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1734 u38 38),Z7788,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 Z2811 56),Z3833⟩,⟨⟨(R u21 Z1102 21),Z6536,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u10 Z2135 10),(R u121 Z2981 121),Z4228⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1384 91),(R Z7371 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2379 u102 102),(R u56 Z3281 56)⟩,⟨⟨(R Z639 u5 5),Z5211,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1545,Z7676,Z1545,Z1545⟩,Z2639,Z3570⟩,⟨⟨Z883,Z6254,Z883,Z883⟩,⟨Z1819,Z7842,Z1819,Z1819⟩,(R u56 (R u52 Z2864 52) 56),Z3881⟩,⟨⟨Z1148,(R Z6608 u104 104),Z1148,Z1148⟩,(R u108 Z2198 108),(R u57 Z3112 57),Z4320⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),(R Z4757 u8 8),(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨(R u91 Z1422 91),Z7511,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2434,Z3313⟩,⟨⟨(R u16 Z675 16),Z5419,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1590 91),(R Z7709 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 (R u52 Z2660 52) 56),Z3641⟩,⟨⟨(R Z933 u66 66),Z6449,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u101 Z1899 101),(R u57 Z2929 57),(R Z4032 u8 8)⟩,⟨⟨(R Z1197 u85 85),Z7090,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2263 108),Z3180,Z4432⟩⟩,⟨⟨⟨Z406,(R Z4836 u8 8),Z406,Z406⟩,⟨(R Z1495 u85 85),Z7555,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2516 121),Z3388⟩,⟨⟨(R u16 Z732 16),Z5510,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1650,(R Z7747 u104 104),Z1650,Z1650⟩,Z2753,Z3724⟩,⟨⟨(R u68 Z1021 68),Z6488,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u101 Z1997 101),(R u57 Z2947 57),Z4120⟩,⟨⟨Z1235,Z7135,Z1235,Z1235⟩,(R u37 Z2285 37),Z3201,Z4516⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22097 ok22097)
