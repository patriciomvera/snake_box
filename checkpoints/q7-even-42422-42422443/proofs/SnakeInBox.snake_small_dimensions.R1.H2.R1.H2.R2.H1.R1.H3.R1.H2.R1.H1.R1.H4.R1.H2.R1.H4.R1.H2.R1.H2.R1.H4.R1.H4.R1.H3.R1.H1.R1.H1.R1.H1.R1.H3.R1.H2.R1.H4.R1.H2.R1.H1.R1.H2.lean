import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s14667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044912086343565324) (lf 57349) (lf 57349)) (lf 12416622745) (lf 16712114405) (lf 8486313007608072929308)) (node (node (lf 1712269) (lf 8707800029585975410702) (lf 1712269) (lf 1712269)) (lf 1630279) (lf 70927023841345) (lf 864793394579767354)) (node (node (lf 10551960982613777399830) (lf 122058407919676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1549304248956272724) (lf 3326257) (lf 9371954901322555981888)) (node (lf 1044928033423917192) (lf 9076870067985174806694) (lf 3383707) (lf 15839158380))) (node (node (node (lf 89070240841860) (lf 8781541968785162420236) (lf 89070240841860) (lf 89070240841860)) (lf 1548349) (lf 8658034793) (lf 1135017067730141212)) (node (node (lf 2080563207) (lf 129752707727386) (lf 2080563207) (lf 2080563207)) (lf 1827025) (lf 141304224751809) (lf 131956429127776)) (node (node (lf 2885984291) (lf 129756331606096) (lf 2885984291) (lf 2885984291)) (lf 69825498701911) (lf 3547567) (lf 1035953272043389028)) (node (lf 7449468943) (lf 1639378441399517284) (lf 109962706747416) (lf 6051225685288554807304))) (node (node (node (lf 10134560903) (lf 6936714440123032567822) (lf 10134560903) (lf 10134560903)) (lf 139100906021037) (lf 70926889492541) (lf 9298275991627431346204)) (node (node (lf 85232590957988797898440714) (lf 129753378816036) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 22549364817) (lf 3178765) (lf 8265006135112823734324)) (node (node (lf 125906229469349) (lf 140753327095916) (lf 125906229469349) (lf 125906229469349)) (lf 8657838173) (lf 3342685) (lf 9150593984532266614870)) (node (lf 1532083) (lf 1648386740300103726) (lf 9150539907251877609496) (lf 103363220307976))) (node (node (node (lf 352267) (lf 120955809267726) (lf 352267) (lf 352267)) (lf 12953575599) (lf 9445872513900345131196) (lf 1026930677478359080)) (node (node (lf 6241361933) (lf 936857579513495594) (lf 6241361933) (lf 6241361933)) (lf 1761367) (lf 3359007) (lf 9298167921729048674362)) (node (node (lf 15503515811) (lf 8560289163674697580624) (lf 15503515811) (lf 15503515811)) (lf 107598678076773038304280612) (lf 3342701) (lf 12013600776)) (node (lf 1515671) (lf 1153054011731837136) (lf 1080956280014962716) (lf 8190993956846249820172)))) (node (node (node (node (lf 286727) (lf 8560136003903971360780) (lf 286727) (lf 286727)) (lf 12416524441) (lf 16980549845) (lf 8264979100320919928860)) (node (node (lf 221203) (lf 90170288537626) (lf 221203) (lf 221203)) (lf 15503909063) (lf 70926889590881) (lf 131954281644096)) (node (node (lf 15100797081) (lf 140750105870396) (lf 15100797081) (lf 15100797081)) (lf 6376087579) (lf 3473717) (lf 1144046259633373248)) (node (lf 10994736874783047434250) (lf 66527500754985) (lf 810740296400142376) (lf 5239505895649074839560))) (node (node (node (lf 2483101701) (lf 8560226075896518934540) (lf 2483101701) (lf 2483101701)) (lf 33539064504349) (lf 1153058410315284664) (lf 8486511165991677591580)) (node (node (lf 14429642899) (lf 8117504225823265783834) (lf 14429642899) (lf 14429642899)) (lf 1958087) (lf 9482770504547611443392) (lf 1135043457082949752)) (node (node (lf 15235063971) (lf 127558113624156) (lf 15235063971) (lf 15235063971)) (lf 69825364418591) (lf 3342663) (lf 131956832010342)) (node (lf 130853629116558) (lf 139104396091621) (lf 9297969744653746339864) (lf 8191047997842755108872))) (node (node (node (lf 9740061028098481635332) (lf 8191093037137563779086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 139100905971885) (lf 114852675792889672658288700) (lf 9150395795362336374814)) (node (node (lf 837756402579759250) (lf 8191291207615796346916) (lf 837756402579759250) (lf 837756402579759250)) (lf 16175079633) (lf 3293453) (lf 1080987067951611956)) (node (node (lf 125906229436549) (lf 8560226107782356140102) (lf 125906229436549) (lf 125906229436549)) (lf 15101321425) (lf 3514795) (lf 1135039062526099552)) (node (lf 4094074917) (lf 132507192058031) (lf 1080987066072563736) (lf 120955406614536))) (node (node (node (lf 1206980094170578948) (lf 130851414065166) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 17114325179) (lf 115457138711704186634616894) (lf 1144024267790204968)) (node (node (lf 12684861595) (lf 1153030364848504874) (lf 12684861595) (lf 12684861595)) (lf 1108007568553853078) (lf 3195173) (lf 1026930679088971840)) (node (node (lf 3825541157) (lf 9445732885811436437596) (lf 3825541157) (lf 3825541157)) (lf 130307766132901) (lf 3309935) (lf 936847138179645452)) (node (lf 2023615) (lf 2007267) (lf 837764099160358940) (lf 7305604284502109274124)))) (node (node (node (node (lf 548899) (lf 122055186694156) (lf 548899) (lf 548899)) (lf 1531963) (lf 991351) (lf 8265006121918684200988)) (node (node (lf 945853788618670227) (lf 103364428267546) (lf 945853788618670227) (lf 945853788618670227)) (lf 127557309112518) (lf 14167680482238421270592) (lf 116561655726164)) (node (node (lf 15100780697) (lf 122059079008326) (lf 15100780697) (lf 15100780697)) (lf 12839492374438441861148) (lf 3522871) (lf 1008923977697722454)) (node (lf 130304812884133) (lf 128108608659625) (lf 900805697581842456) (lf 639585916695986184))) (node (node (node (lf 11074084997) (lf 8560289126291302236172) (lf 11074084997) (lf 11074084997)) (lf 68723839311925) (lf 8523849851) (lf 9371954881531346681884)) (node (node (lf 3825410057) (lf 891802890870800420) (lf 3825410057) (lf 3825410057)) (lf 1958031) (lf 3227907) (lf 1144024268192858158)) (node (node (lf 10773348921001831055364) (lf 127558247841886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 17114587351) (lf 3211601) (lf 138554572865660)) (node (lf 20401471528) (lf 138554573168868) (lf 9297996766251510611992) (lf 7305649318299359805448))) (node (node (node (lf 1188972293469052932) (lf 936826793187688462) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 9298023808193998979228) (lf 141304224719085) (lf 1144024267119116318)) (node (node (lf 102265185853586) (lf 13288128554) (lf 102265185853586) (lf 102265185853586)) (lf 117661972979858) (lf 3244303) (lf 9298276004821570879540)) (node (node (lf 8412526037914533249156) (lf 8781641079862801956934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1153045214564942032) (lf 3359079) (lf 9372081019704308629600)) (node (lf 9002857885867424759972) (lf 1144046262788341934) (lf 900806797361922076) (lf 130851011411976))) (node (node (node (lf 1171471) (lf 8191246159524894654478) (lf 1171471) (lf 1171471)) (lf 11806492703664705601592) (lf 9445881521099734106334) (lf 1080989266169593896)) (node (node (lf 12684861581) (lf 1062963868517138474) (lf 12684861581) (lf 12684861581)) (lf 5839167513) (lf 3195179) (lf 1135017070146060352)) (node (lf 57727112224777) (lf 1099008067021611172) (lf 3375481) (lf 1112503468176310308)) (node (lf 1515577) (lf 1859795) (lf 131952939335708) (lf 8559982881516640485388)))) (node (node (node (node (lf 1335429) (lf 140746884644876) (lf 1335429) (lf 1335429)) (lf 105016045559963) (lf 2089207) (lf 9371810766343270563868)) (node (node (lf 5704687641) (lf 108861986488346) (lf 5704687641) (lf 5704687641)) (lf 127557309112456) (lf 141304359002305) (lf 126457260376166)) (node (node (lf 1843353) (lf 140750776959046) (lf 1843353) (lf 1843353)) (lf 1135030266232471708) (lf 3350935) (lf 131956429357152)) (node (lf 3154468879) (lf 7449976939) (lf 6862900447727854010392) (lf 8190993954647226564616))) (node (node (node (lf 4764803079) (lf 84671925010446) (lf 4764803079) (lf 4764803079)) (lf 139101174472891) (lf 16980598971) (lf 9150620974244193681436)) (node (node (lf 101165338640520) (lf 114360215797796) (lf 101165338640520) (lf 101165338640520)) (lf 22549364817) (lf 3178761) (lf 1117024660661141550)) (node (node (lf 125905692565667) (lf 129757942218856) (lf 125905692565667) (lf 125905692565667)) (lf 6510338129) (lf 3227993) (lf 8265105231896812109908)) (node (lf 483379) (lf 138554371768492) (lf 1117002668952191000) (lf 846751500763217928))) (node (node (node (lf 7379454317793297612932) (lf 7305757407988951777294) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228341791) (lf 141304224522429) (lf 8264925063722461151272)) (node (node (lf 6241361947) (lf 15570108458) (lf 6241361947) (lf 6241361947)) (lf 14765695186) (lf 3326229) (lf 1144024268998164538)) (node (node (lf 6912548903) (lf 9445777909713082318918) (lf 6912548903) (lf 6912548903)) (lf 15504023779) (lf 3539303) (lf 1135043461646352504)) (node (lf 93696104730989123072213014) (lf 132507192074449) (lf 9371657643955939688476) (lf 8707854069482969071624))) (node (node (node (lf 1171597) (lf 9445624756539425865742) (lf 1171597) (lf 1171597)) (lf 17248559293) (lf 9408965512754617893054) (lf 864790096044884020)) (node (node (lf 990895282651873420) (lf 1153043558988234794) (lf 990895282651873420) (lf 990895282651873420)) (lf 8120967253) (lf 3178801) (lf 8486511185782886891584)) (node (lf 101716168319113) (lf 131407277777123) (lf 3187075) (lf 13960110160)) (node (lf 8120639529) (lf 8121131061) (lf 6862999529118679597084) (lf 9395585036))))) (node (node (node (node (node (lf 286725) (lf 103363488743436) (lf 286725) (lf 286725)) (lf 16711622837) (lf 16712114389) (lf 9150395794262824747036)) (node (node (lf 1712265) (lf 8781587005880947834894) (lf 1712265) (lf 1712265)) (lf 1468220762288046086) (lf 70927023808609) (lf 109963646435386)) (node (node (lf 10671579287) (lf 127555966140476) (lf 10671579287) (lf 10671579287)) (lf 1549304248956256280) (lf 3375413) (lf 1080989267780206656)) (node (lf 1044936279962468488) (lf 1908841) (lf 3441023) (lf 17181892736))) (node (node (node (lf 1089541) (lf 9445624755439914237964) (lf 1089541) (lf 1089541)) (lf 35738222026805) (lf 113643749955258445950943288) (lf 1144024266984898588)) (node (node (lf 5838725143) (lf 130852219371546) (lf 5838725143) (lf 5838725143)) (lf 1958097) (lf 141304224686305) (lf 1135030262943416416)) (node (node (lf 2886000675) (lf 130855843250256) (lf 2886000675) (lf 2886000675)) (lf 53332690001951) (lf 3162439) (lf 131956697792612)) (node (lf 61026049810447) (lf 200118431989860) (lf 6862999526919656341528) (lf 693629112224530440))) (node (node (node (lf 11208302727) (lf 90169483231246) (lf 11208302727) (lf 11208302727)) (lf 106115557138605) (lf 70926889361469) (lf 9372062967922403770396)) (node (node (lf 85232590957989897410068490) (lf 130852890460196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1712329) (lf 3195149) (lf 1080969475765305396)) (node (node (lf 125905424130181) (lf 140753461313646) (lf 125905424130181) (lf 125905424130181)) (lf 70925010313297) (lf 3162463) (lf 1080990369439334496)) (node (lf 1466531) (lf 1648386740300070958) (lf 8265105198911463276568) (lf 8560136001704948105224))) (node (node (node (lf 1155085) (lf 122055320911886) (lf 1155085) (lf 1155085)) (lf 17114341567) (lf 9445872513900345000124) (lf 1035937876733116456)) (node (node (lf 6241624093) (lf 990900775847247914) (lf 6241624093) (lf 6241624093)) (lf 6376054855) (lf 3440927) (lf 9150620990736868098106)) (node (node (lf 15503515783) (lf 9445732879214366670928) (lf 15503515783) (lf 15503515783)) (lf 13134604255219359170596) (lf 3162479) (lf 9395658764)) (node (lf 1466535) (lf 1153054011731804368) (lf 9150341751067296202780) (lf 8559928838321111941132)))) (node (node (node (node (lf 548871) (lf 108861046964236) (lf 548871) (lf 548871)) (lf 16711622825) (lf 16980549813) (lf 9150422815860589019164)) (node (node (lf 10403111059) (lf 10335109146) (lf 10403111059) (lf 10403111059)) (lf 127008023044231) (lf 70926889590849) (lf 1116998272247857216)) (node (node (lf 1581215) (lf 8560181066288524214332) (lf 1581215) (lf 1581215)) (lf 68725718605853) (lf 3359031) (lf 1008922878186094676)) (node (lf 10994736881380318601226) (lf 66527500738601) (lf 16107536451) (lf 76974940848136))) (node (node (node (lf 106501) (lf 9445669791436188024844) (lf 106501) (lf 106501)) (lf 68723570860085) (lf 1121531563521933496) (lf 1080987066340999196)) (node (node (lf 14429708439) (lf 8560226083593100328986) (lf 14429708439) (lf 14429708439)) (lf 1630351) (lf 9482761497348356702400) (lf 1144050656337707128)) (node (node (lf 1351717) (lf 129757136912476) (lf 1351717) (lf 1351717)) (lf 12913288357932669026390) (lf 3162443) (lf 1117019164847833190)) (node (lf 130854635823246) (lf 132507057823917) (lf 8264979098121896673304) (lf 8707556831907562078216))) (node (node (node (lf 1188963496369373188) (lf 846754799298101262) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 139100905971869) (lf 141304224768237) (lf 900822190659158046)) (node (node (lf 86871888846994) (lf 8781650068370359042084) (lf 86871888846994) (lf 86871888846994)) (lf 14430150867) (lf 3326221) (lf 9298167918430513791028)) (node (node (lf 6641602578041397330052) (lf 8707800060372300988486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248821471) (lf 3391845) (lf 1144046261780856928)) (node (lf 93091568025198314593337380) (lf 17114734831) (lf 9150593950447406153752) (lf 122054918258696))) (node (node (node (lf 10537246853) (lf 140747018862606) (lf 10537246853) (lf 10537246853)) (lf 17114325151) (lf 141304358887647) (lf 8486511172588747358248)) (node (node (lf 14832345243) (lf 990906273405468714) (lf 14832345243) (lf 14832345243)) (lf 9076798001593970114710) (lf 3227941) (lf 1035937878343729216)) (node (lf 2751766537) (lf 134706081079461) (lf 3342703) (lf 12013649934)) (node (lf 1368215) (lf 2007251) (lf 864785696924631068) (lf 7674539165976971395084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 127552744914956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 33539064422427) (lf 1040503) (lf 1080969474154692636)) (node (node (lf 3556974611) (lf 8117414153830718210074) (lf 3556974611) (lf 3556974611)) (lf 114362699792520) (lf 14167680481138641207360) (lf 117661167353942)) (node (node (lf 1581213) (lf 127556637229126) (lf 1581213) (lf 1581213)) (lf 139103322218709) (lf 3359035) (lf 131955758268502)) (node (lf 130303739076749) (lf 132506789404841) (lf 7895909108658213191704) (lf 6936615357632695353352))) (node (node (node (lf 11074117765) (lf 8781650055176219508748) (lf 11074117765) (lf 11074117765)) (lf 68723839311901) (lf 8389615675) (lf 8486529180390187106332)) (node (node (lf 204809) (lf 999889283538305060) (lf 204809) (lf 204809)) (lf 1071978771065127054) (lf 3318163) (lf 8265096203806836424750)) (node (node (lf 10773348927598900822020) (lf 129757271130206) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1843297) (lf 3244369) (lf 139654084493438)) (node (lf 20401618990) (lf 1135039063399366828) (lf 1080969473886257176) (lf 7674584199774221926408))) (node (node (node (lf 11342520455) (lf 990869989521440782) (lf 11342520455) (lf 11342520455)) (lf 4362592315) (lf 141304224719069) (lf 8265105202209998159902)) (node (node (lf 1286173) (lf 13959299114) (lf 1286173) (lf 1286173)) (lf 1744981) (lf 3260687) (lf 8265006138411358617658)) (node (node (lf 8412526040113556504708) (lf 9445723866517553774662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6913040483) (lf 3408231) (lf 1080990369707769956)) (node (lf 1098981675520925874) (lf 132507192107241) (lf 7895918118056491204636) (lf 140746616209416))) (node (node (node (lf 1215988393071165446) (lf 8560181040999756775438) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 12953575613) (lf 9445881521099734106302) (lf 1080990365681238056)) (node (node (lf 14832345229) (lf 1071971067906097194) (lf 14832345229) (lf 14832345229)) (lf 8120967255) (lf 3244331) (lf 1144024269400817728)) (node (lf 7046766601) (lf 1892455) (lf 3408249) (lf 1466410)) (node (lf 8120639541) (lf 9224480056518695862450) (lf 1144008873822109724) (lf 9445426597056309575692)))) (node (node (node (node (lf 1204359) (lf 7674737324360576057356) (lf 1204359) (lf 1204359)) (lf 855787295844221082) (lf 2023655) (lf 954873082634993692)) (node (node (lf 5704687645) (lf 114359544709146) (lf 5704687645) (lf 5704687645)) (lf 876635) (lf 141304358969537) (lf 16107765932)) (node (node (lf 15101075609) (lf 120960238452816) (lf 15101075609) (lf 15101075609)) (lf 138553499295900) (lf 3375425) (lf 1117015866312949856)) (node (lf 7449468971) (lf 7315742763) (lf 8264852997332330070040) (lf 8707502788712033533960))) (node (node (node (lf 1543626759) (lf 7305604285601620901902) (lf 1543626759) (lf 1543626759)) (lf 103916399665325) (lf 17114816699) (lf 9298194926834138529820)) (node (node (lf 1269787) (lf 120957285662756) (lf 1269787) (lf 1269787)) (lf 2752593) (lf 3211529) (lf 1135039059170656302)) (node (node (lf 99517413531813) (lf 130857453863016) (lf 99517413531813) (lf 99517413531813)) (lf 8657838175) (lf 3277145) (lf 9150548947436481200212)) (node (lf 417827) (lf 1957999) (lf 1144024266716463128) (lf 9127149576))) (node (node (node (lf 106507) (lf 8560136005003482988558) (lf 106507) (lf 106507)) (lf 4228243487) (lf 139104664527069) (lf 8486313014205142695976)) (node (node (lf 33537051025421) (lf 15838576682) (lf 33537051025421) (lf 33537051025421)) (lf 134155184283858) (lf 3162395) (lf 8486511182484352008250)) (node (node (lf 6912598055) (lf 8191345275000580702288) (lf 6912598055) (lf 6912598055)) (lf 15504007331) (lf 3178861) (lf 1144050660901109880)) (node (lf 1515699) (lf 141303419347177) (lf 6862945485923151052828) (lf 78074720927756))) (node (node (node (lf 1171593) (lf 8117504219226196017166) (lf 1171593) (lf 1171593)) (lf 17248559289) (lf 2105473) (lf 109963243782196)) (node (node (lf 1302559) (lf 108864268189756) (lf 1302559) (lf 1302559)) (lf 6510256153) (lf 3211569) (lf 1080987068756918336)) (node (lf 128104447385737) (lf 9076870068535266394310) (lf 3219847) (lf 13959618640)) (node (lf 8120639513) (lf 8389566565) (lf 7084360458003596869660) (lf 891789696731267084))))) (node (node (node (node (node (lf 90119) (lf 7305757406889440149516) (lf 90119) (lf 90119)) (lf 12953526441) (lf 16712114357) (lf 9297969746852769595420)) (node (node (lf 114358739894408) (lf 8191345238716696985614) (lf 114358739894408) (lf 114358739894408)) (lf 1468229558381068294) (lf 70927023808577) (lf 109964049088576)) (node (node (lf 10671579279) (lf 129754989428796) (lf 10671579279) (lf 10671579279)) (lf 6376104027) (lf 3391797) (lf 1117024661869101120)) (node (lf 1044936279962452104) (lf 66527500755045) (lf 3277185) (lf 936857586157355078))) (node (node (node (lf 872488965) (lf 8117504218126684389388) (lf 872488965) (lf 872488965)) (lf 35738222026781) (lf 1153058410315284712) (lf 8265105201110486532124)) (node (node (lf 10268893331) (lf 140747824168986) (lf 10268893331) (lf 10268893331)) (lf 1712271) (lf 141304224555201) (lf 136355549380728)) (node (node (lf 87650737709102135901454371) (lf 140751448047696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69825498701855) (lf 3227975) (lf 1117018065336205412)) (node (lf 104465350049934) (lf 200119438647402) (lf 900818891721572376) (lf 6936669400828223897608))) (node (node (node (lf 13355786375) (lf 7305649321597894688782) (lf 13355786375) (lf 13355786375)) (lf 139101174472885) (lf 68727329366109) (lf 9372080982320913285148)) (node (node (lf 102815008792731) (lf 140748495257636) (lf 102815008792731) (lf 102815008792731)) (lf 16175079633) (lf 3244301) (lf 1008916279774150708)) (node (node (lf 125906229502117) (lf 8117504250012521594950) (lf 125906229502117) (lf 125906229502117)) (lf 8657838161) (lf 3277151) (lf 9150621011627589025888)) (node (lf 1466515) (lf 140203907735783) (lf 9150548914451132366872) (lf 108860778528776))) (node (node (node (lf 147335430619140) (lf 127552879132686) (lf 147335430619140) (lf 147335430619140)) (lf 12819325103) (lf 2089087) (lf 131954818482216)) (node (node (lf 51131384569869) (lf 999907975236206634) (lf 51131384569869) (lf 51131384569869)) (lf 1108007568553951382) (lf 3490079) (lf 1117024661466447930)) (node (node (lf 8486285992611741450374) (lf 8781713142954398154832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 128108474425509) (lf 3211631) (lf 12013633548)) (node (lf 1564839) (lf 1153054011597586640) (lf 783720903631814684) (lf 6936669403027247153164)))) (node (node (node (node (lf 286739) (lf 114358605185036) (lf 286739) (lf 286739)) (lf 16711622809) (lf 16443547829) (lf 9297996768450533867548)) (node (node (lf 14161207443) (lf 891797393312661530) (lf 14161207443) (lf 14161207443)) (lf 1035945575462789254) (lf 70926889394241) (lf 1135012670757371968)) (node (node (lf 1843359) (lf 114362497499206) (lf 1843359) (lf 1843359)) (lf 68725718556701) (lf 3424567) (lf 131955624050772)) (node (lf 10994736881380117200906) (lf 132506789404901) (lf 131956428505155) (lf 7674476113383164837896))) (node (node (node (lf 2483134469) (lf 8191345237617185357836) (lf 2483134469) (lf 2483134469)) (lf 68723570860061) (lf 1153058410315186360) (lf 9150593952646429409308)) (node (node (lf 14429642887) (lf 8191345245313766752282) (lf 14429642887) (lf 14429642887)) (lf 1958111) (lf 3162371) (lf 1144052855360962684)) (node (node (lf 55528894308389) (lf 130856648556636) (lf 55528894308389) (lf 55528894308389)) (lf 12913153249393756520478) (lf 3195211) (lf 1144040762612105318)) (node (lf 1071961176664227982) (lf 139104396091565) (lf 8486340027006813945880) (lf 8781343808202534502408))) (node (node (node (lf 1188972292462395396) (lf 9529802766) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 9298023808194401697948) (lf 139105067180253) (lf 8264979101420431556638)) (node (node (lf 102265185861787) (lf 12616957994) (lf 102265185861787) (lf 102265185861787)) (lf 14295916691) (lf 3162383) (lf 9150620987438333214772)) (node (node (lf 8412526040113757855906) (lf 9445669823322025230406) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15101305041) (lf 3457381) (lf 9298276029010826690656)) (node (lf 103916265447589) (lf 140203907735727) (lf 9298194924635115274264) (lf 127552476479496))) (node (node (node (lf 11611119757) (lf 7674737325460087685134) (lf 11611119757) (lf 11611119757)) (lf 1581121) (lf 141304358887615) (lf 9298167911833444024360)) (node (node (lf 121506572230797) (lf 999913472794427434) (lf 121506572230797) (lf 121506572230797)) (lf 6510272597) (lf 3326245) (lf 131954818678848)) (node (lf 7046766629) (lf 9003074085041039229092) (lf 3482023) (lf 12013830180)) (node (lf 2023575) (lf 2056419) (lf 109962706780188) (lf 8117261023746805940236)))) (node (node (node (node (lf 1106053) (lf 129751768203276) (lf 1106053) (lf 1106053)) (lf 94905178124558541550665770) (lf 974951) (lf 9150449837458353291292)) (node (node (lf 3557007385) (lf 8560136011600552755226) (lf 3557007385) (lf 3557007385)) (lf 1044949476249747592) (lf 141304359002361) (lf 123158725492832)) (node (node (lf 1843357) (lf 129755660517446) (lf 1843357) (lf 1843357)) (lf 139103322218653) (lf 3440955) (lf 1117010368754810966)) (node (lf 130304812884109) (lf 9150666052579048063144) (lf 8264843990133075312664) (lf 78074452492296))) (node (node (node (lf 1105927) (lf 6051225688587089690638) (lf 1105927) (lf 1105927)) (lf 68723570810909) (lf 8523833435) (lf 9150611967044938924060)) (node (node (lf 10268893321) (lf 1071946878649974820) (lf 10268893321) (lf 10268893321)) (lf 1712209) (lf 3547567) (lf 8486511175887282241582)) (node (node (lf 95119098552483) (lf 130856782774366) (lf 95119098552483) (lf 95119098552483)) (lf 6510338141) (lf 3293521) (lf 1144050658216755320)) (node (lf 20401618984) (lf 131957302001836) (lf 963880281621315608) (lf 8191093033839028895752))) (node (node (node (lf 11342651529) (lf 999877188910399502) (lf 11342651529) (lf 11342651529)) (lf 4362592287) (lf 141304224653533) (lf 8486511167091189219358)) (node (node (lf 1946378253) (lf 14764703786) (lf 1946378253) (lf 1946378253)) (lf 761941) (lf 3293455) (lf 1080969476167958586)) (node (node (lf 8412526040113757855876) (lf 8560289158177139441734) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7181492323) (lf 3424615) (lf 1117024664285020260)) (node (lf 1098979476296319140) (lf 141303419363565) (lf 8264852999531353325596) (lf 8191291192222633558024))) (node (node (node (lf 1215997189164187654) (lf 8707754993589701623822) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 17248559295) (lf 9445881521099733975230) (lf 1117024660258488360)) (node (node (lf 14832607389) (lf 1153035862406725674) (lf 14832607389) (lf 14832607389)) (lf 6510272537) (lf 3309867) (lf 1080980471687053376)) (node (lf 92919941079177) (lf 108203214782563847118798886) (lf 3449251) (lf 16577511494)) (node (lf 4362543145) (lf 8389599349) (lf 6862972507520915324956) (lf 90169349013516)))) (node (node (node (node (lf 1335431) (lf 8117459182130410602508) (lf 1335431) (lf 1335431)) (lf 1126004373065261234) (lf 2023639) (lf 131954818383900)) (node (node (lf 10182981046451145162756) (lf 120956614574106) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1486246157188874250) (lf 141304358904001) (lf 136352865026168)) (node (node (lf 1843393) (lf 122059750096976) (lf 1843393) (lf 1843393)) (lf 138553297895580) (lf 3440961) (lf 1135030264822464608)) (node (lf 3154436111) (lf 7449960491) (lf 9150296712871999160344) (lf 8781289765007005958152))) (node (node (node (lf 2617368583) (lf 7674539167076483022862) (lf 2617368583) (lf 2617368583)) (lf 139100906021045) (lf 2072701) (lf 1117024659453181980)) (node (node (lf 32437673631771) (lf 122056797306916) (lf 32437673631771) (lf 32437673631771)) (lf 22549364817) (lf 3227913) (lf 8264979113515059462196)) (node (node (lf 95119098552453) (lf 140753058660456) (lf 95119098552453) (lf 95119098552453)) (lf 70925010329681) (lf 3195229) (lf 1080987070099095636)) (node (lf 417811) (lf 1648386740300103782) (lf 7896161310237346398232) (lf 999873890375516168))) (node (node (node (lf 122891) (lf 108861181181966) (lf 122891) (lf 122891)) (lf 8523341855) (lf 139104127525053) (lf 8265006128515753967656)) (node (node (lf 51131384569883) (lf 15972810794) (lf 51131384569883) (lf 51131384569883)) (lf 16376307922) (lf 3195163) (lf 1080987068354265146)) (node (node (lf 11745435815) (lf 8707854109065387671632) (lf 11745435815) (lf 11745435815)) (lf 126459139874978) (lf 3195245) (lf 1144052859924365436)) (node (lf 1564857) (lf 141303419314385) (lf 8412471988117571960860) (lf 7305550241306580729868))) (node (node (node (lf 1712271) (lf 8191291195521168441358) (lf 1712271) (lf 1712271)) (lf 1153027620231151800) (lf 70927023841401) (lf 1008905284121002036)) (node (node (lf 52228882915343) (lf 114361826410556) (lf 52228882915343) (lf 52228882915343)) (lf 8120868889) (lf 3260721) (lf 9150593972437638709312)) (node (lf 128105521160329) (lf 9076870068535266394278) (lf 3375485) (lf 14898937907)) (node (lf 12953526453) (lf 7852564533) (lf 900818891990007836) (lf 936825693676060684))))) (node (node (node (node (node (lf 155655) (lf 8117414146134136815628) (lf 155655) (lf 155655)) (lf 16711688377) (lf 16980549861) (lf 7084387479601361141788)) (node (node (lf 1204243) (lf 8707854072781503954958) (lf 1204243) (lf 1204243)) (lf 15503794375) (lf 70927023611969) (lf 1008911881190768704)) (node (node (lf 12819095707) (lf 130854501072956) (lf 12819095707) (lf 12819095707)) (lf 6241869851) (lf 3424565) (lf 1135039060378615872)) (node (lf 10994520702000933650442) (lf 57731273498665) (lf 3309953) (lf 1112516664597741638))) (node (node (node (lf 73733) (lf 8191291194421656813580) (lf 73733) (lf 73733)) (lf 68723839311931) (lf 9445854497302812360888) (lf 9371909845535072895004)) (node (node (lf 14429659287) (lf 8560181047596826542106) (lf 14429659287) (lf 14429659287)) (lf 1827015) (lf 9482770506746634698944) (lf 139654084264062)) (node (node (lf 11208532131) (lf 122060555403356) (lf 11208532131) (lf 11208532131)) (lf 69825364451359) (lf 3260743) (lf 1144039663100477540)) (node (lf 130854635823270) (lf 200119438647396) (lf 8486313005409049673752) (lf 8117261021547782684680))) (node (node (node (lf 1122313) (lf 7674584203072756809742) (lf 1122313) (lf 1122313)) (lf 103915996946589) (lf 68726792364093) (lf 8486313008707584557086)) (node (node (lf 102814874558611) (lf 8781541981979301953572) (lf 102814874558611) (lf 102814874558611)) (lf 1974481) (lf 3260685) (lf 1144024268595511348)) (node (node (lf 125905692565637) (lf 8191291226307494019142) (lf 125905692565637) (lf 125905692565637)) (lf 15101321437) (lf 3318163) (lf 1117024664016584800)) (node (lf 1482805) (lf 16175194343) (lf 8486511163792654336024) (lf 114358336749576))) (node (node (node (lf 147336437276682) (lf 129751902421006) (lf 147336437276682) (lf 147336437276682)) (lf 12819325087) (lf 70927023726687) (lf 1117002670025932840)) (node (node (lf 10537361549) (lf 1044943972181000234) (lf 10537361549) (lf 10537361549)) (lf 1108003719927611542) (lf 3457315) (lf 1008916280579457088)) (node (node (lf 1384489) (lf 8560289170271767347292) (lf 1384489) (lf 1384489)) (lf 130307497681061) (lf 3285391) (lf 9396215820)) (node (lf 1564823) (lf 2056437) (lf 810742501396086812) (lf 84671790792716)))) (node (node (node (node (lf 548883) (lf 120955675049996) (lf 548883) (lf 548883)) (lf 9150449853405299277976) (lf 16443416757) (lf 900825489059872796)) (node (node (lf 14161240211) (lf 936833390257455130) (lf 14161240211) (lf 14161240211)) (lf 128106595147913) (lf 70926620958785) (lf 1144019870012129344)) (node (node (lf 1286297) (lf 120959567364166) (lf 1286297) (lf 1286297)) (lf 12839366271999406669852) (lf 3473719) (lf 1144030867007455316)) (node (lf 103915460010125) (lf 136904835916005) (lf 6862891440528599253016) (lf 5682236760618164142088))) (node (node (node (lf 303109) (lf 9445723834631716569100) (lf 303109) (lf 303109)) (lf 35738221977629) (lf 2056315) (lf 9298167905236374257692)) (node (node (lf 1253401) (lf 11006197796) (lf 1253401) (lf 1253401)) (lf 1826959) (lf 3195139) (lf 8486313017503677579310)) (node (node (lf 10773132748219717271556) (lf 140752253354076) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 123710025162911) (lf 3178833) (lf 136355549610104)) (node (lf 4362461225) (lf 139104127590573) (lf 9150422813661565763608) (lf 9445426594857286320136))) (node (node (node (lf 9740061028098481635332) (lf 891790796242894862) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 9298023808194401632412) (lf 139105067180221) (lf 9150422816960100646942)) (node (node (lf 102265051635858) (lf 891816085010481194) (lf 102265051635858) (lf 102265051635858)) (lf 14430134419) (lf 3211535) (lf 1117024661063794740)) (node (node (lf 8412490009117514285188) (lf 8560280150977884684358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248821469) (lf 3539301) (lf 9372063005305799114848)) (node (lf 846777897163571364) (lf 17114718439) (lf 774706007795548188) (lf 129751499767816))) (node (node (node (lf 94568470126724) (lf 8117459183229922230286) (lf 94568470126724) (lf 94568470126724)) (lf 8657575997) (lf 140204578824415) (lf 9371954888128416448552)) (node (node (lf 121508719730843) (lf 1044949469739221034) (lf 121508719730843) (lf 121508719730843)) (lf 8120885333) (lf 3162411) (lf 1117002671636545600)) (node (lf 31338833158153) (lf 1062977070778040484) (lf 3252619) (lf 936847139790258212)) (node (lf 9076653869361316282518) (lf 2056403) (lf 1008900885000749084) (lf 8191048000041778364428)))) (node (node (node (node (lf 1204357) (lf 130851279847436) (lf 1204357) (lf 1204357)) (lf 94905178124558541550665754) (lf 2040055) (lf 9298023790048298139676)) (node (node (lf 5704491033) (lf 8781496940485470027802) (lf 5704491033) (lf 5704491033)) (lf 127556839325832) (lf 141304359002337) (lf 125357748748388)) (node (node (lf 1581209) (lf 130855172161606) (lf 1581209) (lf 1581209)) (lf 123160135106716) (lf 3506491) (lf 1144031966519083094)) (node (lf 129754989961356) (lf 9150666052578913616040) (lf 9150287705672744402968) (lf 7674485120582419595272))) (node (node (node (lf 1006706695) (lf 6936669404126758780942) (lf 1006706695) (lf 1006706695)) (lf 106115557187765) (lf 17114833147) (lf 1080990364875931676)) (node (node (lf 12416393353) (lf 108862657576996) (lf 12416393353) (lf 12416393353)) (lf 22549364817) (lf 3383707) (lf 1080987067548958766)) (node (node (lf 125905424130211) (lf 140752387571806) (lf 125905424130211) (lf 125905424130211)) (lf 53332690051153) (lf 3342673) (lf 1144052857240010876)) (node (lf 434227) (lf 138554573168812) (lf 1008916277895102488) (lf 8781388844198808289288))) (node (node (node (lf 13490266249) (lf 103363622961166) (lf 13490266249) (lf 13490266249)) (lf 8523358271) (lf 141304224653501) (lf 9150593953745941037086)) (node (node (lf 4093878299) (lf 14898937898) (lf 4093878299) (lf 4093878299)) (lf 134155184283858) (lf 3326223) (lf 131954818629690)) (node (node (lf 3154452519) (lf 9445732873716808532038) (lf 3154452519) (lf 3154452519)) (lf 6913024035) (lf 3457383) (lf 1117024664419237990)) (node (lf 1098981675319574692) (lf 141303419363561) (lf 9150296715071022415900) (lf 8560226073697495678984))) (node (node (node (lf 1215997190170861578) (lf 8781541969884674048014) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 12953559225) (lf 9445881518900173848766) (lf 837768498280611892)) (node (node (lf 121508719730829) (lf 1062970465587003434) (lf 121508719730829) (lf 121508719730829)) (lf 8120885273) (lf 3326251) (lf 8412724209487914467392)) (node (lf 128104447402121) (lf 108203214755541699262988326) (lf 3539321) (lf 13959299123)) (node (lf 8120705081) (lf 8121131109) (lf 1080959578549895196) (lf 7674584201973245181964)))) (node (node (node (node (lf 1335443) (lf 8191246158425383026700) (lf 1335443) (lf 1335443)) (lf 1126003273486450842) (lf 2039929) (lf 1117002669220626460)) (node (node (lf 2080579607) (lf 122056126218266) (lf 2080579607) (lf 2080579607)) (lf 1712327) (lf 141304224751841) (lf 139651399909502)) (node (node (lf 1008911880251736216) (lf 127557308317776) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1826911) (lf 3522881) (lf 1144037464077221984)) (node (lf 4228243471) (lf 1941613) (lf 9297870665461944008728) (lf 9445372551661757775880))) (node (node (node (lf 4764852231) (lf 738668407033200654) (lf 4764852231) (lf 4764852231)) (lf 103916399599773) (lf 70926889492573) (lf 1135039057962696732)) (node (node (lf 85232590831888008332066826) (lf 127554355527716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 22549364817) (lf 3326217) (lf 9150422829054728552500)) (node (node (lf 125905692598437) (lf 130857722298476) (lf 125905692598437) (lf 125905692598437)) (lf 6510321745) (lf 3277149) (lf 9150593983432754987092)) (node (lf 1482931) (lf 1648378493627318318) (lf 8265096191712208519192) (lf 1071931485487185928))) (node (node (node (lf 221195) (lf 114358739402766) (lf 221195) (lf 221195)) (lf 12953575611) (lf 9445872513900345131228) (lf 1080969474959999016)) (node (node (lf 4093878285) (lf 17180917802) (lf 4093878285) (lf 4093878285)) (lf 16376365269) (lf 3293467) (lf 9150593969139103825978)) (node (node (lf 15503532199) (lf 9445723872015111913552) (lf 15503532199) (lf 15503532199)) (lf 59930430971941) (lf 3309933) (lf 9127223304)) (node (lf 1515687) (lf 1085498367919587536) (lf 8486258964412544385052) (lf 7674485122781442850828))) (node (node (node (lf 1155209) (lf 8560226076996030562318) (lf 1155209) (lf 1155209)) (lf 581699) (lf 70927023841377) (lf 1135006073687605300)) (node (node (lf 10551816850382935736334) (lf 120958896275516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8120967193) (lf 3309873) (lf 9298167925027583557696)) (node (lf 1044936279962468516) (lf 9076843046387410583718) (lf 3416479) (lf 15570108467)) (node (lf 12416622761) (lf 16980582645) (lf 8264952078723155656732) (lf 999876089398771724))))))
set_option maxRecDepth 524288 in
private def p14667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ca501c4cd13c9280622a83b08acf132426084b3099a159a4bbc02d024201a44bb842293e327f426784c300cd013e0b580b3009d10ee4f8807484d309a421d847893ff0d641be49fd833225d24fdc55703b127e616582e493ef0f4c1da49bf881e26fa19ac305066927d64e7806893e7133403949f192de06224f7c12103110cd619a830e93db12b425c804c93d706644f484cf00e927a6278805d0736066414e8011802206224f3c4b90a460a0a2c2c199130616124f2c03713090d76094835c93c7068c0c449e18982019a4efc0e100cd270e26d83070182003c27349b1806e012a4d6c02500d126ae171857486f30c242b14365806e01ca1aec36506f20d724bec4c30b7b00ac032458780ca000403a4585873606640c54125824a07622c0c43b04d208722bfc1a112e915ee07e80bf000e01ca2bcc39903420f022bac03f050515be01b84c1099a01d22b6c39b0332159e03a80090311029e16580a68ac700ac4d640bf80be02fa2a6c4151385152e17f85bc830f01840c3418d80c2063209ec41502790dde20a837686eb10541ba418b80c2062a211c06112f91046208842288d3104c23440c380be030a060c05f01810a1613f82848a330e14397407780ba01da0e5c1b7039501ce02e8072850709fc141406780b6019a034c05b00d110e60e08438895f15d425744f78a3213da276c51909d9136628c84d889af146426b429d8af60a72009c57b002513a62bd84e8824b15b409245478ada15322a1c57f0a9513862c084e08a77151c2c345398ace1612296c5670a7512c62b784b08a5715bc29c45258ade1492273c57909cd12b62bc84ac8a1f15e42b1450d8af2150a14ec52d0539139e295829c83b3143c0ec44af8a1a0762092c4e70249004e2578012896312c400944ad895a004a4bac05d12e9100620b89b0859f106c4d540a9859e02a20d5c41903550e3e1c78400933f106c4cf49a7893a269a4c9c4171325264620b8990885b105c21645bf882e16fa238c41908e1087e0e0821e88f3106423c4473883211ca215c4170855109e20b8426884b105c2124477883211da048c1c50121074e0df81d286ff106c1bf438188360e021bdc41b06f50df620d837c92d710744b542eb883a0baa172c41d05c90ba620e82e88a8b159c2a249ad80b6035404489ad00d115a62a3856892ff119c1e045218082010c0f744cb87320f020a6c027029912fe28c84be82ab132c28c853705750536059804a8033055400c814c82fb05f40f744df8966137a288c1d90a42144226ec57b09b922b6018817b02a912ee25d84c38af6130a416c02512fd1fbe456882d01ba1fba456c0db01ca22b24eec447074915562ba85548a031464280497f82e625fa4edc01d029d152600e814a89cb152427249d985aa0c3a4ebc53d0a6115762ae857b0a61275603284cb0a3214dc4e449d3816601460138050843b070410e4439887208724e8c20504f9273e28c84ca939b13ec0d944ef89de15e427c453d8af614f2173c41d05cd272e1a182c093930d1416049c7804a01924e2c2c1036a25b627f853492d305b44c7495f92be01924b1c27504f607ba4afc96d074913fe2a384fe92b714dc15c43418682256c19c833f12d1256e1a0895f066a258a1a0c33b068a0d044ad49c382b204f22afc5470abd02a605482e48a171064134850a88eb106423a49c1848210e423049bf837e08040e9421b8382086a4dec347063526ee03284c30af612ec02549b980ca26de15c89b58996146429b421b84ce086a214c417085112f62b784bc936715ec2ae497b882e25ea4d8c20d12f5085e0dc80bd042d26be0dc8216817f0c2407e80be935b02fc26d84c08a0f15d428345138b02144a4d5c15f06fd2676130815c8417105c105899c85bf105c4ce41fb8372096405e841103f6027c16f415d82ba06924d4c3ef08c5269e10289a584c609f216fc10103b20b7c27147ed81c61fb24d1c419086e11c2122c1bf048a07f420581d28ae7101c23141d7837e075a282c5050ae5147e2058462896b12d428f45578ada155a200c4170802267c0ef84269343105c2028203084d267e1ac837e8a0b15fc282450b887611d225bc4b70a1607622a8c5810aa126761ff842683a306fc0e841d5837e075210ac1b90429266e1cd83a4835710dc23941a9835207940d540a5814a02e20e7c1bf039d26660e08439043d265e0e0821a8b87105c2e14371883605841ad837c86df0dbc1f48370932b1c143ac84810eb5171610281830b83079413e442d840e10b216fc5750a190b6620b820b08590b5e16c83eb05bd06161f383ef05ad06060c081df030916fe105842a85db16fc2e085c505da172a4c9c20d0859170e106842a8b7f16f42e182ef0b7d16f617982f90b7926462008424931f00b44c6c0650362262e261857b09f506260308188931315e42774987898e14fe2b3853e89eb00a40b8804c896712cc27a44f18af613c24c2c1a100e9260e03a896f92de13c2032c05b00c926060b5897f807201324bec39d033606224bdc3ff085101d602e80748a4715e4291497987360e8a4bbc4ef0af213024bac03f00e925ce0308074899b15e426644db8af2136a4b8c4dd12df15ec267496d8abe151c26444eb8ade13aa053c0a705ce0a9c4b547578eae0e1c33a496b814e0b9209ec35306e904d609a813d0041) (q (ReplayFast.packedGroup 6 0x36c4544a9f867a0ada54ec045051916961a6831a87430e641d0423d847a033a2b3c56700c9149603284c9098212cc26685a48827134429289aa8173077c05c43bd882610541de40c18426030254dc0eb019910e613c80e9023d08e612f823908710de64b0837911551dbe094802082ef1dbc3b881769533084c3924a458c6e28bc50649bf820a291218cc9bf03a6102c18c4a9784c209f254ac26308ed286e0308a1a888f111c549c39907492a460cd81b2951f156c001898914312a36118809c8117022c0104a8b857625b40d84a8982f205d40f74a85873a2a12543c19b0781289e02f8a26950b066c1df4a838a1e156a505c01714152a0608280cc944f0c242734a1b860a0e7427341c1838a070406741d1881a07424f9c45d01ea26f24e1c0dd1385158e0d18a1a83e70c242b140a7883a029a04ec1f3013926ee18389f292e300c44dd495b870e25c22a6c3870a99075610081d48153107405444b181d60c6a077c45d01dd086625884d081df03bc18e410781d2086408380c88adb14bc266853109e215b22d2ca2712e5136604d85a4800f256c25f84d9000d04c6014813094ff00a453ec16b13ed100e2018424826305c40984a7b897a14cc5234a798072283253bca3113a5283e19f8a0e94eb05c40148a3a94e705ac01b802914e320b40264a3583320aec5218531001213c450c482d897213344b94505806e28d44c24241848220b2224c2a7055a0dea04eca710a0a02721fbc433089107e61fb838b03f21042538c3f9039529be20581d092f71284103897a88bf03d4202418b87fe10920c2c18508bd03064c484db0316061c14d800d0181286e50d89e294db14d415e4a67868e047a202c4590635080e2028202807b00ec01e84ae8407080c21549a588ba0eda24dc207093626921ecca6707b2020c3e744df860e084c4f984df0e4929ae0af817e94cf2484533881514d6219c15d8a558a6214bc26184cd14aa161a514ca29036529ae1ec807b0f9d29a603d8866892309bc221849094cf0f6403f87ce94c706c40fa81b281ef03dc52b4a5981da01ba49cc03f0ad7068452143dd8242108a1ecc3d912422964516881487b30f6446d819900fa219a1ecc3d9127205cc53181b087b30f641ee893f128201f443380370342236c1ce856b08ce0a844994a658686283a531c4fb09862964530c9c7102929660408a5894bf27940d08a5a94b3296449045b98b7225ca52cc07910ce00dc52c85b9899a16e251aca3509a129760cc897314b728a40d84a578066295a52cc97311b5295e0c7806e8e4b0e7439249f7807227da049c061012529560cc88da83130e7409083bf09ee06222b5c56b00e9270e02f8213073a270a4ebc07910cd0c464eb83108e170cfc16a870a94a7121c37749db802a276a2b5c4d50ad20f0227bc4f70ad50d661ac837a947700dc4fbc2bb13eb28c402649f38426037406041038116040c06541cf83fe073a4ddc175024e052a4dbc36b06ce0fca15fc337057d0a5e14c829f052d06e60dc82590a2125c60ac837786a60dda2c1c115142d11a62c184688e830da40c989f68e7f0304006818c8abb0e6c15e855d074504f651d813c850b00e414243b386d20eca2a0c31113ea150216dc40905b51cee076831680d326dc034404b806e28dc0254739804a26ea00fc01f02a11a0607e83648bd7037c034445f8626102422f42e79086219c1af886485cb0b9c15382e48bd30b9417645e78bd21a042f382230bd51a062f48225045219e233bc03713e60132325c0fd0426192a2f4c5e90cee08bc340424f81ea093a388c0290ed916e629782ba8af7136c266857a8b6f0f541db45b5807e290a0eac40f03a90bd62da82f50b6e0bcc2dc42f585ee0bd438d45b58e2216d417f87148c6f0ce415f45ff8bfe1824115862e813b0fe404e454b871218da17dc029006e0132178ca15017f25c405f42ed85da152c17d82f505e21cfa17dc73b05f61d022a5c2fd0a960bdc39c4a518a420162527c6650e460e2c397430f85aa0c3a4c3c39909cd0c3e07089df130e0c3a526c5310575292e182829c944301845104a49807e0a12523c33f0571291607580ca866b0b5419a418d87360632507c2b9141e14c2141c039050510a623b847103ba0f9c214472b83d60dfa392c19b031509c612b82708e430f1423b466784aa09c2331c7210cce198c1c286608e431c941c583890e411c9639583870e49290e15d84ed00e9290621b8474947f00b40324a3d84d611e251dc12302b6062251cc4ed057128de51882b8946b12f40a64a33807205324f9c9f3097114de122801889db135c29b413187360d7c1d1813109da1582518c4bf0a6d04c60908130945f14942994a2d804a26d615d89b500c928ae15d897d92fa14c2514c4cd09f1289e0048a188037006c02c4a23881a288a512c03f00e5288e0a281d094430e6c14e4a1f834201da50cc39b0311260e0678a19019502760f98410800f0274003804a82fb260c4f1417782ee05f24f3c2e313cd287600e8150943725bc03b4a1984ce10e24b9c19912e5024e090812f012612c250bc193006601ba2b1c0fd0ac5285607e807694270d3c18d4a09941225d2508c4cf141f130c4ef4a0d85c60a0a4f1c39d0242278a505c01f029d282626784c300c920b61328438897720b425d89c6940f130c4e34a0581fa) (ReplayFast.packedGroup 6 0x269c121827d03be11cc21b842f0226045c085811d07962a5418f8581019a0c6c1638331055e06b40fd83810b2a2424050859b0912167a050c8fd017a096444b88370b2602840f14595845a08a42d44593921223f41a188928703164c179859483f707ec17f83808373027c0dc438185ee18920fdc38103f60bfc17b8652870305640ad82ff0cb1055e1e58263093a090c24d89a70226047408b810b04fa16040ef847307da0e042d68437152a0c7c15082af035a169c2f5815712121d1447e45a78c8e169c32d41578bd624240ab85c7091217320abc2ff0caa19ac35a81570c510e061e28721054e0e022f5c229045618ea2d8c5eb0b611666327864d05fe1662239c49d04c60f2c23945eb891208d448445a78d5e1b3430085a702af055c0fd45ad8b5a1b8c17f86da848707f4121827c8b4b1bb439882270dad158601685ea8007066400144e58332068446e43c389ca0f0a292c4c9147d145e3a3874909161bea202c34f080900ae292802b01aa226a22fc11d063500ae28b80d50056037c2b0834f08be22422b0c9d5114914962b080d501c2149404187a68a4b169406a856101061a2c015852489cf13341cc84e700162612292c5250f4516962b080d501a6020c3d287ab08ba1692345c07d0f1d0c0621083008c8b06644c745618ac2170e01b87388ac328ac06a889b00fa20e22adc74f0ea2122c380451781aa038444e44e589ca1a3423e868a89cb121424086a887871ab4347848b0d550dce119899a865719140d8418383ca07740c1425984b226bc08084e50a2d0b86233897f07860a6c1b9832b05c22a72287c045051e0162219c16b14bd085e21982168a032a3450b41898336062212bc1a10ab615842af82570a1e140429a85790366121c15e456f867a037c0344553873627720a9c15300c9109e02e84e6843707dc3334207840e109a062c0c5043511a64c985c307fe129a172c2cb05c9031e16680c7012110d64d183b6877b15bc4e343a387320e8c2ad8561099a273c2c342578732156c28783bd0ac2140426681a10af2261403b81b314c6095c0028327007a10d4234443187320ef426681a10af2261403b81b314c610c412b8005064e00f4234454386a60d8e2a9854306c51b2e13781b28cc700fc3b5443b8342201a001c39b0a4a000c000843a8c8b13ec321c4f113dd18fe1cf863d80d61de231cc9c902d600a44fa463384b6027c25b46318dbe02f432b45d38c56174c31e447584c611d22eec0310bb9177e15382948bbb05d409343f781b20354417421784b2085a1cac22d07ed0c8e1ca83230c690e561ca85dd070a177a1cac389071618ca1c9c369072905fe09d839302fd18be244847f0c8518b61c1837f0cc5146628c87228c4f1fbc48045e19212240419e88fc8bb3120c32245d58c5a18bc23e86308ba7122431f4127824e053a0f5c5d303d603844d441eb8ba607aa1cbc369072d152e31e854b0bc1146628c87288ba7037c06b87ec864718e41c385e285170a2c3ab8754843b097c10e432186420c8c31283290c610c8e19283230c4d0c862ea85d30642176233fc1d307ce08721e6c0d300cd069e1e681a68ce700b44dc4591884a26441ff83b08adb15b415e41ff827607fa180c2e306760c0226cc6cb04461bfa145c28b0ce20e14339428b87160e243a940ad8152008414580ad05d1026607e8676812f026404b84d88133164404c85fc819f0b3406746798cfe1a3411a86788cff08cc117867e8e230e2c096871083ff07fc5374995892a268a3aeca13132a1d7438449ed84fe00e44f64a9781e6285a4c0c029130122fe0b58173117d284e2328a12940f12145034a2f84fe289a055c0ab145d0bc604480d905e1276619f89d8951b034c003404b804e0cfc059804a930f09fc4c345878342161a027c029009d29e6271810085f705ac17d4007804e0cfc059800694e3064c1da4a5b834225a2517c32f13f1287616a880e94272654509875d890a1d72509c47d0e0d1d76245875c940f11f424186fe9407081454b480794b601d23f2c681140e133a3c0c03914f214a425f814c861f0c1419c830e8ee700ac4dc42b986720ae451789aa8edb1154509452583321492003c2d5000d1dae26689848ecb280c2604761832a115c2db435b82c20d6c1bf471189162a320f5c80701b21f9205cc1eb0171078e51c8984838700c450e805880d71e04515876500d601fc3b0406b808e1dcc035876d0e22070c03c876a838705ac538406b83c6076c559806b06d2060a0dfc2bb0a6226d427881538006108a035c1c3037e064c50b806b02a529c601b8a709567070c0df80330326052a276c2bb09da27922dcc0370b71070607581c09563018c04244ef824205ac211819b09de06c2557c5310a5e130c2668586955b290c00089b4955700dc4b948ad83220da445649f7804e05cc4fb45b5833216d2099c121005e04ca034c02b00d1181e30b822b0c0d01be0ca806e800b001400589869553084c469431984020c6239cc0b30e71286e01c814d14620aea263ca1b0ff10cd607089df066a131a3a2c3450e8904ce0e481328a7f00ac01787f4866b14fc19a49a981aa224a1f5c3eb13511846308862f090218c2553c72f0e520e2433247a581be03543d2423d8032282c11e4aa5811e0b72551c2310bf92a8622e83b887e7023c1f948a981ca))) (q (ReplayFast.packedGroup 6 0x8c22b80b9022a187205cc0d3130607aa011c1090066008c0a4880c804704240348333002a008c21e80b902930ea40a1809d06ce0da414f82a306f604b205cc91b01722472096c591154d0426034801502120ea40a18069013a0ad400a844b093e2a9c16b81aa82130ad41a8409d813a01a41b481090692247a084c069002a00c4019802306d210f448f87cd0212259c14f8781129d04261998813126202e618280e10a8101a600a803306d201a405c8813123e0a9414f82a3125224ec432891313be198c26040b980d2027600a803306d2204c50789288137106c20b8aa6812f12841034069802a0da41d7840707520b5c0348417085616440f081db089626dc04b809b0d220b5448d409b802e0a8414f82e905a1025e1d483af0062027400a806912f60da4234809705ae1c2a04bc7c901661682034c01505ae05240a1803306d20ea455380b9012e1c3416a880f01f2249c19c86c5013601a207cc36706d2112204bc2d712360b5438640158752050c09680f9002a2a9c1b383690892061404b40b9853e0a8c1ac40978752050c09680f9002a2a9c04b803106ce0da40db80b906fd00560bf8031006604240d6801501f2025c096803106d20a240dbc2a913fe02e605c82f4835b00540bf803100660da41ac82a3010900561b48015006224c43e687811225005604b817f025a11340188033002a0da414682a9053e107431f89b705960c5c069881310ca1f3449d87651359046e2728868812f11541b483a90b220ea41b4836702861154096809702360d34189844d154e06ae20d801706ce0da40c282d10c7e26da0c2c2890e560ba208dc44913222a9a04bc34706260c540bf812d08ba0524018803306d20ebc0c289990356179c086811b012e1f8c41887f10c96200204bc02b012e186a0d5c901112a216c40487e50f85061600b831508ba260a0bfc2a508aa0da44c8812d08ba050c1d482b1055e0aac1ac8aa706d200cc409893d1262247c2b78902825b0da4018829681ff1a9435384830d4103e622a836907521642055c26f0d11027604e81490062050c1b38369075e0ea409680ab05520a8c14a40ab886e00cc00b80ff134628f423c826908ae115424c80d1015603e40f585e70a96240a096c2a10bbd0276096814902860d9c1b483af07520272096c03100660abc084c2a1010903fe24a82df03ba06aa04ec4370066005c09580ff132a268c51e847904d211ec22b84550932034405580f903d62a9c04e40ff806200cc15180c4813b187c2f3809d0bf90316158808481770dc44ff815081570794236837c813f0c144f5408b88760684000898c8083010404540958176027c05387350de6031439b80950d8e1ccc24583f50c4607dc096841101fe16ec17e82f70e1e1c5c05586510436146c28982170db208ec484810903c20d2c4fc410982fe288c39340ff87060fd4100817f0e4e10340a283ab021207441b681d50afa08ec1f8870f0a261b6407f81cf0ca105fe0fc83850cd21cb40af817e825b122c0fb8577096a199c3288185091607dc2bb84b50cce06dc3284109828a08040ea81d10e1e08ec18683950db1025639a86f3018a1cdc24583f50c46027c05381f7025a10442bb8095096a16ec33381090ca104b60538623025a06b432841b785fa0bdc0fa870e835b02540c2c1090b7504b61c18735013e188c06287370e66071c379848b07ea07dc10d851d0a0e072c09580950b760614393812d070a19a4396820914d506161c183ab06dd031639980a709460eb4062870f06260612062c6f3014e027c062411185920f92062c0c50d8e026c31140ff85fa0bbc2dd8717065e25aa062c3ad094610f4199840b03e209244e084610cd206b448286d9085e094c16288fd056e14c44d98a93074a0e6c10a85150aaa153439683c7120d027e05386f30e6a02ec311809f0e6e089436c82410d6208bc36381f1035e19a205dc115014d027e110848b046608c411386230d8e1b6408885bb013e06e4334409f8442027c393840d028a075a04fc22103f215c427081b703be07740d786b1018a19444cb8255013e02ec07f8071034906de0db822104ca19fa062c241018a1cdc1198622814f1cd438f80a705f21c3a053c7350e3e0bfc2dd82f3014e1c5a0fac0ab0e2d07c612481fe839f088412382490c46085c39b40c5847e03120dcc13b039d06b648283a7058a157c53688fc825b1b1c096873507161c4439b81b9013a11ec247871f0e6606b40d7872d0d620f2434f83ad05920f820dcc7110e6e088c36c869f048206de0d786b0835b07d41a9812d07fa072c28185090aa2151c2a68361035e0e642658a83074905560aa8066834f044c085832082af00dc52e40bd82d62972050c263093a090c13e849b134e044c08e81170216077c0f8858108e610dc0ab80a1017a16640d386bd0c1202542d541a7882a06b42fc860d0b1e176c0db83f9091205641c484110ae218cc0d385f4835b0bfc2d885a2817b1afc2d780950c1502860ab847304c6127412189a70226045c085858104fa07c408e849b014202f41e58a94817b10dc217831f08de0a8420a80cd07c20f8c1cf83ab07060c6c05e85e30bae18d4301859702b204b41a983fd0372153c1b040bd835a02f432b86310b96027c12c41ad845a08a436840bd8b2602f432480950b3902860ab8263093a) (q (ReplayFast.packedGroup 6 0x23f40898421088609bc377818b0de101b650b80d3050201fc14a806c8163004c48f80b10026217c009807b09761f1a04ec09d12e502c60588217010208de009885e8163085c11b8789055a02c211bc01301061f7a10cc8bf04321f5a117c15106b60a2a110c0570d09085e03c8216843322fc0b687b2842f01f4104c0131019054e26184f102a5067e01589f082c703844f84013857614c426185bd0025017e0c88aa08027017c009401f946a1fe2009c01302c600e43ed8a45003d06761ea8a0082c7004c092878a803f004c1578810802f005c00f412580f61f6a065c32b0ff102c63c087e0810f130c2788153115d009601289b880bf004c2da87f8809b03ac3b64027805a0d0c4dc401380fe01e4026805f01da021c50b80f7002602c40268347004e218a058c04d00be03b450b831b087a219c15d8531109a028e4d9899a810f01fc03c8013048e210a013c079004e017c03c804d01da0aec29889b30f021e4c3c8899b087a1104117831a804f1e043cd401380fe009c009804d00be03b450b85b511ba22bc21987ba804f004c026805f01da285c3b6807f055a00fc15c85b50f7a082431c88f8802701fc00987cf004e13b449f4073954a260a013c2ad0f0224ca009c03f009a017c0768a350ad60aec29784cd00e603ec065808700261efc026805f01da00fc15d852f099a01cc07d80cb010e004c15682b90f95004e01f82bb0a5e133403985230aea028c5248533097a14c4521819d033e28d413f8a7f082a017401389b102c6004c05883570249074e4f38980809b01fc026413d93fa02760cc8a28809b04f40e9809d009a039c03c8a17110e1f6450b85b911ed04f603c809d10c228d446a809d80fe085c09e804d013a01e40738a1710cd085e026809d01ce285c09e821380961f3a09ec13d00f2084c4fb8794842727dc51a87ba827b0134095809d00f2039c1098217035204ac13f813d057614c44d9844710ae046c426818f02b6266c18585e4842f0eec09ec2bb0f2a04f44264213946a076e02587ba82030c1419b8311057d013603f810100f20134123410180f2013442140f987ba212a026c04d13ee01fc07c404d8202013445d8a7311a90136023804c820301fc02687c880bf286c0e9807900be01fc080807901e601fc15d8531136614bc13f81db0f220e6c4cd8a27087a26f43cc41db857614bc266803f146a15ac50282210f7d04063c78a350f45017e02f88a100f204040e980f3142e017c01381db14fa20d20edc88b14e62222080c1d301e6285c02f807f0f421e8c08087ad0562084a07cc5b50f75017e0e980f300be03dc50b8079120a219c46d89fd12de08da04cc8db047e219a02fc0790112017c03f809903b60864421802f01f2085c3ce4219849220fa0edc09900fe16d40ed89391169076e46e82150f75026603f8099109a210c044805f00fe00bc07c879481330ab404c85b5115d026601f808900be09fc0178219005e235c3dd816b0131074e04e88d500f216d4430409d83a602740ed88a1111628d403c883883b7285c069807f00f2076c003878e80df03c403741d380fe027412081d300f220d20e9c07903a61e3a124ca7f0f21091e53f8794848301fc04e81db83b6012c3d1423f94e6230204ec09d057505be0b782be817f00fc05f421993fa048410c423b80fe01e43ca4237833222840068a99126608ce156893e83df0cf40f7422f869e1e7a110c2ad0f79084e3c787ad13fa1db415684cd0f5e1ea42978a9e809b01e4026879503a6210a026c5b5115e1eec219804d0425086e51a88d4809b0eec02682bf04360ab453988bc809b0174297804d099a27f4457421b855a235a10bc1010f21085621984ef1099084e01c88dd118621a44168980827b14c41cd89b312f2266c222852f0a4614c4278813d0509080610089fc84130ab445941ef946e013a020c04103dd08060cc8643099d07fe0d283d083f7066c50c401b802e006a0fcc8571072270c42641f7857a14c427883dd0ff107d60c883b28203040415d40bf817e28120f8c1990019078619e86cb12da0af2006c213061203f450a84cf09ba13c400680c283b7076c4fe409d8a6214f404e40098a6214bc27884cd084600244c241db899a14bc523416f8af614ba036c69b00da1872006c00d030d056e5108a4c820314c427883dc809b00a401c827f0a5e058c297804d0a461054142404d80ba00a401c827f0a6214bc29984cd0a4612f44ba8a25050a0a0c026815b04b6028c0b784af0a22138c2ac837506aa0a745258307020104f61a983630279075613781b483a729ec4c041d194620afa0dec1a302f906ee3c0878c82c706ec0de84ac82bf057c1c8899e82c305840b1802082cb293c4cf8aa68087010c0b241cf80f6217a0e5c27909550716263880e837329cc47641b78342066c42840f581ea10120d6c47b0359025e1ff8096812713ac049417782f605da0d6c2b5068106ae12f81fd046e09f20c2c02b1006035c3f3417f822e01620a4c8fd1552226a08dc11b09ca066c426414383be1702096c19914110426183898681f304840b589ec8173181c11182310c19027618380d913b1023e0e2808f136d01a60ef81d312e1008e143837a802b008c1618014804700540188369053100561d4814300d2027400a834b06d203e40964015875201a400a8033002e) (ReplayFast.packedGroup 6 0x59c28581a5035604540dc83c501c602e409d832283731c1c309822d0da906ae28b83c504de1be437b83850df906964d083510375059e01782a90072064448c805f122623ec1378167039204540f6816d90160394487416784de107c0b6816703aa13f427f85390a6a124c22182c1128905b64d0803102a20d6c1a8816d0df20e1c37b40e3921e038c47d40d98056207406c87e880bf06b448640498772006e01c82a9005e006c0248191028a0eac47d89191226142c137814b0226042c08e849b028603342e981b9133e017c0d689c507121d0a0a5c26f04010346148803114a201640fe854880930aa41488236803b0f4415881a480370aa414882a9007200bc4c8801b03220eac09f891912261d740a18164803700e41548991005e006c0a0801d023a0d0411f8918803b007447d82470cf2090408a81e8803b094408a82411231006e01782a900721dd40f589910062007402481130216047408b81fd0356006c52880d104e617b4123805f0c4e0cf411f404985522644017824f12310076018814b003a016408b810f04a201220f5c231018a2a5c01c40c9819207aa129c81f067a206a127c351048109261e18918848f25344a98823048e2422024c3510091091e0728154846300e4062858303260aa414a82308483029c11f8a0714a508fe38f871d08fa1c6a11bc35104630d0434a41cd8226117a0c2c5e103de14c42618803030a019a05bc179039a09dc05b820e8457045c16b87470e7a0bf42e4422381de18ac1fb802b0fe5085e2418a5283a71a1433d82230d05061e0e9818684130eb429b40c381862422100c6d50d8608ac38341ef858223f2024c341009107b630c861708fa18520f4c6211546183a05cc0b90bf2181411385fa83af11f437841d3868206ea024c1c9009107462ea862f0bb219020e4c55b140e1d3424086fc8093012448441bb8376136437041bb837608c411586d283771af411386c083731b3c3ac822b0dc9067e13786ec830f23f40c3890080bf017c47e41878956242419e851680bf22a402f882482e311ac1a584a882c7045438c40ef8e961d1c24286fa8187037c071882e809319f435182310d0d00e601c80c30f8e00e445c8039030e0122046c0910041012642f8a7311a500e601c802f055222da01cc0c3055200bc3e282a9005e00e415882ad037221740b5802914e619dc07e888c807300bc15480ef011a00e415882ad037205ac076802907a605dc3b68a3b10b2058c43c4039855200bc45b82a9011a030c01780390f8a1d841568079037221740cf891880730aa4061802f0f8a030c01782a903020ab40c380390092242c4aa88a710e607c44734039805e0aa404680ef055a061c0618181007201260b88049005e23ec14a81630cca0f5448c40498376239201cc0ed005206044858873006e05ac47380390392162402441c190c6058c43540ef805e03bc15480c30f620ac44228037057614bc2668973116103be15480ef005e030c3e240ef855a061c154802f038200bc42e80ef037306e447241c190de29cc47141bb90e222fc0ab41b994e621c20b6c16d0cb9067e01b81ee830f01e4046416d8cda1204337416384de0cf44e2413d948e28c417d40ef83a20bea06ec1f111a5035e0cc8aae817f02fc42e40c380fe023205fc8fb11a222640f88910816321fc4b088ab01fa0de2049c16d0c8a234a046c2a9005e2434017880b116e28fc2618531055a18dc488406d8c6e255a031c99f07a100fe290808d004100be017803f142e1d04079806c807f0ab40318013007e209a02fc0dd0fd500fe03180130376018c04980130ed200bc03d87df007e1fac075876d00be20ac05888fd03d203ba058c063002601ec3ef826f027a1ff201fc03f00260c2404480fd140a02fc26780d709ba23f4061845d03220844127826d013a1ff2017c02f02c500e60eb840f08b60c72017c02f00c6004c058803900f2211a01cc19f00c600bc05882ad00f2004c3cb887d0072074a058c01305621f7a017c063002602c4156802f055a004c48e801300fe03ac3b687f710560b8c19d87fd024227f41008199099e134c14d84f10a8a0cb40c380fb04222a6a058c19f055a004c05887d503722322058c0b10026226a0cfc063048105de0ca89a480c7004c140806302c60ab40f6819f038203ac081876d05d2017c0bb41e985a607a20bbc01302ed07a601f8013141a149c294852d09ae27f4477830111e905de1408291123a247c49282e308421a4c3898715075a100c18e405f82560f4c1ae8369076205dc02f845b089a0fcc4c1419f83d208dc1568013033e23b40f9888e83db07a40f640b1807e02c20f6c0131172217c016812d11a507a603d806380c603120bbc41b03da07a420b877102ee0e4a0b1c01302c6246a024c16b12e620b402484d082c7004c104816301250826104809313be131425e801314661f1a104c013039d024e10b8241041201b43a08013055a00be11f88d3005e00fc009827f12e620b426887c702d601260498048848301fc10442178026085c10482ad00f21e5c3c0887c847f004c3d987811191085e009807b00fe1f7a058c413140901b6009891b0026247c058806d0412004c0b1c16311a501b6058803f002601b445c82ad123a26ac294807f097e13d43e3406d85020a440098033142e01b41ea806f124a)))) (q (q (ReplayFast.packedGroup 6 0x272200dc02f055200e400a87410036243440588fb02da055200dc01500720da400d817b07a600bc1548741032207d4456824b047a03642f8401b807200543a08084802b00bc1548913007200bc154801507aa0e7c05c801b08aa00d404b84a505620a4400e8a71010a00c424c803f0a3205d420d835b055a02b408989631222069c08180d8807f00e4018802f055200541ea839f0172006c01a8097048a08ba01ac01507aa00fc0b8802f05520e7c05c801b002a115c01c83d5003a00fc01a803108aa244c4888049092e0a4428c869b021a04541ad80ad012a1c4c19480e30ba1012601782a9002a0f5400e8913007e12a414883cf0a3100fe01f839f005e0aa405c801b002a11442df403f805e0aa400a83d5003a00fc4898291149d00fe1588039003a00d4018839f005e0aa405c801b002a12541ea8451040610ac0a881df03ba0d6c0ff4035802a00e41ea801d14e2031200ec2a9052200bc154839f0172006c00a83d5075e1a6a00ac039002a00740898a16803b0ac415682a9002a00fc01a829105520e7c01780b900360eb404b83c7003a244a01ac39f005e0aa405c801b0092117400a80390286113423a809700be00d44ce89d107a2079c16783f105d60a4402a811d05e900d60188097052209b40b2817f10e6239c01a809c80bf050c14a85c500d9012615882ad073e00bc15480b9003600e400a8085007e018c02483ad00ae047448c805f0d2901261da819114062744131804907a1018e01f8039005e0aa41cf80b90036005404282090062025c1da81910286244c145822f06fe0fb428f403f805e00e4154839f0172006c00a80850752018c3ba8069040a00fc227827c80d30e7c01782a90172006c1d4801500c61dd41d7803901360212024c2cf07d20fb42314015855a005200ec6970d3a0e1434c40158072005450b80f30072005450b80d3073e00bc15480b90036007421e804900d201fc00a40698b06064c1058068809325344ab810112a500561588015073e00bc15480b90036117400e8049075a023a024c02f055200541cf80b90036117400e8049010900561cf802f055202e400d801d007200540c883ad0562023e48c88fb010a09bc02b86ec802b005403d839f005e0aa405c801b12320074105835100d1012648c88fb04de088200ac351002a02141cf802f055202e400d801d041624641e58057014e085c38d86e7090a029a00ac01507690076017803905520e7c05c801b087a005400e83ad003226840248033024e282c4ed876f142e034c03f80f3052a18b44a489550202253a024c2b1009101a614a86950d3a123c342404980720aa41cf802f0172006c00e83ad002a02141488031029e04a42ee8019134218b4489401d803a00541548039005e0ed40c8891911f6244c13787030e0a0e2c32f401d873e00bc15480b90316006a00ac2ad055200540af803902820e7c01780b9003603441d483af00fe0074024844d0eea00fc047805700d1023e285826507a101a60e988fa803b00bc154839f0172006c158803901a201fc00a845d089e1dd401f8069020e0072034c775011e007201fc03f136d00561548291002901261d483af11f602ac123401d81b2012200ac01500720aa41cf802f0172006c1d783a9003a03441b5806912b2067c485406980d2059200ac2a9073e00bc05c801b0752007400a81e500d9005601782a9073e02e400d83a901a201fc01c8015003a02dc227845d1482244c3ba8165154e02845288161021e0324047822281a30aa41cf802f0172006c1d482b101a2060c0af8a4102ba0f42068c03905520e7c01780b900360ea400e82b101a20a541d480d70a1610dc520826b0ae6079454d816512aa239c439890b0c96229a06bc295010a285c2c180a71232058c24386ec81a300e4154839f005e02e400d801500de031200ec2df071e077c0ee8a410039032602f8918817301ac3c2401b855a006a04dc11701a101b60b289128037006c1ea806d0761018e0f2826304c2018a036c01b007202e4064813f01ae0aa414883d5055200bc036809b0f0d01b613d827500da00e206bc2a9052200bc15480390172006c1ea819111f6051409b80d7094d04de47d834f022a038c0f440d78b021692064c0390172064c06240b98b6e006a050c03102ca04640ef8a5080db00c408b8a50807f00c40bc8137007e2a22024c049121a243c18789108093207c40d881d0fba05bc3f4401b83d601fc00d807b03d5006e01782a9003601b40e6804880db2534411887911d20664557806c809300bc01c82a90092064405085e104a6037c0aa833b128d028601780390552012405083b1032223ec13780b901920f1414889130dde1ba41c286ea81930a4404a81d70ddd02e600d81eb055200e44d080c90376142c05c40c99342046414882d9038502e64d0819103761bfc3608235084a18441f380eb043d02860c881450756246405085e104de052c383850b08fe1c22050c91913221d74285814b0171012600d81cd076e01241e5802f05520922024c9910771006e0f5807f0092006c05081ea802f005c06440b9900a233c42c80d703dd028601782a90072064401889191226017c47d80b9023a044c09d816704c6028412189d1045d059e07181d08277268410383e7043a038c2ff40b9805e0aa401c81911232244c47d805f04de) (q (ReplayFast.packedGroup 6 0x14c02f892b0116025443389210f9e291c29884c300f2298204ac9211256084c045c08b00fe2052045c33512550006000898480bf014c02f808b0136235404a807910c1026e04d80530116017c03f8079057e14c44d983050152213451085530b16063c42b40a9866e15b40ed40a790ba15b4468409b80a6022c02f82bf0a6214d44d984e909e213fc04d807f00f21e54421884d005205ac0908553133606d40c6812f10ae10f413680a18422071c078824c8137022c029833700be15b403f88af027a1eea04ac3390ad9022e045807900bd022e04587c71236014c42f8037013e234a03bc9e90332133c03b408b80fe017e045805f00a6025404bc01310150256009830f121d017e031808b00a6025440782bf0a5e01ec3ed805f0ff10256031808b00a60c3c03d88610123000c46a408f901a217c046c00311a5022e029880d010f0cd448d406d8c6e05ac53b40698672065c35040638556021202fc3050736027c005842680b30d3c22c81ca80ab0154412405781ea23f202ac87b000623aa029c933123a014c02b80550109015e03f8933102201ec431800311ad014e03c805280ab247400982ab1221014e4318a3511ad0126264856909fe13043be8863086224d2022c39903420e8c04589850af215fc50f8a63077e05644ad803b04ba27ea021c39b13360664547895e8083066c0a989cc804714d429785690a1a0b82004c023123a008c004804100f22042020c023002a24d40df88d68047002423d801500462a544d1807b055610a4149872f0e62122c37640238046119c00482ab00f60a4c3994023804e002419e801500f21dcc40b40098012008c48e402f8ac2262c365401d873a00741ee4023805e119c004847b073e18f442f8017004622e2017c009004f0054491400988f600541cf806b002e0024013804100fe05dc480893504de00bc424879902d606d44b682ba805f068427687b50d9613ec278802e8083009c23d839f00d6005c00a89350082221442489cb0a6213c40214041802a11ec1cf806b002e0024013893500fe0aec298852f09e213344f287b5005f0f743de4027801211ec1cf806b002e0cf4013802f00fe05dc020804504de0af429a84ff152220fc0da816b0f210116420879309de212a020c17708ce0cf40d08035057a14d427f856907820e74365807f0f7100d651c89e4805f009c233800908f60e7c0358017002a00d40178467067a0af4298853509e213fc29d804104de12445488852808303e4420403588ce11ec01781a103c223fc15f852f00fe13344f287c0805f065421a86a6804f002423d839f00d6005c00a8869002a01fc013807f0fa200dc0b58a5d11b9009e19e87b7006e0b0429784cd12e622d2004c47b073e01ac00b8015005e00d401387e10ffe00244e4402788f60e7c0358017004e00bc00a80350082212451f84c90966010e1ee8854808311ec00a81a1117a28fc33984c909fe1b2c0d985e1091a11740d486ba806b232c41983450ce500be23d839f00d6005c00a802f006a00fe19e867303ed00d600a847b073e01ac00b802f0fea0cf415e853102a620fc19e82bd0a5e133429884c30b0d00be461833d0ce6205a013c47b073e01ac00b81ad057a14c42618027102228fc45e4027835a005423d839f00d6005c01382bd0a62130c29a8569005e005408d897f073a28fc3fc402f810e1fd2013c817125a009c461402391a600861ce81a313c6007627b83c0802f005c50b80f3003a039c06980351249007600b801d142e005408981930b06268c02080210769005e00b802e80430da44c84017803a005c22e8085002a268c011802100ae014c01f8239023a044c08589d1019a079c07f813501220b3418b4021802e008c042801500420e5c14782b28043005c011801d08ba021401880151346008411c811d0226042c0a18245019a02ec07f83af051606140218345016220a2021c62b0dba08a43644021802e008c00a801d1346010408c8015003a268c00b802300820c4c22e81a9004209bc38285b305fa1bd2020c0ef0082123c243875a808303bc38484830e09008e00e8085004605ec1054023810a00c400e80150082116c21240178046045c0858113023a007411c804307d625ec00b89d103ce0b6c2f44017848a25ec1a08045002e18aa022c01513460ebc07f4043802a00744d18023023a064413b8245010a22b416f80fe8047005400e89a300460214018801d002a010c0bd804180820aca021c18b00390106200850e807f1bb439784850e65008e1a0835101dd007600e83690761007600e8a970046073400e4023804600be00a8925128600bc40c403980120aea017c1bf11bd008e00e8015007e0acc00a875d086a0ec409c814708ee11c41f7826904d62a6c0f38085008a0232010c90308421c1433a81af0d71007600e80150565007600e858303260d04350401d804210b400e40218042105c20c875d0f0500861d880150072021401f8031005e04e41b3813f028a0d041a88517030e01140d480210152012402c820f0046010c02081e704ce047c06382ec808301044cb4049821e030c315403f93220ec201cc34106a21a8201ac86b126e24bc0b788a4805f06441db401d86820d4411540158562005200dc05d09cd005601c801506d21d0401782a90036067448688d1123221744058199155e) (ReplayFast.packedGroup 6 0xc6a00bc07f005a005c3fa807b00fe1d8c3b3880d0ff20a043ed81990552205c1ce83dd031200742b181bd019613cc4c4815904ba00ec0b484eb09f212dc0ec81b3054e146c2ab881112b600fc0998270802f01ec01682a9002e2134421804910d1005e004802d0016005c154811b0036008414783db007a000455788c312860af4017833d120e27cc49a403d91ba22bc46f8043005e235c4f988cc8043008400088c312d224ea010c8dd115e296c46c401b801200b400b82a907b2006c1f04017805a002446988b90eee1dec00b885f055219140cc892302d20e744f180410042158c4bb84f1009e0f6c12e8565007600f449280d512fe29e2024c3dd09661492016c07f0092002403d802d0026000e468885d000600041ec8015122d00b642f890d11a622e4016812c8093025c406401790be005c48f401b88f601fc29f806513720a9c26084cd099215a42af804d00362a4c2bc8a1f064e0122026c339126901061ec8041147d002e03f800a804f216443b883b009a213a011ca3500bd002e03d800b101e2184011892d00022352011c00b10c2203c004801501220f62005c0270026002402987db1016015c40b81a100b2002c1ed828f10320d0c4e5802300b5002e004802700a61f6c02b8059102e0684022800b067e20441a582d7143a06a43594059902e004c405881500b2016e153881080b30afc182801b0a5d015e01380530fb6005400f881480a7283c0134043867a016a013c07f00f6203442f805910be203448d8027124210fc021404587ca00541f140278012249448d802707b60f5c490892300f620343bd877710be277c020c4c9008a1302013c07b101a217c02c880d123600241ef8335055a247200bc093117100260138053002e0a9c004402780a6005400b800900ae009c03f89f300f6004c03587dd10ee21641378041109d01ae009807f00d6202c000805f80262342013c01700a6002402b89f311fa09bc03f807b002a009c3ef888300822142013c01700a6002402b89f311fa09bc013890d034228a42bf4057802e015c03d801300fe017c3ee8a6510dd017e0298015002e015c009807f1016004c02f800114ca238a02fc01314ca254202bc07b10be014c03f880d004e000402b88ea80a701fc029801700be27245348a551029017e029801700be0d14056812480bf014c00b897d1391016e01182bc80a701fc49080a3039d005e03f8017054e014c009880b00a6004c02f801500f6217402d806b8026245a02fc05300be28ac40a405f80a601ec02f8067803e1f6a02fca2b00a5016e0d08aac80a701fc029880c80af284402b405380a601ec42f8059802a015202bc0010afe238202ac9230002234a029c80d124a01ac029896500f6017a029c01700d60a9c03d805700a623f407a805480a7037c03d806709821334029405780ae03841a5807b00ee019c13c805900b501de07481a900b606dc2fb40539246014c486405780f623f4072805700cd010e02188d280d70ab400b405f91020004478405780ae016e4b28883000623ca02cc4c90ad2157c260805b152610f425384650af221b4084883c80af130426684c90abe111c440857f1295015602a895c802f01fc00b404d8112137a00bc0170056005402b8819102e204403d800b86721f6c16081a103c614bc00584cd142a1f9c02681c480af203400bc07b00be00ac00a8059002e01dc431401780ae00ac00b805e80b3250c1a784550962016200bc39f00d60ce431b86730a62130c00b83cd0ed9005e00b88c480bf00ac00a805f10c624d403bc00111ad017e02b802b002a0ce403b805f058101de19a892c80bf14c40a9833511a9015e03d802b00ae2492000c1a1073a054c2b384cf0001015e02f885f123a0d3c22a84b11136234c0f8805680bf021c48e405990d224d40f988a280a715fc42f404f836e05f2015c05f0056250407a805300be00ac027890500b2228446d81f113ad01660398940809f205446d892100b2219c03d804e80b306645578636809f28b43e7402b805601e4029805f00b2013c07a8076809f0164029804f00ef2294435830901fa01dc46f404f80b2013c029805f069e021408d81a906721ada042c013055202fa034c8b710ba10cc48b405980be00ac054805901ee03d446288df0fa629cc4354059815201643e9886b121200dc04588de80b3017c039802a809f017c01580a900a6249403c885f0136016442f87c70136226c34084d1097a00dc07b804f1171016644d80dd11f900ae04780530152017c042806900b202941a7802b0fce0c2419c858d02b61fe2015c02b02a9016608289bf00b2004c155891880b30d3c02c4069811e02a403480a58fa628b440c406980be0d3c047806900a502160548084808b13fc2b484cd0089023e054805300be24943e3880d138e13242b484c1069e023c44d80a508b209e4253846511a60e6c517890d05522a1c49140a591360c243e3880d138e130426d84c9096623f406d88d302921cfa047c34f011e03ac0828a81137e016440688fd01be065c2c085cf0bde0c942f9405980b210e410680a4815301fc03d80a900a60ce415e8531098616f43ed80ad8ada1fe2055c85d00062342054c1cf00fe028e046880c813703d4039409582f6143a039c0f3069e1cec258845300e5022e5558585013a133c11380a280bf))) (q (ReplayFast.packedGroup 6 0x1e040114007805e001c006802f006e03dc00880bd001d0016002802f000f00dc0088021013e007a002c02f008e0a640068007000a03dc0148011003e07c40094007808e0a64003800586de0604002866100360d7c0074007808e0a6407b8033005201cc022802b000e04740cf402f801a01fc013400d854600b42e1800c800f03b452c80070e7610244e080cf05b900b60018026800301c401681a100160ef40004009802a0022016c00b005e020400c8027006e053425c84cd005a01d2017c00b0fb614143c54005800a0862016c005036d00a600288fc804f00143e34025800a2482011c00512190086002891a803f001448e401d800a249200dc005123d0066002885e802f00144914013800a226a008c00511a5003e00288b8801b0014406400b8106000a003c0ed0635001600282b500050016002800f000a001c3e58339000a00443ca800d0015001e15680068023001415787cb0672001400887730f15004600280710475001e00287d10022001c1998013003e03cc18d843d000a1e543af80170015004e00287d100f2006c3c54007800a0a043e882bd0a6226cc278853509fe15a400387ba802300143e4833f000a002c00880050f9201e4507878a80231e54006c56d0f75001e005819b0aba0f7454281b1070e0032002c01300220074005839f056a01e401380f3000a001c0b98a75146a0aec29a852f0a6613fc26684bd036a0d94028826d01f602bc533811f069e0444012802b01ee075446640078032001601380f300f2001400e800b10ca05cc00380f7109a0ab442b81c1069e0aec29889b3133610f418d4019803a002c51a88d8800f007443280070015001615a800b073e00741ef800500f2008401180f701e606a408d85f70032002c00e88650efe240c46c803704ae0dcc04e4023803a002c1cf8181117e0dbc33884ed05cd008603c8020800b01e401082bb0a5e13344f28861003a002c15d852f099a279400288648043002c0188868803b007401083830026002c1cf82b500f200a448880230012246419e80a68047004c0114029855200a403c80210706002c016802f006e15ac018ca3511b900be0958013001621a431b85310a6a26cc2788569001a2132016c86309da24d2014c07900420094036816b005228ec4314021854e0082013c00b004e086c025802780f2009c0058861109a291c29889b30aa6215c0788a56804f01e4012816b005228ec0b5802900162184426839b02420cfc52389c50a6209b44d984e909e227744cd812f031a215c21e80a0804b002c4218a35115d008e42e891700d2279426a8569099e13c44d98013001604ac468800d92f2266c1fd81fb150a048c0064021804201e400e40218026002c011885c803b004c008c01100160aac5168066801b150c1bb400b8026003400587c4801b0034009800b12290036009800b056a005448b801d001a004c0058a97004222c42dc80791089008600984ef0866008200ec01300160046516880a801b0ad400a80130016004400e89510a02004c00582b5002a00744a88011118e0ad4009813d0019007600880130016007447180790b7221ba00ec01d0022285c01982b5002a004c005807900de039c2768026803b002c00e402180f2213a00ec013003a22da008c2b5002a004c005802d0016009400980210ff6207440f819b073a0afc0088530804b0ad400a801300160094016c951141e2082012c00b0026008440e833f006a0abc3ee4021802606fc50788e2803b13bc468400b80161f3c00e800b056a00543ca87d100721eea00fc7950f161f44000c0010f75007603c800b0f9e0ad400a878b0fa2006e0df87ba803305cc545400b856a006400d801d00160f6446d886703322aac26a84cd09fe14bc00f893300560afc49580f70d96241200fc01d0032006c0058233003a006400d800b10ce236c55584cd0a5e135427f84cf09e206641ec83bb0352291c49580f701e624142fb8725044a2a42005c033056a005450b806f023603cc07382a7003e002c43488a305e224d2005c00b0a5e13344f281f8803f218446a892711fe07c444e400b857e235c43189010016227a00ec07900370ad4031401189e201840088a4a8033006c04c801d056a005400c401d842a05ac15a801510d2055c46e401b80f2006c40a88c1147e130c2988637055e24ca00dc2b5002a0abc00d801d0fea06fc457401d805213bc4da87f88037205c02680248033210c27688c2802f095c549400d80f20032007c0130f89001e42681311085001652385330a5612f429889b30a5e0cfc00382d5016605344e98303000a0e2c18583a0801b21dc00a887480170c1c02e839d0016133c26e829d001e26ea005c037034601d2004c47b07ae00aa001c07b002e002c03f8009001a007400980190006202a00cc03100120aa404a80190232043c00d400d801601fc0048045069e0074009802110161f6c00f881707be068407a84550ff2200c25887e7001a016a00fc07f0012005400f83d8804300740058009008a0d3c01083df01ea115408d84b1155a213442b883901b603044f040218552002400a83d9003a004c055401d80fe203442f805510be01fc4068009002a02341ec4019851e05ec0188095023202d4087801d071a01fc18c8019032e0eb418d401b81ea006c1f0401d953a0b9418b401b88ba) (q (ReplayFast.packedGroup 2 0xa84157800315610026013807d0011004600f800d855e00060008018801700043ed400980021e52003c00110c5001642e80018012170c00380050002020440b4009800a000400587d0800f000400b8005800a0a8c00a4005801a0204012800d01020ab40038029000a00bc0048037003a09bc04e8010801f) (ReplayFast.packedGroup 1 0x800300210006001802d001e0aac000400380fa00060018001000e0a7c00280830f020022001c2af0006002c040800c8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14667 : (runProg 6 (evenMask 217) (s14667,get4 s14667 0) p14667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6967 u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1423 91),(R u121 Z2974 121),Z5122⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z7149,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1765,Z3268,(R Z5443 u22 22)⟩,⟨⟨(R Z747 u16 16),(R (R Z7692 u34 34) u98 98),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u44 (R Z2244 u36 36) 44),Z3551,Z5737⟩,⟨(R Z1038 u88 88),Z2646,Z3881,(R (R Z6558 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z7007,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1500,(R u44 Z3069 44),(R Z5155 u36 36)⟩,⟨⟨(R u27 Z529 27),(R (R Z7359 u34 34) u98 98),(R u27 Z529 27),(R u27 Z529 27)⟩,(R u103 (R u101 Z1986 101) 103),Z3303,(R (R Z5490 u22 22) u56 56)⟩,⟨⟨(R u1 Z836 1),(R (R Z7745 u34 34) u98 98),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2388,Z3620,(R Z5774 u36 36)⟩,⟨(R u24 Z1158 24),(R (R Z2774 u38 38) u56 56),(R (R Z4956 u22 22) u36 36),Z6765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7084,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1535,Z3173,Z5190⟩,⟨⟨Z643,(R (R Z7528 u34 34) u98 98),Z643,Z643⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3372,Z5601⟩,⟨⟨Z924,(R (R Z7767 u34 34) u98 98),Z924,Z924⟩,(R u44 Z2447 44),Z3749,Z5820⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z2830 u39 39) u56 56),Z5026,(R (R Z6829 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z7131 u34 34) u98 98),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1584 91),Z3206,(R Z5376 u36 36)⟩,⟨⟨(R u10 Z689 10),(R Z7597 u85 85),(R u10 Z689 10),(R u10 Z689 10)⟩,Z2170,Z3460,Z5691⟩,⟨⟨(R u91 Z977 91),Z7808,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2563,Z3817,(R (R Z5990 u34 34) u98 98)⟩,⟨(R u91 Z1381 91),(R Z2909 u88 88),(R Z5084 u56 56),Z6896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6988,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1428 91),(R u121 Z2978 121),Z5131⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z7310 u34 34) u98 98),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u103 Z1808 103),Z3276,(R (R Z5460 u22 22) u56 56)⟩,⟨⟨(R u80 Z810 80),(R (R Z7696 u34 34) u98 98),(R u80 Z810 80),(R u80 Z810 80)⟩,(R u37 Z2291 37),Z3568,(R Z5749 u56 56)⟩,⟨(R Z1065 u22 22),Z2656,Z4263,Z6713⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7012,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1506,(R Z3101 u108 108),Z5173⟩,⟨⟨(R u91 Z554 91),Z7371,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u103 (R u101 Z1996 101) 103),Z3315,(R Z5506 u22 22)⟩,⟨⟨(R u65 Z866 65),(R (R Z7755 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2401,Z3651,(R (R Z5779 u36 36) u56 56)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2790,Z4989,Z6774⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7090,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1544,Z3181,Z5244⟩,⟨⟨(R Z665 u69 69),Z7541,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u72 Z2057 72),Z3378,(R Z5634 u56 56)⟩,⟨⟨Z929,Z7772,Z929,Z929⟩,(R u80 Z2470 80),Z3763,(R Z5848 u56 56)⟩,⟨(R u10 Z1324 10),Z2839,(R Z5038 u56 56),(R (R Z6842 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z7135 u34 34) u98 98),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u91 Z1592 91),Z3234,(R Z5381 u36 36)⟩,⟨⟨(R u80 Z700 80),(R Z7604 u85 85),(R u80 Z700 80),(R u80 Z700 80)⟩,(R Z2221 u108 108),Z3489,(R Z5711 u36 36)⟩,⟨⟨(R u24 Z1000 24),Z7836,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2580,Z3824,Z6070⟩,⟨(R u91 Z1389 91),(R u121 Z2932 121),(R Z5090 u22 22),Z6923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6996 u34 34) u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1447,(R u57 (R u27 Z3003 27) 57),Z5141⟩,⟨⟨(R Z455 u74 74),(R (R Z7343 u34 34) u98 98),(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1865 u98 98) u108 108),(R Z3288 u56 56),(R (R Z5464 u22 22) u36 36)⟩,⟨⟨(R u80 Z816 80),(R (R Z7736 u34 34) u98 98),(R u80 Z816 80),(R u80 Z816 80)⟩,(R Z2353 u38 38),Z3579,(R Z5761 u36 36)⟩,⟨Z1139,Z2677,(R Z4911 u36 36),(R Z6735 u85 85)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7027,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1513,(R u57 Z3106 57),Z5177⟩,⟨⟨(R u10 Z579 10),(R Z7492 u85 85),(R u10 Z579 10),(R u10 Z579 10)⟩,(R u103 (R u101 Z2000 101) 103),Z3321,(R Z5550 u36 36)⟩,⟨⟨(R Z906 u22 22),(R (R Z7759 u34 34) u98 98),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u103 Z2425 103),Z3690,(R (R Z5784 u36 36) u56 56)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z2800 u102 102) u117 117),Z5000,Z6797⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z7099 u85 85),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1552,Z3195,(R Z5276 u36 36)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z7588 u34 34) u85 85) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R (R Z2112 u97 97) u109 109),Z3385,Z5650⟩,⟨⟨Z933,Z7785,Z933,Z933⟩,(R Z2482 u108 108),Z3784,Z5852⟩,⟨Z1355,(R Z2854 u117 117),(R Z5063 u36 36),(R (R Z6846 u34 34) u98 98)⟩⟩,⟨⟨⟨Z300,Z7140,Z300,Z300⟩,(R Z1629 u16 16),Z3258,(R Z5404 u56 56)⟩,⟨⟨(R u80 Z711 80),(R Z7609 u85 85),(R u80 Z711 80),(R u80 Z711 80)⟩,(R u44 Z2227 44),Z3519,(R Z5715 u36 36)⟩,⟨Z1005,(R Z2593 u98 98),Z3858,Z6372⟩,⟨Z1394,(R u121 Z2942 121),(R (R Z5098 u22 22) u56 56),Z6928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7000 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1476,(R u121 (R u91 Z3038 91) 121),Z5147⟩,⟨⟨(R u10 Z475 10),(R (R Z7353 u34 34) u98 98),(R u10 Z475 10),(R u10 Z475 10)⟩,(R (R Z1870 u98 98) u108 108),Z3294,(R (R Z5468 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z7740 u34 34) u98 98),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,(R Z2378 u109 109),Z3613,(R (R Z5770 u36 36) u56 56)⟩,⟨(R u24 Z1151 24),(R u37 Z2703 37),Z4925,Z6743⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7058 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1530,(R u121 Z3138 121),Z5184⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z7523 u34 34) u98 98),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3351,(R Z5581 u56 56)⟩,⟨⟨Z916,(R (R Z7763 u34 34) u98 98),Z916,Z916⟩,(R u44 Z2440 44),Z3727,Z5789⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z2804 u102 102) u117 117),(R Z5018 u36 36),(R Z6807 u85 85)⟩⟩,⟨⟨⟨Z191,Z7119,Z191,Z191⟩,(R u27 Z1565 27),Z3200,Z5333⟩,⟨⟨(R u10 Z678 10),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u10 Z678 10),(R u10 Z678 10)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3420,(R Z5671 u36 36)⟩,⟨⟨(R u27 Z945 27),Z7793,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u121 Z2516 121),Z3792,(R Z5869 u56 56)⟩,⟨(R u27 Z1377 27),Z2891,Z5072,Z6871⟩⟩,⟨⟨⟨(R u80 (R u72 Z381 72) 80),Z7144,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u80 Z1648 80),Z3263,(R Z5432 u22 22)⟩,⟨⟨(R Z722 u74 74),(R Z7626 u85 85),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u44 Z2235 44),Z3545,Z5733⟩,⟨Z1029,Z2621,Z3866,(R (R Z6538 u34 34) u98 98)⟩,⟨(R u27 Z1403 27),(R u57 Z2950 57),Z5115,(R (R (R Z6961 u34 34) u85 85) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6982 u34 34) u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1424 91),(R u121 Z2975 121),Z5124⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z7150,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,(R (R Z1787 u36 36) u39 39),Z3270,(R (R Z5444 u22 22) u36 36)⟩,⟨⟨(R u80 Z751 80),(R (R Z7693 u34 34) u98 98),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u44 (R Z2249 u36 36) 44),Z3563,(R Z5739 u56 56)⟩,⟨(R Z1040 u88 88),Z2647,Z3883,(R (R Z6568 u34 34) u98 98)⟩⟩,⟨⟨⟨Z35,Z7008,Z35,Z35⟩,Z1501,Z3074,(R Z5156 u36 36)⟩,⟨⟨(R u27 Z531 27),(R (R Z7360 u34 34) u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u103 (R u101 Z1987 101) 103),Z3304,(R Z5492 u22 22)⟩,⟨⟨(R u1 Z842 1),(R (R Z7746 u34 34) u98 98),(R u1 Z842 1),(R u1 Z842 1)⟩,Z2389,Z3642,(R (R Z5775 u36 36) u56 56)⟩,⟨Z1164,(R (R (R Z2776 u22 22) u38 38) u56 56),Z4979,(R Z6766 u85 85)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7085 u34 34) u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1537,Z3174,Z5191⟩,⟨⟨Z644,(R (R Z7529 u34 34) u98 98),Z644,Z644⟩,(R u103 (R u72 Z2044 72) 103),Z3373,(R Z5604 u56 56)⟩,⟨⟨Z925,(R (R Z7768 u34 34) u98 98),Z925,Z925⟩,Z2449,Z3750,(R Z5843 u56 56)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z2831 u39 39) u56 56),Z5029,Z6835⟩⟩,⟨⟨⟨Z247,(R (R Z7132 u34 34) u98 98),Z247,Z247⟩,(R u91 Z1586 91),Z3207,(R Z5377 u36 36)⟩,⟨⟨(R u10 Z690 10),(R Z7599 u85 85),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u44 Z2175 44),Z3463,Z5699⟩,⟨⟨(R u91 Z982 91),Z7811,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2565 u34 34),Z3818,(R (R Z6061 u34 34) u98 98)⟩,⟨(R u91 Z1384 91),(R Z2910 u88 88),Z5085,Z6897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6992 u34 34) u98 98),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1429 91),(R u121 Z2979 121),Z5135⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1811,Z3277,(R Z5461 u22 22)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z7701,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,Z2339,Z3572,(R Z5754 u36 36)⟩,⟨(R Z1066 u22 22),Z2662,(R (R Z4355 u22 22) u56 56),(R (R Z6721 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z7015,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1507,(R Z3102 u108 108),(R Z5174 u56 56)⟩,⟨⟨(R u91 Z557 91),Z7373,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u103 (R u101 Z1997 101) 103),Z3316,(R Z5507 u22 22)⟩,⟨⟨Z883,(R (R Z7756 u34 34) u98 98),Z883,Z883⟩,(R Z2403 u39 39),Z3661,(R Z5780 u36 36)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2792,Z4995,Z6776⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z7096 u85 85),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1545,Z3186,(R Z5248 u36 36)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7559,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u121 Z2093 121),Z3380,Z5636⟩,⟨⟨Z930,Z7773,Z930,Z930⟩,(R u80 Z2471 80),Z3776,(R Z5849 u56 56)⟩,⟨Z1329,(R u103 Z2840 103),Z5039,(R (R Z6843 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z7136 u34 34) u98 98),(R u72 Z284 72),(R u72 Z284 72)⟩,(R u91 Z1598 91),Z3245,Z5398⟩,⟨⟨(R u80 Z701 80),(R Z7606 u85 85),(R u80 Z701 80),(R u80 Z701 80)⟩,Z2222,Z3491,(R Z5712 u36 36)⟩,⟨(R u24 Z1001 24),Z2585,Z3825,(R (R Z6130 u34 34) u98 98)⟩,⟨(R u91 Z1390 91),(R u121 Z2933 121),(R Z5091 u22 22),Z6924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6997 u34 34) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1455,(R u57 (R u27 Z3012 27) 57),(R Z5144 u56 56)⟩,⟨⟨(R u10 Z462 10),Z7347,(R u10 Z462 10),(R u10 Z462 10)⟩,(R (R Z1866 u98 98) u108 108),(R Z3290 u56 56),(R (R Z5465 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z7737 u34 34) u98 98),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,Z2367,Z3589,(R (R Z5764 u36 36) u56 56)⟩,⟨Z1140,Z2680,Z4913,Z6737⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7029,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1516,(R u57 Z3112 57),Z5178⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z7496 u85 85),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R u103 Z2009 103),Z3326,Z5552⟩,⟨⟨(R Z908 u22 22),(R (R Z7760 u34 34) u98 98),(R Z908 u22 22),(R Z908 u22 22)⟩,Z2435,Z3691,(R (R Z5785 u36 36) u56 56)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z2801 u117 117),(R Z5008 u56 56),Z6798⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z7101 u85 85),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u27 Z1554 27),Z3196,Z5285⟩,⟨⟨Z671,(R (R (R Z7589 u34 34) u85 85) u98 98),Z671,Z671⟩,Z2117,Z3386,Z5656⟩,⟨⟨Z934,Z7786,Z934,Z934⟩,(R u57 Z2490 57),Z3786,(R Z5853 u56 56)⟩,⟨(R Z1356 u74 74),Z2886,Z5065,(R (R Z6847 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z7141,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u80 Z1635 80),Z3259,(R Z5408 u56 56)⟩,⟨⟨(R u80 Z712 80),(R Z7610 u85 85),(R u80 Z712 80),(R u80 Z712 80)⟩,(R u44 Z2229 44),Z3521,(R Z5716 u36 36)⟩,⟨(R u24 Z1008 24),Z2594,Z3859,(R (R (R Z6410 u34 34) u85 85) u98 98)⟩,⟨(R u27 Z1398 27),(R u121 Z2945 121),(R Z5101 u22 22),Z6931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1494 u85 85),(R u121 (R u91 Z3040 91) 121),(R Z5148 u36 36)⟩,⟨⟨(R u10 Z478 10),(R (R Z7354 u34 34) u98 98),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u37 Z1885 37),Z3297,(R (R (R Z5469 u22 22) u36 36) u56 56)⟩,⟨⟨(R u80 Z822 80),(R (R Z7742 u34 34) u98 98),(R u80 Z822 80),(R u80 Z822 80)⟩,(R (R Z2379 u102 102) u109 109),Z3614,(R Z5771 u36 36)⟩,⟨(R u24 Z1152 24),(R u37 Z2710 37),Z4930,Z6745⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7059,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1531,(R u121 Z3144 121),Z5185⟩,⟨⟨Z618,(R (R Z7525 u34 34) u98 98),Z618,Z618⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z3352,(R Z5582 u56 56)⟩,⟨⟨Z920,(R (R Z7764 u34 34) u98 98),Z920,Z920⟩,(R u44 Z2441 44),Z3729,Z5793⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2806,(R Z5020 u36 36),(R (R (R Z6808 u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7124,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1570 27),Z3201,Z5347⟩,⟨⟨Z679,(R (R (R Z7594 u34 34) u85 85) u98 98),Z679,Z679⟩,(R (R Z2166 u74 74) u108 108),Z3441,Z5688⟩,⟨⟨(R u27 Z954 27),Z7803,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2529 121),Z3810,(R Z5870 u56 56)⟩,⟨(R u91 Z1378 91),Z2896,Z5076,(R (R Z6891 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u80 (R u72 Z384 72) 80),Z7146,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u80 Z1651 80),Z3264,(R (R Z5433 u22 22) u36 36)⟩,⟨⟨Z724,(R (R Z7688 u34 34) u98 98),Z724,Z724⟩,(R u44 Z2236 44),Z3546,(R Z5734 u56 56)⟩,⟨Z1031,Z2641,Z3868,(R (R Z6539 u34 34) u98 98)⟩,⟨(R u27 Z1404 27),(R u57 Z2951 57),Z5116,(R Z6962 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6983,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1425 91),(R u121 Z2976 121),Z5125⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z7158,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R (R Z1788 u36 36) u39 39),Z3271,(R (R Z5454 u22 22) u36 36)⟩,⟨⟨(R u80 Z752 80),(R (R Z7694 u34 34) u98 98),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u37 Z2278 37),Z3564,(R Z5747 u56 56)⟩,⟨(R Z1041 u88 88),Z2649,Z3890,Z6570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7010,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1503,(R Z3099 u108 108),Z5165⟩,⟨⟨(R u91 Z541 91),(R (R Z7361 u34 34) u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u103 (R u101 Z1988 101) 103),Z3306,(R (R Z5503 u22 22) u56 56)⟩,⟨⟨Z852,(R (R Z7747 u34 34) u98 98),Z852,Z852⟩,Z2392,Z3645,(R Z5776 u36 36)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z4981 u36 36),Z6768⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1539,Z3175,Z5192⟩,⟨⟨Z647,(R (R Z7530 u34 34) u98 98),Z647,Z647⟩,(R u103 Z2045 103),Z3375,(R Z5610 u36 36)⟩,⟨⟨Z927,Z7770,Z927,Z927⟩,(R u44 Z2452 44),Z3754,Z5844⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2837,Z5033,(R (R Z6839 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z7133 u34 34) u98 98),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,(R u91 Z1590 91),Z3211,(R (R Z5378 u36 36) u56 56)⟩,⟨⟨Z691,(R Z7600 u85 85),Z691,Z691⟩,(R Z2219 u108 108),Z3465,(R Z5702 u56 56)⟩,⟨⟨Z985,Z7815,Z985,Z985⟩,Z2571,Z3820,(R (R Z6062 u34 34) u98 98)⟩,⟨(R u91 Z1387 91),(R Z2911 u88 88),(R Z5088 u22 22),Z6921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6993 u34 34) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1430 91),(R u121 Z2981 121),Z5136⟩,⟨⟨(R u65 Z447 65),(R Z7323 u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1815 u97 97),Z3280,(R Z5462 u22 22)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z7733 u34 34) u98 98),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,Z2348,Z3575,(R (R Z5757 u36 36) u56 56)⟩,⟨(R Z1067 u22 22),Z2674,(R Z4659 u56 56),Z6723⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7022,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1510,(R Z3103 u108 108),Z5175⟩,⟨⟨(R u91 Z558 91),Z7383,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u103 (R u101 Z1998 101) 103),Z3317,(R Z5508 u22 22)⟩,⟨⟨Z898,(R (R Z7757 u34 34) u98 98),Z898,Z898⟩,(R Z2404 u39 39),Z3663,(R Z5782 u36 36)⟩,⟨(R Z1199 u88 88),Z2794,Z4997,Z6777⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z7097 u34 34) u85 85) u98 98),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1549,Z3192,Z5251⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7578 u34 34) u85 85) u98 98),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u121 Z2100 121),Z3382,Z5644⟩,⟨⟨Z931,Z7775,Z931,Z931⟩,(R u80 Z2476 80),Z3780,Z5850⟩,⟨Z1344,Z2841,Z5049,(R (R Z6844 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z7137,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1606,Z3246,Z5401⟩,⟨⟨Z706,(R Z7607 u85 85),Z706,Z706⟩,(R u44 Z2224 44),Z3496,(R (R Z5713 u36 36) u56 56)⟩,⟨(R u24 Z1002 24),Z2589,Z3830,(R (R Z6362 u34 34) u98 98)⟩,⟨(R u91 Z1392 91),(R u121 Z2939 121),(R (R Z5092 u22 22) u36 36),Z6926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6998 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1469,(R u57 (R u27 Z3014 27) 57),Z5145⟩,⟨⟨(R u10 Z471 10),Z7349,(R u10 Z471 10),(R u10 Z471 10)⟩,(R Z1867 u98 98),Z3291,(R (R Z5466 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z7738 u34 34) u98 98),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,Z2371,Z3593,(R Z5765 u36 36)⟩,⟨Z1141,Z2695,Z4914,(R (R Z6738 u34 34) u98 98)⟩⟩,⟨⟨⟨Z88,Z7054,Z88,Z88⟩,Z1519,(R u57 Z3117 57),Z5180⟩,⟨⟨(R u80 Z596 80),(R Z7499 u85 85),(R u80 Z596 80),(R u80 Z596 80)⟩,Z2011,Z3339,Z5567⟩,⟨⟨Z910,(R (R Z7761 u34 34) u98 98),Z910,Z910⟩,(R u44 Z2436 44),Z3694,(R Z5787 u36 36)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z2802 u102 102) u117 117),(R Z5013 u36 36),Z6801⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z7102 u85 85),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u27 Z1559 27),Z3198,Z5293⟩,⟨⟨(R u10 Z676 10),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u44 (R u10 Z2130 10) 44),Z3388,(R Z5659 u56 56)⟩,⟨⟨Z935,Z7787,Z935,Z935⟩,(R u57 Z2499 57),Z3787,(R Z5857 u56 56)⟩,⟨(R Z1357 u74 74),Z2887,Z5066,Z6858⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z7142,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u80 Z1642 80),Z3260,(R Z5412 u56 56)⟩,⟨⟨(R u80 Z713 80),(R Z7611 u85 85),(R u80 Z713 80),(R u80 Z713 80)⟩,(R u44 Z2230 44),Z3524,(R Z5721 u56 56)⟩,⟨Z1018,Z2616,Z3861,(R (R Z6536 u34 34) u98 98)⟩,⟨(R u27 Z1399 27),(R u57 Z2947 57),Z5103,(R (R Z6949 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1495 u85 85),(R u121 (R u91 Z3041 91) 121),(R (R Z5153 u36 36) u56 56)⟩,⟨⟨(R u10 Z481 10),(R (R Z7356 u34 34) u98 98),(R u10 Z481 10),(R u10 Z481 10)⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3299,(R (R Z5470 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z7743 u34 34) u98 98),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R (R Z2380 u102 102) u109 109),Z3616,(R Z5772 u36 36)⟩,⟨(R u24 Z1154 24),(R u37 Z2716 37),Z4934,Z6746⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7060,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1533,Z3158,(R Z5187 u56 56)⟩,⟨⟨Z621,(R (R Z7526 u34 34) u98 98),Z621,Z621⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3353,Z5591⟩,⟨⟨Z921,(R (R Z7765 u34 34) u98 98),Z921,Z921⟩,Z2443,Z3743,(R Z5798 u56 56)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z2827 u39 39) u56 56),Z5021,(R Z6813 u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7128 u34 34) u98 98),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u27 Z1572 27),Z3204,Z5366⟩,⟨⟨Z681,(R (R (R Z7595 u34 34) u85 85) u98 98),Z681,Z681⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3443,(R Z5689 u56 56)⟩,⟨⟨(R u91 Z967 91),Z7805,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2537 u97 97) u117 117),Z3811,(R Z5871 u56 56)⟩,⟨(R u91 Z1379 91),Z2902,Z5082,Z6892⟩⟩,⟨⟨⟨(R u80 (R u72 Z388 72) 80),Z7147,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R Z1654 u88 88),Z3265,(R Z5436 u22 22)⟩,⟨⟨Z739,(R (R Z7689 u34 34) u98 98),Z739,Z739⟩,(R u44 Z2239 44),Z3548,Z5735⟩,⟨Z1035,Z2642,Z3873,(R (R Z6549 u34 34) u98 98)⟩,⟨(R u91 Z1421 91),(R u57 Z2955 57),(R Z5117 u36 36),(R Z6963 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6986,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1427 91),(R u121 Z2977 121),Z5127⟩,⟨⟨Z406,Z7160,Z406,Z406⟩,(R u103 Z1797 103),Z3274,(R Z5457 u22 22)⟩,⟨⟨(R u80 Z753 80),(R (R Z7695 u34 34) u98 98),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u37 Z2285 37),Z3566,(R Z5748 u56 56)⟩,⟨(R Z1063 u22 22),Z2651,Z3891,Z6588⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z7011,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1504,Z3100,Z5171⟩,⟨⟨(R u91 Z548 91),Z7366,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u103 (R u101 Z1995 101) 103),Z3314,(R (R Z5505 u22 22) u56 56)⟩,⟨⟨(R u65 Z859 65),(R (R Z7754 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2398,Z3647,(R Z5778 u36 36)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R (R Z2779 u22 22) u38 38) u56 56),Z4986,Z6773⟩⟩,⟨⟨⟨Z141,Z7087,Z141,Z141⟩,Z1543,Z3178,Z5242⟩,⟨⟨Z650,Z7537,Z650,Z650⟩,(R u103 (R u72 Z2047 72) 103),Z3376,(R Z5616 u36 36)⟩,⟨⟨Z928,Z7771,Z928,Z928⟩,(R u80 Z2465 80),Z3756,(R Z5847 u56 56)⟩,⟨Z1307,(R u103 Z2838 103),Z5037,(R (R Z6840 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z7134 u34 34) u98 98),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,(R u91 Z1591 91),Z3219,(R Z5379 u36 36)⟩,⟨⟨(R u80 Z699 80),(R Z7601 u85 85),(R u80 Z699 80),(R u80 Z699 80)⟩,(R Z2220 u108 108),Z3483,(R Z5710 u36 36)⟩,⟨⟨Z989,Z7833,Z989,Z989⟩,Z2574,Z3823,(R (R Z6063 u34 34) u98 98)⟩,⟨(R u91 Z1388 91),(R u121 Z2931 121),(R Z5089 u22 22),(R (R Z6922 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6995 u34 34) u98 98),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1446,(R u121 Z2982 121),(R Z5138 u36 36)⟩,⟨⟨(R u65 Z450 65),(R Z7324 u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1854,Z3283,(R Z5463 u22 22)⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z7735 u34 34) u98 98),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R Z2351 u38 38),Z3577,(R Z5760 u36 36)⟩,⟨Z1138,Z2675,Z4909,Z6732⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z7026,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1512,Z3105,Z5176⟩,⟨⟨Z565,(R (R (R Z7491 u34 34) u85 85) u98 98),Z565,Z565⟩,(R u103 (R u101 Z1999 101) 103),Z3319,Z5516⟩,⟨⟨(R Z904 u22 22),(R (R Z7758 u34 34) u98 98),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2415,Z3689,(R (R Z5783 u36 36) u56 56)⟩,⟨(R u24 Z1206 24),Z2797,Z4999,Z6778⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z7098 u85 85),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1550,Z3193,Z5255⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z7579 u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u121 Z2106 121),Z3384,(R Z5647 u56 56)⟩,⟨⟨Z932,Z7783,Z932,Z932⟩,(R u80 Z2477 80),Z3783,Z5851⟩,⟨(R Z1354 u74 74),(R u103 Z2849 103),(R Z5058 u22 22),(R (R Z6845 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7139,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u24 Z1621 24),Z3251,Z5402⟩,⟨⟨Z707,(R Z7608 u85 85),Z707,Z707⟩,(R u44 Z2226 44),Z3517,(R Z5714 u36 36)⟩,⟨Z1003,(R Z2590 u98 98),Z3854,Z6370⟩,⟨(R u91 Z1393 91),(R u121 Z2940 121),(R Z5095 u22 22),Z6927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6999 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1470,(R u121 (R u91 Z3029 91) 121),Z5146⟩,⟨⟨(R u10 Z472 10),Z7351,(R u10 Z472 10),(R u10 Z472 10)⟩,(R (R Z1868 u98 98) u108 108),Z3293,(R (R Z5467 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z7739 u34 34) u98 98),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R (R Z2377 u102 102) u109 109),Z3595,(R Z5767 u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),Z2699,Z4918,Z6740⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7057,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1527,(R u121 Z3132 121),(R Z5183 u56 56)⟩,⟨⟨(R u80 Z608 80),(R (R Z7522 u34 34) u98 98),(R u80 Z608 80),(R u80 Z608 80)⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3341,(R Z5568 u56 56)⟩,⟨⟨Z913,(R (R Z7762 u34 34) u98 98),Z913,Z913⟩,Z2437,Z3696,(R Z5788 u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z2803 u102 102) u117 117),(R Z5014 u36 36),Z6804⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z7118 u34 34) u98 98),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u27 Z1560 27),Z3199,Z5295⟩,⟨⟨(R u10 Z677 10),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u10 Z677 10),(R u10 Z677 10)⟩,(R (R Z2164 u98 98) u108 108),Z3390,(R (R Z5668 u36 36) u56 56)⟩,⟨⟨(R u27 Z941 27),Z7790,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u57 Z2503 57),Z3789,(R Z5863 u56 56)⟩,⟨(R Z1358 u74 74),Z2890,Z5070,Z6859⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z7143,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u80 Z1644 80),Z3262,(R Z5431 u22 22)⟩,⟨⟨Z717,(R Z7620 u85 85),Z717,Z717⟩,(R u44 Z2233 44),Z3525,Z5732⟩,⟨Z1025,Z2618,Z3864,(R (R Z6537 u34 34) u98 98)⟩,⟨(R u27 Z1401 27),(R u57 Z2948 57),(R Z5111 u56 56),Z6951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1498 u85 85),Z3052,(R Z5154 u36 36)⟩,⟨⟨(R u27 Z518 27),(R (R Z7357 u34 34) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u103 (R u101 Z1985 101) 103),Z3302,(R (R Z5472 u22 22) u36 36)⟩,⟨⟨(R u80 Z826 80),(R (R Z7744 u34 34) u98 98),(R u80 Z826 80),(R u80 Z826 80)⟩,Z2382,Z3619,(R Z5773 u36 36)⟩,⟨(R u24 Z1156 24),Z2753,Z4935,Z6747⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7082 u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1534,Z3172,(R Z5188 u56 56)⟩,⟨⟨Z640,(R (R Z7527 u34 34) u98 98),Z640,Z640⟩,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),Z3359,Z5595⟩,⟨⟨Z922,(R (R Z7766 u34 34) u98 98),Z922,Z922⟩,(R u44 Z2446 44),Z3746,Z5799⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z2829 u39 39) u56 56),Z5022,(R Z6816 u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7129 u34 34) u98 98),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1580 91),Z3205,(R Z5369 u56 56)⟩,⟨⟨(R u10 Z688 10),(R (R (R Z7596 u34 34) u85 85) u98 98),(R u10 Z688 10),(R u10 Z688 10)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3447,Z5690⟩,⟨⟨(R u91 Z971 91),Z7807,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2554,Z3816,(R (R Z5989 u34 34) u98 98)⟩,⟨(R u91 Z1380 91),(R Z2908 u88 88),Z5083,Z6893⟩⟩,⟨⟨⟨(R u80 (R u72 Z390 72) 80),Z7148,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R u37 (R u1 Z1672 1) 37),Z3267,(R Z5441 u22 22)⟩,⟨⟨(R Z745 u16 16),(R (R Z7691 u34 34) u98 98),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u44 Z2242 44),Z3550,Z5736⟩,⟨(R Z1037 u88 88),Z2644,Z3875,(R (R Z6553 u34 34) u98 98)⟩,⟨(R u91 Z1422 91),(R u121 Z2973 121),Z5120,(R Z6966 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14667 ok14667)
