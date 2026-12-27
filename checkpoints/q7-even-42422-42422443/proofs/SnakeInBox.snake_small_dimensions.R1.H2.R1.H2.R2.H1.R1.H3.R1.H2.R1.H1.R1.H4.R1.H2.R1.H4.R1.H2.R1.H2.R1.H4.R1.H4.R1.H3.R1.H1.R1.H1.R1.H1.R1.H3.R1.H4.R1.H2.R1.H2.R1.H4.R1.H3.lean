import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s25419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008893187278503966) (lf 57349) (lf 57349)) (node (lf 12685025453) (lf 120952453726259) (lf 12685025453) (lf 12685025453)) (node (lf 2007253) (lf 1044943972181082182) (lf 2007253) (lf 2007253)) (lf 2056315)) (node (node (lf 148439304486918) (lf 1135009370343440442) (lf 148439304486918) (lf 148439304486918)) (node (lf 16443220149) (lf 7305703361494888349704) (lf 16443220149) (lf 16443220149)) (lf 105785658223678075989245982) (lf 8658083965)) (node (node (lf 51129237069837) (lf 1117002670294368300) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399665325) (lf 8560136003903971360780) (lf 103916399665325) (lf 103916399665325)) (lf 9076870067985174806694) (lf 3424553)) (node (node (lf 12148088995) (lf 98416626106394) (lf 12148088995) (lf 12148088995)) (node (lf 98531217821735768159698950) (lf 846773492338098224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449944145) (lf 3178861))) (node (node (node (lf 1335443) (lf 1116994971498381370) (lf 1335443) (lf 1335443)) (node (lf 909359) (lf 130849266335795) (lf 909359) (lf 909359)) (node (lf 8120885273) (lf 8781713137456840015942) (lf 8120885273) (lf 8120885273)) (lf 70926889492573)) (node (node (lf 10537345171) (lf 1144050654458658936) (lf 10537345171) (lf 10537345171)) (node (lf 2023575) (lf 8117459179931387346952) (lf 2023575) (lf 2023575)) (lf 70925010329681) (lf 8657838145)) (node (node (lf 14832345229) (lf 9298276011418640646208) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 1152998479011381260) (lf 4362592315) (lf 4362592315)) (lf 9150634525732254580904) (lf 3359035)) (node (node (lf 15503532199) (lf 98418102501424) (lf 15503532199) (lf 15503532199)) (node (lf 876611) (lf 1044931877553176624) (lf 876611) (lf 876611)) (lf 1007733) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 1144039659006836836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288703017) (lf 1071978764487606323) (lf 3288703017) (lf 3288703017)) (node (lf 14967070931) (lf 1153052355081388112) (lf 14967070931) (lf 14967070931)) (lf 141304224653501)) (node (node (lf 14429659287) (lf 8264979100320919928860) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 9445723832432693313544) (lf 1531963) (lf 1531963)) (lf 1603340847951945826) (lf 3227907)) (node (node (lf 122608365592731) (lf 846775145363636232) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 6936768489915630878746) (lf 17114325151) (lf 17114325151)) (lf 8389501029) (lf 3342663)) (node (node (lf 12416589993) (lf 1153018270220443696) (lf 12416589993) (lf 12416589993)) (node (lf 1679501) (lf 8781713125362212110384) (lf 1679501) (lf 1679501)) (lf 8389599349) (lf 116557897359444))) (node (node (node (lf 1269899) (lf 1116985076229275688) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 8117197971152999383048) (lf 1466419) (lf 1466419)) (node (lf 9298167940976811344076) (lf 9445804950002544263272) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 115457138711704186634616894)) (node (node (lf 32437673631771) (lf 8264925063722461151272) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 8707556834106585333772) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 3244303)) (node (node (lf 15100780689) (lf 135799081926668) (lf 15100780689) (lf 15100780689)) (node (lf 17248559289) (lf 8560181047596826542106) (lf 17248559289) (lf 17248559289)) (lf 8523735143) (lf 3244381)) (node (node (lf 7181131823) (lf 1062952873400696883) (lf 7181131823) (lf 7181131823)) (node (lf 16040714439) (lf 8191345264005464424508) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 837755301926486044)))) (node (node (node (node (lf 155655) (lf 1144001176099864606) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 122052099571763) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839052823) (lf 8191345269503022563398) (lf 5839052823) (lf 5839052823)) (lf 17114833147)) (node (node (lf 9731940489) (lf 1135012668878323776) (lf 9731940489) (lf 9731940489)) (node (lf 1515699) (lf 8707655911099364409352) (lf 1515699) (lf 1515699)) (lf 140202699579551) (lf 70927023808577)) (node (node (lf 10537361549) (lf 7084387492795500675124) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 891789697402585100) (lf 139100906021037) (lf 139100906021037)) (lf 8121032807) (lf 3309867)) (node (node (lf 15369412777) (lf 1062947928685772826) (lf 15369412777) (lf 15369412777)) (node (lf 1035941177416278150) (lf 8707709976285125509168) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449747505) (lf 3482023))) (node (node (node (lf 73735) (lf 1116998270033264704) (lf 73735) (lf 73735)) (node (lf 104465417232550) (lf 140754065293392) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120967193) (lf 1062970465587003472) (lf 8120967193) (lf 8120967193)) (lf 114852675792889672658419772)) (node (node (lf 12147990681) (lf 8265096191712208519192) (lf 12147990681) (lf 12147990681)) (node (lf 4362543129) (lf 8781541966586139164680) (lf 4362543129) (lf 4362543129)) (lf 8657838161) (lf 141304358969569)) (node (node (lf 14832607389) (lf 8265105231896812109908) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 8781641047976964751372) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3178813)) (node (node (lf 1384489) (lf 1112510066051481648) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 8191345257408394657840) (lf 1794253) (lf 1794253)) (lf 2056437) (lf 85771235647516))) (node (node (node (lf 1188972293469052932) (lf 1008889889079164952) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318524526737) (lf 1071984266676387944) (lf 97318524526737) (lf 97318524526737)) (node (lf 16846119067) (lf 9445732885811436437596) (lf 16846119067) (lf 16846119067)) (lf 139104664395965)) (node (node (lf 1253401) (lf 8486466129995403804700) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8707908112678497615880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638241507) (lf 3178761)) (node (node (lf 12953313437) (lf 135798813491208) (lf 12953313437) (lf 12953313437)) (node (lf 11806208975238779568176) (lf 8191147086930162090010) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104127639725) (lf 3260747)) (node (node (lf 15637881001) (lf 891816092325429308) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 8117459208518689669180) (lf 1695823) (lf 1695823)) (lf 16980582645) (lf 125353990062147))) (node (node (node (lf 147336437276676) (lf 109962706681900) (lf 147336437276676) (lf 147336437276676)) (node (lf 417811) (lf 8781280757807751200776) (lf 417811) (lf 417811)) (lf 9298154428528259072156) (lf 141304358985951)) (node (node (lf 10404224882845128286226) (lf 9298167911833444024360) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860077) (lf 7305703363693911605260) (lf 68723570860077) (lf 68723570860077)) (lf 61029942616135) (lf 3358995)) (node (node (lf 15101075609) (lf 1044933529236733964) (lf 15101075609) (lf 15101075609)) (node (lf 680003) (lf 1044919782925271066) (lf 680003) (lf 680003)) (lf 69826438324271) (lf 3162463)) (node (node (lf 1342130966965354530) (lf 1112519962461585468) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6107619411) (lf 9445723861019995635772) (lf 6107619411) (lf 6107619411)) (lf 2023655) (lf 1026906486276390940)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 127550328799283) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553951382) (lf 9445723866517553774662) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816747)) (node (node (lf 96766755176584) (lf 126457260146790) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023609) (lf 846751502105542664) (lf 2023609) (lf 2023609)) (lf 9371954918371161129118) (lf 70926889590881)) (node (node (lf 12684861595) (lf 9298023803242437673012) (lf 12684861595) (lf 12684861595)) (node (lf 106115557073053) (lf 8707754992490189996044) (lf 106115557073053) (lf 106115557073053)) (lf 8121032745) (lf 3391797)) (node (node (lf 125356406538402) (lf 846775148047990832) (lf 125356406538402) (lf 125356406538402)) (node (lf 13490512009) (lf 8117459201921619902512) (lf 13490512009) (lf 13490512009)) (lf 8657936465) (lf 3424633))) (node (node (node (lf 581639) (lf 1026937272601968724) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1062970470351863900) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 1062971565098647632) (lf 6376104027) (lf 6376104027)) (lf 141304224768189)) (node (node (lf 116558702772370) (lf 9150593950447406153752) (lf 116558702772370) (lf 116558702772370)) (node (lf 12953526453) (lf 1044909887320621064) (lf 12953526453) (lf 12953526453)) (lf 17248821469) (lf 141304224555201)) (node (node (lf 4228112411) (lf 9372063005305799114848) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 8781650055176219508748) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3440961)) (node (node (lf 10920940892388331929608) (lf 1044933531652653104) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1925327) (lf 9445723854422925869104) (lf 1925327) (lf 1925327)) (lf 2056439) (lf 92368641548328))) (node (node (node (lf 110511187435657) (lf 1026906486611935260) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390276241) (lf 1112519965682810988) (lf 97318390276241) (lf 97318390276241)) (node (lf 12839492374438441861204) (lf 8781713149551467921500) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345000124)) (node (node (lf 1253527) (lf 9371954881531346681884) (lf 1253527) (lf 1253527)) (node (lf 855787295844221082) (lf 9445795890026731372552) (lf 855787295844221082) (lf 855787295844221082)) (lf 1876195) (lf 3178765)) (node (node (lf 15100797081) (lf 1112518859460280328) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664705568816) (lf 9445525683944693301274) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1135037413930598572) (lf 3211601)) (node (node (lf 128104984289417) (lf 103362079621180) (lf 128104984289417) (lf 128104984289417)) (node (lf 663631) (lf 8781541995173441486908) (lf 663631) (lf 663631)) (lf 16980549861) (lf 139647641542782))) (node (node (node (lf 95118293082253) (lf 1008901983707070510) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 7305604282303086018568) (lf 1466515) (lf 1466515)) (lf 53332690001951) (lf 140204578824415)) (node (node (lf 10404369013426501148690) (lf 9150620980841263448104) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311917) (lf 8560081960708442816524) (lf 68723839311917) (lf 68723839311917)) (lf 128108608643271) (lf 3195163)) (node (node (lf 1008911880251736216) (lf 1071933684510515212) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14228750536) (lf 8560280126788628873242) (lf 14228750536) (lf 14228750536)) (lf 1144045712696787118) (lf 3318163)) (node (node (lf 3288702989) (lf 135802974240838) (lf 3288702989) (lf 3288702989)) (node (lf 981902380739747986) (lf 9445732868219250393148) (lf 981902380739747986) (lf 981902380739747986)) (lf 113643749955258445950943288) (lf 756691608145297438)))) (node (node (node (node (lf 1204359) (lf 864793392365174842) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 129749620490291) (lf 7449485359) (lf 7449485359)) (node (lf 8120885333) (lf 9445732873716808532038) (lf 8120885333) (lf 8120885333)) (lf 16846119099)) (node (node (lf 1269907) (lf 1135030261064368224) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 8707709954294892953608) (lf 1564839) (lf 1564839)) (lf 6510338141) (lf 70926889394241)) (node (node (lf 1286285) (lf 9298167921729048674362) (lf 1286285) (lf 1286285)) (node (lf 7084401006900703232156) (lf 999876089399083020) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136904835899561) (lf 3408183)) (node (node (lf 3154452519) (lf 891811144321777712) (lf 3154452519) (lf 3154452519)) (node (lf 647235) (lf 8781541988576371720240) (lf 647235) (lf 647235)) (lf 8657903665) (lf 3391869))) (node (node (node (lf 13355901063) (lf 1135030259721961539) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 1112519964609069148) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 1071984262045827152) (lf 14967087323) (lf 14967087323)) (lf 141304224719085)) (node (node (lf 2080579607) (lf 8412471988117571960860) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 8191345235418162102280) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 1157564758855778496)) (node (node (lf 12819095707) (lf 806229004821676040) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 9445777877827245113356) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 3162439)) (node (node (lf 15637749927) (lf 1112518862144634928) (lf 15637749927) (lf 15637749927)) (node (lf 1925259) (lf 9445732861622180626480) (lf 1925259) (lf 1925259)) (lf 2056371) (lf 102264246198330))) (node (node (node (lf 900812294115631238) (lf 774711504548495400) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 864788446912544936) (lf 6493884492663606050824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441811996) (lf 8781713150650979549278) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2089087)) (node (node (lf 1515673) (lf 9150539910550412492830) (lf 1515673) (lf 1515673)) (node (lf 1548349) (lf 7305604284502109274124) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3293453)) (node (node (lf 10537345169) (lf 1112485874379390988) (lf 10537345169) (lf 10537345169)) (node (lf 12953559217) (lf 8707709964190497603610) (lf 12953559217) (lf 12953559217)) (lf 1135037413527748780) (lf 3227993)) (node (node (lf 3959808045) (lf 999902477677985843) (lf 3959808045) (lf 3959808045)) (node (lf 7449862223) (lf 1044938474622943292) (lf 7449862223) (lf 7449862223)) (lf 16443416757) (lf 1026904287253135384))) (node (node (node (lf 7527046286980976582794) (lf 1008905282241953844) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685090997) (lf 8707556831907562078216) (lf 12685090997) (lf 12685090997)) (lf 105785658228184424664186958) (lf 9445881518900173848766)) (node (node (lf 8043618171440365453450) (lf 7084387488397454164012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714816837451367415836) (lf 7305757406889440149516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 131407143297191) (lf 3359007)) (node (node (lf 1335331) (lf 846761396367941658) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8707908122574102265882) (lf 1630279) (lf 1630279)) (lf 8657952877) (lf 3391845)) (node (node (lf 7315234829) (lf 1112518863621029958) (lf 7315234829) (lf 7315234829)) (node (lf 1745107) (lf 9445795918614033694780) (lf 1745107) (lf 1745107)) (lf 9445854497302812360888) (lf 864777999202385950))))) (node (node (node (node (node (lf 155653) (lf 1026907585788018718) (lf 155653) (lf 155653)) (node (lf 11879686285) (lf 120958292295760) (lf 11879686285) (lf 11879686285)) (node (lf 1761367) (lf 1062958370958999622) (lf 1761367) (lf 1761367)) (lf 8523849851)) (node (node (lf 148439304617990) (lf 109964048859200) (lf 148439304617990) (lf 148439304617990)) (node (lf 2007221) (lf 792708306576998408) (lf 2007221) (lf 2007221)) (lf 140202833862875) (lf 70927023841377)) (node (node (lf 51131384569883) (lf 9298167914032467279916) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665309) (lf 8707709956493916209164) (lf 103916399665309) (lf 103916399665309)) (lf 1908841) (lf 3162411)) (node (node (lf 12148121763) (lf 84670381948954) (lf 12148121763) (lf 12148121763)) (node (lf 127007083520135) (lf 8117414165925346115632) (lf 127007083520135) (lf 127007083520135)) (lf 7449944113) (lf 3309933))) (node (node (node (lf 89070240874630) (lf 1135009370007896122) (lf 89070240874630) (lf 89070240874630)) (node (lf 7449468967) (lf 130853897093200) (lf 7449468967) (lf 7449468967)) (node (lf 8120967253) (lf 9445795924111591833670) (lf 8120967253) (lf 8120967253)) (lf 70926889361469)) (node (node (lf 14295441555) (lf 6346382606463792283672) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361316282518) (lf 8191246156226359771144) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6510321745) (lf 141304359002361)) (node (node (lf 14832607389) (lf 9372062987713613070400) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 8191345237617185357836) (lf 4362592303) (lf 4362592303)) (lf 1117020816129196200) (lf 3391803)) (node (node (lf 15503515811) (lf 96765009854512) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 1062946276331094064) (lf 876635) (lf 876635)) (lf 958563) (lf 3408255))) (node (node (node (lf 1188963496369373188) (lf 1135043454868357240) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362477613) (lf 1062977062656868403) (lf 4362477613) (lf 4362477613)) (node (lf 16846151899) (lf 8560289170271767347292) (lf 16846151899) (lf 16846151899)) (lf 141304224522429)) (node (node (lf 14429642899) (lf 9297996768450533867548) (lf 14429642899) (lf 14429642899)) (node (lf 4228358203) (lf 8560289124092278980616) (lf 4228358203) (lf 4228358203)) (lf 1603345245998456930) (lf 3318163)) (node (node (lf 999903581552459926) (lf 1112492471180820488) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 7305703371390492999706) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8389500973) (lf 3162443)) (node (node (lf 11879653513) (lf 1153019922709741616) (lf 11879653513) (lf 11879653513)) (node (lf 15906611405) (lf 9445795912016963928112) (lf 15906611405) (lf 15906611405)) (lf 8121131061) (lf 117657408987222))) (node (node (node (lf 1155085) (lf 1134999474738790440) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 8190984947447971807240) (lf 434227) (lf 434227)) (node (lf 8265136760400524181660) (lf 9445804952201567518828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711701987074490430)) (node (node (lf 50029859676187) (lf 8264979106917989695528) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504365) (lf 8781343810401557757964) (lf 33539064504365) (lf 33539064504365)) (lf 1941733) (lf 3260687)) (node (node (lf 15101075613) (lf 1112510063635562508) (lf 15101075613) (lf 15101075613)) (node (lf 17248559281) (lf 8707755000186771390490) (lf 17248559281) (lf 17248559281)) (lf 7449927727) (lf 3277149)) (node (node (lf 1342104577880981538) (lf 1062952878165819452) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040845519) (lf 8560280145480326545468) (lf 16040845519) (lf 16040845519)) (lf 974935) (lf 864776899690758172)))) (node (node (node (node (lf 286727) (lf 1026913083346157608) (lf 286727) (lf 286727)) (node (lf 130304007577741) (lf 122057803939920) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 8560280150977884684358) (lf 122609976631495) (lf 122609976631495)) (lf 16980599019)) (node (node (lf 97316510998665) (lf 1144019868133081152) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564857) (lf 8781442887394336833544) (lf 1564857) (lf 1564857)) (lf 9371954918371161194702) (lf 8658083937)) (node (node (lf 12684861595) (lf 8264979113515059462196) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 8117459182130410602508) (lf 139100906021021) (lf 139100906021021)) (lf 7047274537) (lf 3326251)) (node (node (lf 15369412781) (lf 1112518860668239898) (lf 15369412781) (lf 15369412781)) (node (lf 1035945575462789254) (lf 8781496952580097933360) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8657936489) (lf 3539315))) (node (node (node (lf 4764803079) (lf 1135012668542779456) (lf 4764803079) (lf 4764803079)) (node (lf 130853696299174) (lf 1044956066809086003) (lf 130853696299174) (lf 130853696299174)) (node (lf 1549304248956272724) (lf 1071977664975962192) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 114852675792889672658288700)) (node (node (lf 14295670937) (lf 9150539907251877609496) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 9445624753240890982408) (lf 8120705081) (lf 8120705081)) (lf 141302345490653) (lf 141304358969537)) (node (node (lf 121508719730829) (lf 9150548947436481200212) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 9445723834631716569100) (lf 4228243487) (lf 4228243487)) (lf 893035) (lf 3350935)) (node (node (lf 26940786663433) (lf 999897535378866224) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925325) (lf 8560280138883256778800) (lf 1925325) (lf 1925325)) (lf 2007267) (lf 83572548526104))) (node (node (node (lf 110510650499207) (lf 756690508969213980) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751783081) (lf 1153049059969204328) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 8707908158857985982556) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 1677910025) (lf 9371909845535072895004) (lf 1677910025) (lf 1677910025)) (node (lf 105016045559963) (lf 8781695088973470040072) (lf 105016045559963) (lf 105016045559963)) (lf 15638241507) (lf 3211529)) (node (node (lf 15100797085) (lf 1112510063367127048) (lf 15100797085) (lf 15100797085)) (node (lf 96718788228421268288241712) (lf 8560081968405024210970) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104127590573) (lf 3293515)) (node (node (lf 15637749897) (lf 1112497972228702268) (lf 15637749897) (lf 15637749897)) (node (lf 5436465223) (lf 8191246184813662093372) (lf 5436465223) (lf 5436465223)) (lf 16712114405) (lf 126453502009446))) (node (node (node (lf 147337511018500) (lf 1008900884195442732) (lf 147337511018500) (lf 147337511018500)) (node (lf 1482931) (lf 9445363544462503018504) (lf 1482931) (lf 1482931)) (lf 9298167940976408625308) (lf 141304358887647)) (node (node (lf 10404368998033204142098) (lf 9371954888128416448552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860061) (lf 792710505600253964) (lf 68723570860061) (lf 68723570860061)) (lf 108203214782563847118798918) (lf 3391763)) (node (node (lf 15101075601) (lf 1044912087350706188) (lf 15101075601) (lf 15101075601)) (node (lf 811075) (lf 1062934181703188506) (lf 811075) (lf 811075)) (lf 1144045712696983758) (lf 3211615)) (node (node (lf 1342130966965370914) (lf 1153024870713393212) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430150867) (lf 8560289152679581302844) (lf 14430150867) (lf 14430150867)) (lf 2023639) (lf 1116978478823964700)))) (node (node (node (node (lf 548899) (lf 1026916381881040942) (lf 548899) (lf 548899)) (node (lf 1062952877965025420) (lf 127555362160720) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108003719927611542) (lf 8560289158177139441734) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114816731)) (node (node (lf 1204243) (lf 1008923973939626070) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 8117414143935113560072) (lf 1564851) (lf 1564851)) (lf 9371954918370892693662) (lf 70926889590849)) (node (node (lf 14832345243) (lf 9298167918430513791028) (lf 14832345243) (lf 14832345243)) (node (lf 103915996946589) (lf 8781541968785162420236) (lf 103915996946589) (lf 103915996946589)) (lf 128108608659657) (lf 3424565)) (node (node (lf 125356406571170) (lf 846773494955343920) (lf 125356406571170) (lf 125356406571170)) (node (lf 128106595147913) (lf 8191246178216592326704) (lf 128106595147913) (lf 128106595147913)) (lf 8657936433) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1026943869671735392) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 1112518865097424988) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255152219) (lf 1071978764487606352) (lf 8255152219) (lf 8255152219)) (lf 139105067180253)) (node (node (lf 116560313385106) (lf 7895918118056491204636) (lf 116560313385106) (lf 116560313385106)) (node (lf 16711622837) (lf 1062924286098538504) (lf 16711622837) (lf 16711622837)) (lf 140752589668572) (lf 1157564759124410592)) (node (node (lf 6375596059) (lf 9150621013826612281444) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 9445732841830971326476) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 3473729)) (node (node (lf 10920940896786848227336) (lf 1044931878560006192) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695883) (lf 8560289146082511536176) (lf 1695883) (lf 1695883)) (lf 2023651) (lf 94567664803884))) (node (node (node (lf 110512261177481) (lf 1116978479159509020) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766673) (lf 1153051258992459884) (lf 106114751766673) (lf 106114751766673)) (node (lf 12839366271999406669852) (lf 9445795936206219739228) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513899808129212)) (node (node (lf 10268893321) (lf 9150611967044938924060) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 9445804897225986129928) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134706081112293) (lf 3195149)) (node (node (lf 12953313425) (lf 1071931485487259656) (lf 12953313425) (lf 12953313425)) (node (lf 12953575601) (lf 7305757414586021543962) (lf 12953575601) (lf 12953575601)) (lf 1067481769849749676) (lf 3244369)) (node (node (lf 128105521160329) (lf 135802303152188) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 9445624781828193304636) (lf 6375989319) (lf 6375989319)) (lf 16980549845) (lf 702645114081869848))) (node (node (node (lf 774704907479523466) (lf 1026916382216585262) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1387141674337476658) (lf 693629114774667272) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 69825498701903) (lf 140203773386943)) (node (node (lf 6862900449933387776138) (lf 6862999537914772619308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 8707655913298387664908) (lf 68723839311901) (lf 68723839311901)) (lf 131407277777095) (lf 3277083)) (node (node (lf 1008911880251736208) (lf 1112519959240359948) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15302492360) (lf 8707854079378573721626) (lf 15302492360) (lf 15302492360)) (lf 1144045712428351662) (lf 3342687)) (node (node (lf 7315267629) (lf 1062958370958917683) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 8707908141265799938108) (lf 1744981) (lf 1744981)) (lf 141303956283625) (lf 774706006654812190)))) (node (node (node (node (lf 1335431) (lf 954865384912748602) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 129754385449040) (lf 7449485359) (lf 7449485359)) (node (lf 5839167513) (lf 8707908146763358076998) (lf 5839167513) (lf 5839167513)) (lf 9372081034554964132026)) (node (node (lf 1728659) (lf 1144037460319125600) (lf 1728659) (lf 1728659)) (node (lf 2023615) (lf 8781496930589865377800) (lf 2023615) (lf 2023615)) (lf 53332690051153) (lf 8658034785)) (node (node (lf 1548445) (lf 9150593972437638709312) (lf 1548445) (lf 1548445)) (node (lf 9298023808194401697964) (lf 1044912086343876620) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136904835670185) (lf 3424567)) (node (node (lf 6912548903) (lf 891809491229130800) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 9445624775231123537968) (lf 745551) (lf 745551)) (lf 7047094321) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1035953267949748324) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 1044957171353976926) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 1153049056546455632) (lf 14832853203) (lf 14832853203)) (lf 141304224719069)) (node (node (lf 5838675991) (lf 9150341751067296202780) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 8560280116893024223240) (lf 12416524441) (lf 12416524441)) (lf 15504007331) (lf 1157563659344150720)) (node (node (lf 14966579355) (lf 1112473779482869768) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 8781713105571002810380) (lf 17114325179) (lf 17114325179)) (lf 1941613) (lf 3211591)) (node (node (lf 97318121824393) (lf 1071953475719815216) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173398220938) (lf 8707908134668730171440) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 1859763) (lf 105562781081664))) (node (node (node (lf 900812294652502150) (lf 783718703803252776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 797232803100295312) (lf 6936606350433440595976) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709890978005) (lf 9445795937305731367006) (lf 123709890978005) (lf 123709890978005)) (lf 70927023726687)) (node (node (lf 12416393353) (lf 9150548917749667250206) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 693631313797922828) (lf 35738222026805) (lf 35738222026805)) (lf 16443580645) (lf 3326221)) (node (node (lf 12953297049) (lf 891789696731340812) (lf 12953297049) (lf 12953297049)) (node (lf 141300197728433) (lf 8781496940485470027802) (lf 141300197728433) (lf 141300197728433)) (lf 1957999) (lf 3277145)) (node (node (lf 7181033517) (lf 999902483382517820) (lf 7181033517) (lf 7181033517)) (node (lf 778319) (lf 1062952873400860732) (lf 778319) (lf 778319)) (lf 9298276040562678857908) (lf 711654512359882780))) (node (node (node (lf 918828892453707914) (lf 1135006071808557108) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515701) (lf 8781343808202534502408) (lf 1515701) (lf 1515701)) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (node (lf 8043618172539877081226) (lf 9297996777246626889772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 846753701128798220) (lf 106115557187765) (lf 106115557187765)) (lf 9076870068535266394278) (lf 3440927)) (node (node (lf 1368227) (lf 846775146571595802) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 9445777885523826507802) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7449976913) (lf 3424613)) (node (node (lf 33538393350157) (lf 1071965570347876403) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443482325) (lf 9445804925813288452156) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284664) (lf 109961767116830))))) (node (node (node (node (node (lf 286725) (lf 1116979578335592478) (lf 286725) (lf 286725)) (node (lf 15906250925) (lf 120954265763920) (lf 15906250925) (lf 15906250925)) (node (lf 5839151175) (lf 1071965570347958342) (lf 5839151175) (lf 5839151175)) (lf 8389615675)) (node (node (lf 148439304618014) (lf 1008911879311720512) (lf 148439304618014) (lf 148439304618014)) (node (lf 466983) (lf 8117360100739585015816) (lf 466983) (lf 466983)) (lf 140202833862871) (lf 70927023841345)) (node (node (lf 51131384569869) (lf 9371954890327439704108) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 8781496932788888633356) (lf 139100906021045) (lf 139100906021045)) (lf 7047274597) (lf 3195179)) (node (node (lf 12148121769) (lf 135800021450778) (lf 12148121769) (lf 12148121769)) (node (lf 1035945575865450695) (lf 8191201142220318539824) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8657952849) (lf 3285391))) (node (node (node (lf 872488965) (lf 1008911878976176192) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 135805658841168) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510256153) (lf 999920069864292432) (lf 6510256153) (lf 6510256153)) (lf 68727329366109)) (node (node (lf 14295474323) (lf 900814493674995736) (lf 14295474323) (lf 14295474323)) (node (lf 4362543157) (lf 8560181037701221892104) (lf 4362543157) (lf 4362543157)) (lf 8657838173) (lf 141304359002337)) (node (node (lf 12684861581) (lf 9372081002112122585152) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 8560280119092047478796) (lf 4362592287) (lf 4362592287)) (lf 1117020815994978472) (lf 3506491)) (node (node (lf 15503581351) (lf 135801497845808) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 1071953475720052784) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 111830139851395718072385586) (lf 3441023))) (node (node (node (lf 1188972292462395396) (lf 1144050654123114616) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362477609) (lf 1062977063395098728) (lf 4362477609) (lf 4362477609)) (node (lf 14967070875) (lf 8707863122861712195676) (lf 14967070875) (lf 14967070875)) (lf 139104664527069)) (node (node (lf 14429708439) (lf 8265006121918684200988) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 8707863076682223829000) (lf 4094124059) (lf 4094124059)) (lf 1603345246266916965) (lf 3547567)) (node (node (lf 10671595673) (lf 1112497968739041288) (lf 10671595673) (lf 10671595673)) (node (lf 1581121) (lf 792718202181648410) (lf 1581121) (lf 1581121)) (lf 13429788191944845590572) (lf 3195211)) (node (node (lf 15637815465) (lf 1153018270221000752) (lf 15637815465) (lf 15637815465)) (node (lf 14832738445) (lf 9445804919216218685488) (lf 14832738445) (lf 14832738445)) (lf 8389566549) (lf 123154967126112))) (node (node (node (lf 24740957888517) (lf 783720902826508332) (lf 24740957888517) (lf 24740957888517)) (node (lf 483379) (lf 8559919828922833928200) (lf 483379) (lf 483379)) (lf 9298167940976811344028) (lf 115457101795695841518534718)) (node (node (lf 50031738724379) (lf 8265006128515753967656) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504349) (lf 9445426597056309575692) (lf 33539064504349) (lf 33539064504349)) (lf 2007269) (lf 3293455)) (node (node (lf 12953264273) (lf 1112511163147206668) (lf 12953264273) (lf 12953264273)) (node (lf 9445602264933595545776) (lf 990876586591518746) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8523735087) (lf 3293533)) (node (node (lf 1342130966160048162) (lf 1112518862949941308) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 130856783569094) (lf 8707854098070271393852) (lf 130856783569094) (lf 130856783569094)) (lf 2040055) (lf 963856091493089308)))) (node (node (node (node (lf 548871) (lf 1008900883859898412) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 122053777408080) (lf 12684992653) (lf 12684992653)) (node (lf 122609976533143) (lf 8707854103567829532742) (lf 122609976533143) (lf 122609976533143)) (lf 16980599003)) (node (node (lf 11879456909) (lf 123158725263456) (lf 11879456909) (lf 11879456909)) (node (lf 1515687) (lf 9445525674049088651272) (lf 1515687) (lf 1515687)) (lf 8265145767599913156766) (lf 8658083905)) (node (node (lf 14832345243) (lf 9297996781644673400884) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 8191246158425383026700) (lf 106115557138605) (lf 106115557138605)) (lf 8121032805) (lf 3309873)) (node (node (lf 98967590600866) (lf 1071941381091909658) (lf 98967590600866) (lf 98967590600866)) (node (lf 1035945575865442438) (lf 9445579739234849751088) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7315726417) (lf 3252619))) (node (node (node (lf 188423) (lf 1144019867797536832) (lf 188423) (lf 188423)) (node (lf 130854635831471) (lf 1044956071842349148) (lf 130854635831471) (lf 130854635831471)) (node (lf 1549304248956256280) (lf 1153042459476590672) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224768237)) (node (node (lf 14295670941) (lf 8265105198911463276568) (lf 14295670941) (lf 14295670941)) (node (lf 3825541145) (lf 990866690986868744) (lf 3825541145) (lf 3825541145)) (lf 15101321437) (lf 141304224751841)) (node (node (lf 1302559) (lf 9150593983432754987092) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 8560289126291302236172) (lf 8523341871) (lf 8523341871)) (lf 909419) (lf 3375425)) (node (node (lf 57727649128457) (lf 1112511165563125808) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679499) (lf 8707854091473201627184) (lf 1679499) (lf 1679499)) (lf 2007251) (lf 85771571781660))) (node (node (node (lf 110511187370119) (lf 783712106733486108) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524493969) (lf 1153057309863182440) (lf 97318524493969) (lf 97318524493969)) (node (lf 68725987057749) (lf 8781695135152958406748) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131228)) (node (node (lf 3825410057) (lf 9150593952646429409308) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393243) (lf 9445777875628221857800) (lf 138001394393243) (lf 138001394393243)) (lf 15906676963) (lf 3227913)) (node (node (lf 10671562897) (lf 1112516660436992008) (lf 10671562897) (lf 10671562897)) (node (lf 11806492703664705601592) (lf 8707655920994969059354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104127393965) (lf 3342667)) (node (node (lf 101716705222793) (lf 103359462211635) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 8560181066288524214332) (lf 6376005711) (lf 6376005711)) (lf 16712114389) (lf 136349106659448))) (node (node (node (lf 147337511141389) (lf 1116987275252531244) (lf 147337511141389) (lf 147337511141389)) (node (lf 1532083) (lf 6493947543058389352456) (lf 1532083) (lf 1532083)) (lf 1826911) (lf 141304358887615)) (node (node (lf 10404369013426501156891) (lf 8486529186987256873000) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977645) (lf 8117360102938608271372) (lf 35738221977645) (lf 35738221977645)) (lf 108203214782563847118798886) (lf 3424537)) (node (node (lf 864778000343957648) (lf 1062947927746248716) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 15369674953) (lf 1071941381092147226) (lf 15369674953) (lf 15369674953)) (lf 1144045712696983726) (lf 3244383)) (node (node (lf 1417261) (lf 1153057306910392380) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8707863105269526151228) (lf 14698586323) (lf 14698586323)) (lf 8658034793) (lf 1134992877333479452)))) (node (node (node (node (lf 9518817198302440767492) (lf 837768496066019380) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 127551335628880) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 8707863110767084290118) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114816699)) (node (node (lf 10109185075051814371347) (lf 1026943870007279712) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466535) (lf 8191201120230085984264) (lf 1466535) (lf 1466535)) (lf 9371950412022486253726) (lf 8658067553)) (node (node (lf 103914386186381) (lf 8265006138411358617658) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 9445624755439914237964) (lf 139100905971885) (lf 139100905971885)) (lf 128108608659625) (lf 3522869)) (node (node (lf 125356406571176) (lf 1112492473865175088) (lf 125356406571176) (lf 125356406571176)) (node (lf 15638012041) (lf 8560181059691454447664) (lf 15638012041) (lf 15638012041)) (lf 7315529777) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1117015862219309152) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 1071977664975962163) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869851) (lf 1153043558988234832) (lf 6241869851) (lf 6241869851)) (lf 139105067180221)) (node (node (lf 116560313417874) (lf 8264852999531353325596) (lf 116560313417874) (lf 116560313417874)) (node (lf 12953526441) (lf 1071931485487497224) (lf 12953526441) (lf 12953526441)) (lf 6913040483) (lf 1157564759124410560)) (node (node (lf 10551960982613777399830) (lf 9372081032898448162936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 8707908114877520871436) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 3522881)) (node (node (lf 11879653543) (lf 1112516663121346608) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 8707863098672456384560) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 95667176431662))) (node (node (node (lf 756688309946753158) (lf 1134992877669023772) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 106114751733905) (lf 1153057310265835630) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492374438441861148) (lf 8707908159957497610334) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9335178535360133824700)) (node (node (lf 10268893321) (lf 9298275991627431346204) (lf 10268893321) (lf 10268893321)) (node (lf 1126003273486450842) (lf 6493947545257412608012) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15906709733) (lf 3244301)) (node (node (lf 15100797073) (lf 1112519958971924488) (lf 15100797073) (lf 15100797073)) (node (lf 141300197744817) (lf 846761397710192666) (lf 141300197744817) (lf 141300197744817)) (lf 1135037413930401964) (lf 3260753)) (node (node (lf 8560118009301034123400) (lf 990895284127760444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731143) (lf 990895278289190972) (lf 7449731143) (lf 7449731143)) (lf 16980549813) (lf 711652313336627224))) (node (node (node (lf 918820095555379338) (lf 837768496401563700) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363716799950966136882) (lf 8117261021547782684680) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 69825498701855) (lf 9445881521099734106334)) (node (node (lf 8043492070650799079562) (lf 7084360466799689891884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 8781442889593360089100) (lf 68723570810925) (lf 68723570810925)) (lf 128108608413863) (lf 3293467)) (node (node (lf 1008911880251703440) (lf 1153057303689166860) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 15302557896) (lf 9445723842328297963546) (lf 15302557896) (lf 15302557896)) (lf 9372022478413690945710) (lf 3514795)) (node (node (lf 4094009357) (lf 1062958375723958342) (lf 4094009357) (lf 4094009357)) (node (lf 14832804051) (lf 9445777904215524180028) (lf 14832804051) (lf 14832804051)) (lf 141303956185273) (lf 783713205909569566)))) (node (node (node (node (lf 1204363) (lf 1008908580441292858) (lf 1204363) (lf 1204363)) (node (lf 385063) (lf 129750358917200) (lf 385063) (lf 385063)) (node (lf 8120967255) (lf 8781695123058330501190) (lf 8120967255) (lf 8120967255)) (lf 2072701)) (node (node (lf 10403111059) (lf 1117018061578109028) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 9445579717244617195528) (lf 1368215) (lf 1368215)) (lf 6510338129) (lf 8658034753)) (node (node (lf 1810589) (lf 9298167925027583557696) (lf 1810589) (lf 1810589)) (node (lf 9298023808194401697948) (lf 1062926485121794060) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1117020816129425576) (lf 3473719)) (node (node (lf 11745435815) (lf 1112497971423395888) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 990888681219424304) (lf 876623) (lf 876623)) (lf 8657707057) (lf 3539325))) (node (node (node (lf 891803995751907463) (lf 1117018061242564708) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4362477615) (lf 1062971569863491678) (lf 4362477615) (lf 4362477615)) (node (lf 16846135515) (lf 1071986461069115472) (lf 16846135515) (lf 16846135515)) (lf 141304224719037)) (node (node (lf 5838725143) (lf 6420241642551826022428) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 8707854069482969071624) (lf 16711622825) (lf 16711622825)) (lf 1053968771944571042) (lf 3162371)) (node (node (lf 14966579351) (lf 806241099449761800) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 9445795892225754628108) (lf 12819226783) (lf 12819226783)) (lf 7315742765) (lf 3227975)) (node (node (lf 128104984289447) (lf 1071955129416925232) (lf 128104984289447) (lf 128104984289447)) (node (lf 1810637) (lf 8781695110963702595632) (lf 1810637) (lf 1810637)) (lf 9224480056518695862450) (lf 13422952587))) (node (node (node (lf 900812294652559497) (lf 109962438246440) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 864788446912512144) (lf 7305541231908302716936) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 139103322218709) (lf 8781713156148537688168) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634747998)) (node (node (lf 12416393353) (lf 9150593953745941037086) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026797) (lf 8191048000041778364428) (lf 35738222026797) (lf 35738222026797)) (lf 1908965) (lf 3162383)) (node (node (lf 15100780697) (lf 891789700019830796) (lf 15100780697) (lf 15100780697)) (node (lf 17248559293) (lf 9445579727140221845530) (lf 17248559293) (lf 17248559293)) (lf 7449960551) (lf 3178845)) (node (node (lf 7181017123) (lf 999902479355985980) (lf 7181017123) (lf 7181017123)) (node (lf 909391) (lf 1071960072789819452) (lf 909391) (lf 909391)) (lf 991351) (lf 783712106397941788))) (node (node (node (lf 5301985311) (lf 864793392700719162) (lf 5301985311) (lf 5301985311)) (node (lf 1548469) (lf 9445426594857286320136) (lf 1548469) (lf 1548469)) (lf 105785658228184424664121374) (lf 2105473)) (node (node (lf 1286173) (lf 8265006130714777223212) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 8117414146134136815628) (lf 106115557187757) (lf 106115557187757)) (lf 9076843046387410583718) (lf 3490079)) (node (node (lf 1859747) (lf 1112492472388780058) (lf 1859747) (lf 1859747)) (node (lf 12027664488512300269574) (lf 8781713113267584204826) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7449976881) (lf 3408231)) (node (node (lf 59926672416781) (lf 1112519963132674118) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810645) (lf 990900775847329862) (lf 1810645) (lf 1810645)) (lf 1121531563521933496) (lf 954849991749959710))))) (node (node (node (node (node (lf 548869) (lf 1134993976845107230) (lf 548869) (lf 548869)) (node (lf 103915728511117) (lf 135804450734160) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376054855) (lf 1153030364848586822) (lf 6376054855) (lf 6376054855)) (lf 8523833403)) (node (node (lf 1216014783430770694) (lf 1116998270368809024) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 93696104730989123072213014) (lf 8560081958509419560968) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202833862863) (lf 8658083961)) (node (node (lf 1286299) (lf 8265006131814288850990) (lf 1286299) (lf 1286299)) (node (lf 103916399599773) (lf 9445579719443640451084) (lf 103916399599773) (lf 103916399599773)) (lf 66527500755045) (lf 3260715)) (node (node (lf 15369347241) (lf 1044933530176258074) (lf 15369347241) (lf 15369347241)) (node (lf 963883583378350214) (lf 8560136023695180660784) (lf 963883583378350214) (lf 963883583378350214)) (lf 8657952817) (lf 3457393))) (node (node (node (lf 1105927) (lf 1026926277485690944) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 140749501890640) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 1044956066809086032) (lf 8120868889) (lf 8120868889)) (lf 68726792364093)) (node (node (lf 14295670931) (lf 7896161310237346398232) (lf 14295670931) (lf 14295670931)) (node (lf 4362543145) (lf 8707754990291166740488) (lf 4362543145) (lf 4362543145)) (lf 70925010313297) (lf 141304359002305)) (node (node (lf 14832345229) (lf 1117015866312949856) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 8707854071681992327180) (lf 8523358271) (lf 8523358271)) (lf 1925227) (lf 3522875)) (node (node (lf 8486285992611741450374) (lf 990890336124108848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695949) (lf 1153018270220681264) (lf 1695949) (lf 1695949)) (lf 2023669) (lf 3539327))) (node (node (node (lf 1188972293469052934) (lf 1144052853146370172) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11215908654132681343016) (lf 1071984262045827123) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 8781650099156684619868) (lf 14698569883) (lf 14698569883)) (lf 139104664527037)) (node (node (lf 14429642887) (lf 8265105201110486532124) (lf 14429642887) (lf 14429642887)) (node (lf 4228341787) (lf 8781650052977196253192) (lf 4228341787) (lf 4228341787)) (lf 130307766132963) (lf 3383707)) (node (node (lf 10671595665) (lf 98415418146824) (lf 10671595665) (lf 10671595665)) (node (lf 70922862567473) (lf 8117360110635189665818) (lf 70922862567473) (lf 70922862567473)) (lf 139104127639781) (lf 3244363)) (node (node (lf 12416524425) (lf 1153057306105086000) (lf 12416524425) (lf 12416524425)) (node (lf 15906480269) (lf 891816085681651772) (lf 15906480269) (lf 15906480269)) (lf 8389566517) (lf 125353990381668))) (node (node (node (lf 1206988891270258692) (lf 810742500590780460) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 417827) (lf 8707493781512778776584) (lf 417827) (lf 417827)) (lf 9298167940976811278492) (lf 141304358985967)) (node (node (lf 50031738740763) (lf 9150593959243499175976) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 6936768482219049484300) (lf 68723570860085) (lf 68723570860085)) (lf 1892455) (lf 3326223)) (node (node (lf 15100747921) (lf 1044912086343639052) (lf 15100747921) (lf 15100747921)) (node (lf 581699) (lf 999883785980477466) (lf 581699) (lf 581699)) (lf 61030076833839) (lf 3342685)) (node (node (lf 1342130966965370924) (lf 1071960072789655603) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 184724396580942) (lf 8781641074365243818044) (lf 184724396580942) (lf 184724396580942)) (lf 2089207) (lf 1008892087766876188)))) (node (node (node (node (lf 286739) (lf 1026915282369413164) (lf 286739) (lf 286739)) (node (lf 15906349229) (lf 135804584968272) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568553951430) (lf 8781641079862801956934) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980598971)) (node (node (lf 11879456905) (lf 125357748519012) (lf 11879456905) (lf 11879456905)) (node (lf 1515671) (lf 7305757404690416893960) (lf 1515671) (lf 1515671)) (lf 9371954918371161194654) (lf 8658067577)) (node (node (lf 10537361549) (lf 8265006135112823734324) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472885) (lf 8560181039900245147660) (lf 139101174472885) (lf 139101174472885)) (lf 7047258153) (lf 3375413)) (node (node (lf 125355869667490) (lf 846773490995847216) (lf 125355869667490) (lf 125355869667490)) (node (lf 15638012103) (lf 891809488611885104) (lf 15638012103) (lf 15638012103)) (lf 7315726385) (lf 3375481))) (node (node (node (lf 319495) (lf 125357748478052) (lf 319495) (lf 319495)) (node (lf 130854635823270) (lf 1044956067815817308) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794139) (lf 1044957166320730192) (lf 1794139) (lf 1794139)) (lf 141304224768221)) (node (node (lf 98966516727954) (lf 9150548914451132366872) (lf 98966516727954) (lf 98966516727954)) (node (lf 8120639529) (lf 999873890375827464) (lf 8120639529) (lf 8120639529)) (lf 17248821471) (lf 141304224751809)) (node (node (lf 2080595991) (lf 9150593984532266614870) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 8707863078881247084556) (lf 12953575611) (lf 12953575611)) (lf 876643) (lf 3408193)) (node (node (lf 10920940896786848227366) (lf 1044931877552939056) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794255) (lf 8781641067768174051376) (lf 1794255) (lf 1794255)) (lf 2007219) (lf 86871083409438))) (node (node (node (lf 110512261111943) (lf 864776900026302492) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783057) (lf 1071986461069115443) (lf 106114751783057) (lf 106114751783057)) (node (lf 68725987057693) (lf 9445777921807710224476) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131196)) (node (node (lf 1261038683667218440) (lf 9298167905236374257692) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138001528610971) (lf 8781713103371979554824) (lf 138001528610971) (lf 138001528610971)) (lf 15906676963) (lf 3326217)) (node (node (lf 12953313433) (lf 1062947927477813256) (lf 12953313433) (lf 12953313433)) (node (lf 11806492703664705601584) (lf 8781442897289941483546) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1135037413930598604) (lf 3178833)) (node (node (lf 128105521225897) (lf 103366106153020) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449747535) (lf 8707755018878469062716) (lf 7449747535) (lf 7449747535)) (lf 16712114357) (lf 138548129915004))) (node (node (node (lf 1206988891270258692) (lf 109962840899630) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466531) (lf 6936669400828223897608) (lf 1466531) (lf 1466531)) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 10404369013426366930962) (lf 9150611973642008690728) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311925) (lf 8191147079233580695564) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777123) (lf 3162395)) (node (node (lf 1008893188419813520) (lf 1112518859728715788) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 125358554317000) (lf 1153006175592775706) (lf 125358554317000) (lf 125358554317000)) (lf 1076488969238724782) (lf 3277151)) (node (node (lf 4094042157) (lf 108863664291910) (lf 4094042157) (lf 4094042157)) (node (lf 14430134419) (lf 8781650081564498575420) (lf 14430134419) (lf 14430134419)) (lf 8658034745) (lf 1144000076588236828)))) (node (node (node (node (lf 1138823) (lf 1026919680415924276) (lf 1138823) (lf 1138823)) (node (lf 401455) (lf 135805256138832) (lf 401455) (lf 401455)) (node (lf 6510272597) (lf 8781650087062056714310) (lf 6510272597) (lf 6510272597)) (lf 16846250171)) (node (node (lf 1237139) (lf 1117015862554853472) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 8560136001704948105224) (lf 1466519) (lf 1466519)) (lf 1843297) (lf 8658067521)) (node (node (lf 121506572230797) (lf 9298023806540972556346) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905906333) (lf 990868890010124300) (lf 139100905906333) (lf 139100905906333)) (lf 136904835915977) (lf 3359031)) (node (node (lf 1368103) (lf 891809487940640816) (lf 1368103) (lf 1368103)) (node (lf 127556839325832) (lf 8707755012281399296048) (lf 127556839325832) (lf 127556839325832)) (lf 8657903697) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1135030260728823904) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 1071977665580089436) (lf 3288719405) (lf 3288719405)) (node (lf 6376087579) (lf 1062977062656868432) (lf 6376087579) (lf 6376087579)) (lf 139105067049149)) (node (node (lf 116560313417880) (lf 9371657643955939688476) (lf 116560313417880) (lf 116560313417880)) (node (lf 12953526425) (lf 1152996279988125704) (lf 12953526425) (lf 12953526425)) (lf 15504023779) (lf 1157564759124213952)) (node (node (lf 10671579287) (lf 135805658841139) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 8781695091172493295628) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 3547567)) (node (node (lf 11342766217) (lf 1062947930162167856) (lf 11342766217) (lf 11342766217)) (node (lf 1794187) (lf 8781650074967428808752) (lf 1794187) (lf 1794187)) (lf 2056403) (lf 98965711314996))) (node (node (node (lf 900803498022609030) (lf 1144000076923781148) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7084346957107568115856) (lf 5682227753418909384712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492372788973043740) (lf 8781695136252470034526) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872510601273245884)) (node (node (lf 1253513) (lf 9372062967922403770396) (lf 1253513) (lf 1253513)) (node (lf 1126004372998078618) (lf 6936669403027247153164) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906709733) (lf 3260685)) (node (node (lf 15101075615) (lf 806241099718197260) (lf 15101075615) (lf 15101075615)) (node (lf 17248559295) (lf 8560136011600552755226) (lf 17248559295) (lf 17248559295)) (lf 9298226494919463764140) (lf 3342673)) (node (node (lf 3154485283) (lf 1112510066856788028) (lf 3154485283) (lf 3154485283)) (node (lf 647239) (lf 999902477678149692) (lf 647239) (lf 647239)) (lf 16443547861) (lf 774702708119928856))) (node (node (node (lf 918828891648401546) (lf 864790094165835828) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685090997) (lf 8559982879317617229832) (lf 12685090997) (lf 12685090997)) (lf 69825364418591) (lf 9445881521099733975230)) (node (node (lf 8043618172539944263818) (lf 9297969755648862617644) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95509714830349899919622172) (lf 9445525676248111906828) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 131407143526599) (lf 3326235)) (node (node (lf 1008911880117485712) (lf 806241100657721370) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15302557900) (lf 8707863086577828479002) (lf 15302557900) (lf 15302557900)) (lf 7449976937) (lf 3375461)) (node (node (lf 7315365933) (lf 1062958371697426502) (lf 7315365933) (lf 7315365933)) (node (lf 14832804051) (lf 8781713131959281877052) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284712) (lf 837756401438113822)))) (node (node (node (node (lf 1335435) (lf 1026922978950807610) (lf 1335435) (lf 1335435)) (node (lf 516143) (lf 135805524607056) (lf 516143) (lf 516143)) (node (lf 6510272537) (lf 9445777909713082318918) (lf 6510272537) (lf 6510272537)) (lf 68727732019293)) (node (node (lf 14161240211) (lf 1135043455203901560) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 891787498379329544) (lf 2023591) (lf 2023591)) (lf 8657838175) (lf 70926620958785)) (node (node (lf 12684861581) (lf 9371954901322555981888) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 1071933684510752780) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1049465172316979368) (lf 3506487)) (node (node (lf 11342766215) (lf 96762392371248) (lf 11342766215) (lf 11342766215)) (node (lf 745539) (lf 999895880608383024) (lf 745539) (lf 745539)) (lf 13577380159482921549872) (lf 3359103))) (node (node (node (lf 1122313) (lf 1135032459752079460) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 1112518865231642718) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 1153051255569743952) (lf 14832853147) (lf 14832853147)) (lf 141304224653533)) (node (node (lf 10671562903) (lf 900814493943431196) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 8781641045777941495816) (lf 16711622809) (lf 16711622809)) (lf 1876069) (lf 3195139)) (node (node (lf 14966841503) (lf 1112485874110955528) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 9445804899425009385484) (lf 17114325167) (lf 17114325167)) (lf 68726792478765) (lf 3260743)) (node (node (lf 128104447402121) (lf 1112519961656279088) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941709) (lf 9445777897618454413360) (lf 1941709) (lf 1941709)) (lf 2007157) (lf 13422952515))) (node (node (node (lf 1155211) (lf 1026913083681701928) (lf 1155211) (lf 1155211)) (node (lf 864788446778294416) (lf 630578719991365640) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 139103053717661) (lf 9445795942803289505896) (lf 139103053717661) (lf 139103053717661)) (lf 115457138711704186634747966)) (node (node (lf 17044376608787) (lf 6862963506918730334248) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738222026781) (lf 8559982881516640485388) (lf 35738222026781) (lf 35738222026781)) (lf 16443613413) (lf 3211535)) (node (node (lf 12953297041) (lf 98415686582284) (lf 12953297041) (lf 12953297041)) (node (lf 12953526449) (lf 891797393983979546) (lf 12953526449) (lf 12953526449)) (lf 8523735147) (lf 3195229)) (node (node (lf 7181131821) (lf 1112511166368432188) (lf 7181131821) (lf 7181131821)) (node (lf 14966972615) (lf 1153024867290447932) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 810733699330375708))) (node (node (node (lf 148437157003270) (lf 1008908580776837178) (lf 148437157003270) (lf 148437157003270)) (node (lf 16443220149) (lf 6936768480020026228744) (lf 16443220149) (lf 16443220149)) (lf 105785658228184424395685918) (lf 70927023841401)) (node (node (lf 33537051025421) (lf 9298023798844391161900) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472891) (lf 8191201122429109239820) (lf 139101174472891) (lf 139101174472891)) (lf 9076870068535266164902) (lf 3375401)) (node (node (lf 11611218083) (lf 84667764465690) (lf 11611218083) (lf 11611218083)) (node (lf 12027736546106338197510) (lf 7305757426680649449520) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8657952873) (lf 3457383)) (node (node (lf 59927477723149) (lf 1153057307581481030) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443482325) (lf 999907975236288582) (lf 16443482325) (lf 16443482325)) (lf 1153058410315186360) (lf 963857191004717086))))))
set_option maxRecDepth 524288 in
private def p25419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4cc3e68b850d561242175c7c50f9e0edc1d684670f5a113c1758b828cbb0d7437687c50f121ee407087ad02b61972376c7890f7201840b181570f5a1ebc17580e116811a0e11481a50ad5198e2f28c82889b0afc64142c98fce1a0c3f7419784ca0b220a5c1450cfa1c5435487f7100a181417085dd055617041a587310e6a1e4c39b87910f3a17c431485110a1a150c3f88803030e1fca0a2c321064e1fdc38a880882631e843cf40cf8d3e20a2017c437026603aa016c0cf0dde033c0308b5100be2bdc5d88101005a1ea43f3402d9762033c01683b3076e01845a8813102662ee42488715005e05640af811b171a20941628823103a206422682ef103602b440a4131819e051401740cf805e00740678bb1026203f40b3812e826301845a880cf176204c4017815502c21f6a098c133095a2ee2067c02f00c22d4402f8af7020205540b3816b02c21f4c3f187db01720aa419283510e621e4c04886ed007e033a017c02f0f5e00b4098814b0f5904c601787af005a01845a8805f15ee007407e810117620544097c3fd016100be0308b5102662ee40978131138a017c57b89c1005e12b45d881010f5a05740b187ab0f760aa41a887310e5a1e4c3d0871b0f3e0a1c0cb821d0f6a08ac114855b067e198c3e8402f80c22d440998bb9025a0edc1d9802f09221c543dc82c502362e320a2c02d1002051402f8091138e01445d387d5094610a420f8425176220143ff87fd0b9a17ec1fb85f7051e0e4c20947c380be02423d4c4a3174d05163fd802d805a00bc0a287a88f8331cc36847a9805a271c3e287ab0852107c21287cd0f861f0406283eb0b9a104c2fb838f0f79197621487aa88e70314033402f805e1eb2033c3eb082500be0308b5100be2bdc1db83ad020211ca016c06116a2017c57b89c7003a019c01680fd01fe04045c68bb10c9619240a680af17860c5413c81f90bf6203440884290fad00b609689c51382054c0a3814d0fa61f8c154865d0f2e1b7c66a8081010a00bc0168ca48ddf0edc1d68ca28cbb01845a8805f15ee0edc1d686d30de201a400180eb086a11ce6518bb083c31cf43c686e080cf051c66886ef138a1fbc3f686030fca0314239846d00ce0f7432e879f0f421cb40a9814d0fc61f4c19382a906a1019e66886ef0fde1f94062847308da01845a883ad076e119c5d8843500be2bdc3f686030f5204b44e289c300ce0e94296865d0f3e1e8439681e10fc203b419c86f305a21e1416c81530dc61f8c0428323069d078666887a900be2bdc1d683b708ce2ec40308b51086a019c1d282c103c2334c63c808488e701845a883ad076e119c5d8843500be2bdc66887e70f5204b45dc814308e60ce419e80670fc21f740f083a48fcb1f9c3f783b70766122c3f2846f177133460308b5100be2bdc1db83ad01fa3342377c6ef19ab0f445d346ef825a017c57b86ef0f2a1b4466a800700d11bbe0308b51076e0eb436e86ef0102002407580e9086a0b145d88b8d0246119a66ac05f15ee01845a8812d00ce1c540a38cd280cf1d0c3a287490f2a1e5c3c286d10dbe1bcc04280810002002403381d901d1334e0308b5100be2bdc1db83ad08ce2ec4080843500da1f840ef83a48fbb01845a8805f15ee0edc1d687dd19a3119c0808bb0999f07e4666c3d7006201b463c808099971cd439b879c8e271e4c38947218f421c82664c33d0451331e0308305195933163dd87cd0d121f42125c331049532be2f282bd195d092e0ce824b045114662f285190bf1330e2ce85930b0e30f2660c5e5195d32fe0ce822899730cfc2b74c81835e0a1c64086fe8d231f9c34887ec8e2b0cec65c46c58d8a1c5213ac26304e932f62f386090ce932ee3e786930f7532e6030826d0c2a0b5a65bc731106f1e4c3c84825803a182432885d30baa02ca3c4c06104da1e2234fc69f106e1a4c412469f8d221a7c4154cb58baa1942659c6c50e691e2619782d08eff1e243bf4cb18bca173c15985f88e2f12dc27e47118f361c42363c6c70e2e0a1a380c7930e0132be2e485f88f0f1e243c348458c1216f2421c26d0bce18542de4699908621143428828845b1a64421422b84560a641164657887e03d2329c6570b52194a656c26d0c1e0b52655c5eb01820fac2084ca984da0b42653c5d30ca932961918351050e320439644238bca108a651c11d07fa118a15dc2bb03a9328608c807580be01d264fc05f04220f1c03b4c9d856a075464dc29906c932661e28c97824e01d22ffc2b90bfd22be2f288ae9163017c1e08076915f0af42ff48ad856a0aec0ba48ab840601da454c2bd0bf9106620c88ab115e105c45848a7857e17fa211c2bf0bf9106620e88ad083222a220ec41d0846229a64ac5cb0bed324e3ca87028ec71b5c384c7850ec51b0e36187089923035c0574c8f888216f2382c7970e0932360188c8b8436020a644c08318df31bc3824c87888a0eea642c52d04320792641c5c90bf51ce63ca873899031e8438b4c7f8386016263ec031010531ee1ce81e498f31b4463bc7950db931d606a82a298e71e543774c718de231be3cb86de8c571e0c3b886d88b8b11342e2862a814302840114c6d87c615ca0d0c5e903420a8a635c3c106e523c60d285008a0b141428788f098d3068427d41cf818210420dec1cf037a0a8a633c2a505b60d2a632c17f0045) (q (ReplayFast.packedGroup 6 0x6ec09c8137054533d620383a506fa1d143cb873a99e70e9c1d7846299e3132426c85bc99df0ef4676c39706e533ae1ca87d699d30474673c0d702ed334606b8cd099cb0d7c66c40bb80620d9c36586df0e76010c022808101060df405d832b0332335a671c0c9025a05ba66cc03319b133860fc806a99bf0e5c2274cdd86a6089c12e4cdb8112205266cc0350545334666880b099af1e0c02182ad1901325e1de805f011a325a66ac3e3087212b42464cd383f201b2668c01900a9331620d80428d9f1cac36749278bda249a65dc1d100b9174630585d10c9d32963138454994700ac3c1470787361c1a64cc43b0b7923c600780ee8fff1ffc1e983d518652006257868902ea19bc33482a3100222b415f86550b561744478851c8d231a442a241d383a60a8a641c6c30de91fde35b87f70d711bc63cb86f0989300840594c1787ee16f24e2c6cb0da71e5c36947d580c21f524e0c42508ad211e3098280906b035c0b747e18fc61f8215bc17302de0adc1b2482d87d616f2411c82301dd20ae0878099016920a61628a72904b006c0c747758036063237ec7750df9208e00781e8904300140f4481d8ba6201240dc395089d20663af875090130ed42b84049877a2022023c0490002011a40ac05f19312026404846090230fec1fa880490130fec1fa880688e717ac23942d384da0b4a376c4390dd9201e40283ba80cf17ac03348058a7214dc2de47078fca0b1438386f301d9200634482a30bea1aea3ffc7fd180a0f645ff47fd879e0f3460b4771895e1dc23fdc67309211fe633585708fef172432a47f5895a1fce1de8ca28fe3183c16947038e061e5439447e5873a1f923f7c0d700ad1b6e39586da8fdb03fc036475f8f2e1d7a3f5c10309461152209c5eb08251f9e16288808fcb0b140f347e3887219ac25584908fc312b41e281210872124423184670ce21f762e9864e8fb70f043ebc4dd06e5195e03080990cad1f5604c844501e91f4e012806a8f5f17ac2f384948f5717ac2f3848a8f530eac1d3879f89e615ba3c1c02500891bce3c286f28ee319ac2484765806e0e441c4470d87560e9c279856a85d7046c17546998402095a315c62b00d91a461ff87648d130d5c1b082a28cef09c413780228cbb13cc1c783888bf71dc438645178eae1d9c1f3839b08a5124e2498517093a128c6244517892630b424c8c348927127c25484a51849123e0e980db00b5113e1de83fd06e10ffe3b88782869f0f0403d42d189260ebc24742c981861042140c5e70ced069e04c80228297180c2ef86810aca197a0a4c06104da0b42067c01d01fa0b24067827901b202ba067c2c905b2052406781a70cfa0a043fc8807028a0d3c39687a10f3e0ffc0a588090bbe180c32f855b0aca19721ffc149019e03f402f83fe8503069c067869101fa052402f828107ff05c40b980d701210a0625784b1050204040998ba88503017c116c13315dd069e0678691029200b411687a901c2069c38a881910461a4c41041a78d32069c415867f105908b616480fd003a17942fd82810b9a02d20d3c6890d26211a067c2c9029203f4067827d00c2007418e80af067203440a140cf859203f40a48061027e033c2d785a905020b5c18e40cf827a04fc0a4822d029a05540d380cf0d7600b20d3c01d01fa02bc13585e5054617ec2f281490bfa017c048801f002e06fc02d85170d6e069c335822a845b017c1ff812d01fa052411685e50bf612bc0bb80c901ae1f3c3e2844f15da2a145ce8029004a0f4439ac0810dbb010c34fc6dd0f2a1b22116c12d029208b401684af0d7508b60a48735019f033c34f822d10691cd60a487aa87ff03f41db83ad08ce12b41d683b701fa11a41ff8467025a052403084b102aa00b43d7814305360d0439a47af805a052415085fb0f551eb6147828b02851eae3d4815519761f323d4c7f9100e1a4c40246ed895a119a348c0fd0592052434886ed063e018400e80af01ae29b401480c903da017c3a68ad48f2300a43a6c06b0da61e5c36580428e6b17ec66246ed84fa0b22355c74d07491a4602f806115aa00740128a6d04fa3242175c27d06390b2607e83b7075a0b2417583fd08d10bce03583e70db61cac3ab42c9875a0edc07e805f0d2211a42338149003a12b4258802d05920bcc4ca8b8502660ffc65d87af0f9a05442fd82b3015d0bce0a4806100be03fc4ab8aef058a04cc35582f3100e0b4441146ab80c21fe440c82d186720b42164c05f0d220eb407e83b708ce12b40a48155059203fc57781330ff20bcc40342c9875a0edc233816702aa12c401684ad08d2052400e8995170a04cc05783ff0ff2201c3498805056617ea0a4c3b7075a017c0a4816b02be119c37682c905d61a46348810302022b9a348caed01fe2e0a175c06100be0baa164c6ed0f1205240a9816502be05ac3f387d30fc20b2401686910d5610a43f546918fb61f9c1db8061076612443f78475170a0b145a442c98fda19f434882c905720cd41b246ef8bca17ea376c14902be059437741498f9e05240b181690dda1bbe00e827d015d05263e78149005a1a543e246cd8f1a1b32348c6910fd5197611587f485d72d0456a8105168d05261ae878907720eb402f87cf0f721bb417581490cba0b9c17487b70f66084c0c5854e8cbb1ebc1ae86ed076e01841d98b410cba) (ReplayFast.packedGroup 6 0xda65ed86d102d22f541688ceb178e200438d836906d6004c63b86d90d8607e44e689d10c3e18942d287271a7e2a4441a8d070a820cac0808d3c9a7f00dc1c8865d17b2163c5c087c9811e31fa2a0cbdb0a821b440b48bd505a2200438d8c7703f2018c01f8d07106a0cac69f8b810122163c3e484dd17b134fe4e889cd06d20dac30f86250b4a1c9c00880130da231cc36c86c31a662f5c0178d3d832e07a2675c16917aa1b441b3871b100310bc21a8b550f1b041c68e42d197b62f742be8b810aee2f640fc82d10fa62a442bcc08f03a2035c1ca805c85a32f6c5ee857917be14a40b48bd519d60b4469f8a91006e1e345e342d199d62f6c5ee857d170215e45ef83630aee2f640b489cf13a635045488037011e34f401a803307ca200425782d10fee16dc2094ceb97b62f742be8b810af22f7c2bb8bd90a5205a45ea8ceb1a7e2a4404781d10f1a2f1c1c980588f1b1b4439c836700621c6c217843117ae12bc3c64ceb97b62f742bb8bd9074e35046758a909a832f7469fc6d118ee342269ec08f03a209721c0c57505a2139c20183809a7703f43ea4d338c4234cc2578bde9a5b05ec0114c7d825a05a45ed86d118ee34b463e4d39886a03b2697c3f90b7934b60968c77106a2f54697810116aa14ac6964d2f825a31dc41a852b1a5d34de1b1825c9a03041c68044e589a213942de4d35888a1dc2699c61d0c422f7c1b18d318cd61ada06ac0d5037534be0968d2716aa34b604789cf13a604ec09c813717ae06ec218871b06ce2f1c695c03707220162693cc73086a349c0754d2998e610d40778d2780221c6a692c4e906fd348e01480429a43070c02a4d1f858207a23eac1010faa2d5268ec09901e933961a98ce49a372a4468cc02500d105a60b483db17ae345e2568d1588721fca633c0d700a90d7e1de83fd06ed05a65ed835f09622f7c2c98b8103f2162c5ec84ad17ae05a40ab815102aa04b463386df0dc21b4c39e87d31522074402e8393178e339e20387a098cf20d40e8825d00ba08541c9808700622f1a1afcbdb19ce319c6738169023a2f6c0fc87d306be2a42673c169023a2f6c3688c7719cd344e295871a9a230e3c2274ce7825a20d41af8c7d98fa2e023cfc3e10f3d0d7e4e789d3011e339c0a7835306c60d7c66c8bdf0b162f640e8805499cf023c6734d0d8026079241aca910e8b00a40404169823a2f6c4e789d30e8a20d42588bdf0b1615e42c98bd917ba2e040fc87d31522023c0e88cdd1a2203740b480d51a193446047816d1a1f339402a4d0383fa1f4a41ac83518cf2e040fe858f0fa62f6440d8a90906b07e43e988351521207606880d905451d1608e8bdb0da231dc3a2881d09622f7c2c5857917b22f742568bd7092e319c6814d0d8546089412e4cd787c20e1a633c133086e11ec2018407178e0f84279838d004e020240ecbdb103a15f45ee859317be1cdc5eb811d0da207e436c86c319ae319a685c4cb09de12f266bcc7719ad20765ed811d103a340e32b8b54903b342c5c086d1103a20d60478834903b1ce463b89cf13a62a440148081010604cc10a8bd708721cdc1f18bdf091a340c2c58bc717b213cc20587a90ade1bb440e84629a172e043688c7717ba15e45ef836302e6023c5488d09805208840414d078052020a682c0f716a9340e21c878c9a0302640584cd7826631f264ac06b0002020a63ec2170109319e5aa843f01ee0b04455c52b0fff085c0f347fd8c2a0cec16947fb843614623f8c133005e002404047e3804202ba073c0e70e3507362798388837706ec0e682a28f4300c41be479b80521b4463b80828f33020c00581e48f2f0ef41b9479598ee1e4e10b85188f1b1234201837c8f1700a43c2c21701051dee0128cd68ee30f8c3b8466187c61fea2f8c05f11551076214841c89d7178427544ed8bc213b22eec5dd0be1177e2ef86608ccb177c332465f8bbe197a1c0c36707010dee1b3837a86ff0d9c1bf427384c609ca1bec36706f91de61908c668ed309b43f8475b8ffe0f2c3fe465d87c2197239bc3e30fc51c9e39b87268dd71e4c375472b8f261dea385c72b0e151bde39586f68dcf1cac373471f8f2e1c7a00ac79700291afe3cd86be8eb31e6c3cc474b8f361de2391c79b0e4502563d080948df31e8437c47498f0a1d6a360c78d0d811d1e3c687588e7b1e3439e471b8f2a1c6a35ec7950d791d163ca87688b4b1e2c2d243a58e920e923a1c74707491c7e3a283a48e3b1d2c1d2471b8e860e92143c71f050d1c6638e82868dd71c6c14346e98e320a1a04ac6e901291afe3758094802b1afc00a46c18d82005235ec6bd002914661eb8c7c889b1794226434f80be0d3a0a5c32d02950b261f782c8857b0af428c47178bd21c5a453c5e5114d31a62f28c948bff17942ff48a98bca22a207bc06101ed03ce03080f281f3018407c40fb80c203ea33ac5e70ce90b5e13682d685ab09b416a467b8bce19ea07ac06101e901e602f807880f7017c03d407380be01ca2fec5e50bf917e62f285f88bef17942fb46798bce19e227ec5e909f914062f4850089ff17a463444fb8bd213ea20ac5e909fd01de02f8076839f17ac0e7440f8bd6103a208c5eb08210c962f58414828b0c940a2476f8f0a1dba67fc2a301b209ec0574cfd877a0fec67dc4e506ed33e61f083ba993310f464c4cf7839a))) (q (ReplayFast.packedGroup 6 0x1f540364d9f83d605a45ecc08f09c608140e1818f0036319a5aac73d0ec11f5608087d502762d524e9c40706f9273e0f5839102d22f6c4e789d317b20d7c06b83fd0a8e00740584bd983d62f1c01883d7075e2f643fa83e497b30ebc5e38169077e2f645ed89cf13a60f8c5eb840706fa1cfc3a48da11b3e0fcc1bb846901ae133426f86330162026c2de4da1978e2f5c2038169077e2f645ed846708c6191431f83f50bee2f7c20785ed093e24ba6cfc497096210ac2f68bde9b3b13541af4d9b877e0eea6ccc52d0e3d365e1ed8d069b2b06a402241eb83d636426c9c3bf09aa0dca6c8c1691ae70efc6b94d8187b636026c7c17d09e212f26c6c2b30ddd362e04d83f09b1300840c74d53842e354c28c4d1b86fe078428c41eb9a360e3c0f549c58fa627143c14d53804a1b7c3698bdd83e201aa2a3c3bf099a137c1b68c9908d2151c1dd41eb9a362f640f58afa9523111c2de41eb952200a40b483bf004a138c0f58bdd1b062e040d680450d961b4c6c241eb82d20efc271837700522f6c4e789d307ba088468386df0dc21c143668783035206b45c0820507fa0fe42008195031e2f54053817902fa16f46a9852d0a6a04040f5855716aa0b0430680f89b0f191464c83ba9b0b07c43e94d838a6208142a94d1b9a362bea6c0c133010135fe3688d7d98ee342268dc169077e2f1c54884e31a362f74298855303da08143e98b810f2a1b4268dc169178e0f5c548802b17b635ec5ea82211a0e346c37081010e7a2d541be840717ae04ec3ea4d7b89c60d7a5edc11917b535e620f84529ab306ec02a4bdb9ab205a45ed8d75178d35de1e1863f0a9d1e6636c86d10d8631dc3cc4d75877e0e446b9c4e306e535c60478d5181ae35125edcafb17b603f46b78d51170135be3c98d6d8dbe1b4c0364d5182d23564047820509c635426acc1191ab135ae046820b116135a622b861d0a9d3596368806e9ab335946ac8a9115f600945ed80fd02d201bc36a86cd00522bec1df82051702138c1b9838f0f0606b45ec4d659aca2f1a6b3c4e306ed35960b48d5915222bec0128bdb01fa01bc3688c770f2608145c04d638ade139c1bf4d61896e13ea6afc6a30ca134261ee8d089abb0e9c1d885529ab32bec0b483bf17b6138c6ac83769ab70fac2084d599522009407e802900de1b543668783035202b40ca42d187ba0b425edc11917b5355e29885529a4f349c3ae4d55886a03ba687c25b19ba097c1128d0f18eb037463a4d3b886234ea6a6c6db00d12f6e0b48d4d0a620efc0f68bda9a9b2bec5ee8d4d01fa0f740f882211702023c68d4d5387ba0efc27183730722088468d4d4d97ba2bec6a68afb07ba05a40f680fd0442138c68d8d518386063c0ca801b0152015268dca910f36346a6a7c47b0ede1cfa6a6c1f11701352e39d86d300d135262e986509a7b0efc5edc4e30aa520d61df85a589aa154a0b4c5a502d22bec6a483db17ae0f5c5e383dd17ba02345c08d3d07922f6c2c9858f106a2f7c5ec815502a619ac27987f70a7215aa6a2c391006e015a393c7710cd61c9a245c66b0915273663b80808dc71bcc37180808b4b27346a28d4b17b605a457d83c11a9202340a3808917022a442d280291a19352e21a843116aa04ec5eb4d4982d22bec6a3c3c11941351669e8bd49a8704841e2807a9a7b05a457d8c9717022f6c1af84dd1a7934fe0448d3e9a83023469fc20300e53416279838499d7022465049cd82d22bec1e08ceb17b6273403a807b011a02240f68b81152200a46824d3b8932114a643c3e3190d34166868c89085e10d41608d049a670ed43b84cab99560e1a675cceb02d22bec5ed8bd519b60f140908a910fc22f5c0148d3b011a2e042d28d331a1b085c68686df010534f62c78bd89a1b1c1429582171a1a1c7a69dc169102a2bea699c3c50b4a00a4217843716aa03dc1608c89842e322445547e187c61f82675cceb17b9342e63681e499d705a457d8bdb0afa2e0404689cd00e931f666c805498db1c2c35549d1838a097a03ac3c100e927360b4811915f516960f6807a85a300a4645416997b605a45ea82d1139a0f745ee81f9025a0e741cd83d707b62f1c5eb813b16aa040403686d10b4a31dc6398b8101d6164c2c7800917be2f6403f866b09e6085463649cd85a205a45ea8bdb03f227341ed806d1a762f5a4e6cbdb05a205a45ea83dd17ba0f241ce839b07ae0f6c5e38bd7106a2e0469d85a4906b164c2c78bdf17b219ac3b884f30e4f0ed42b545a58dae1c2436a86cd0db20ffc0fc8d330a8a115c1f985a5097e0e441ba45a59522009401485a486d3040403642d197b605a45ea81f906d20b444e789d30fa601b454880fd0202035c5aa8139026e02643938b810b1e2f641ca81cb19fe00d402d472781ae06ec0478055006a33fa1b4cc7d05a30b445ed816917aa07e44e789d306d21f4c54880d700da03f408087d516aa347404c83b5088e112405880af0bb216f441a8b81011e1c9c259816e906b163c5ec880182fa342a393c08f06c605b2312c0190036336413d81910c3f0db4059436997b614ac1b4417586c6023c0ba43698dae1c2436a86cd0db20ffc3688bdb02d22f540fc8ceb178e200438d8007001a0da42a285a507e6115c22880fd0faa12645eb45a5897e15045ec837507220dac5484541871e0dd21b5c50f0089) (q (ReplayFast.packedGroup 6 0x190c23247f198e631dc1ed87f0898f131c64c4e438186008a720c4ef0add38fe27b838c9c7b0ed41d785e90bce15d231dc63b0bae1192497c02900fd24b61da83af125717a42f3856a925300a4022442580720e2220fc085083b31c4017441988321074212841f083624b2212c92b084a24ba20ec427083a108449447178a261c5a71dccd900b538e60e58090891b04b42464e378da2338271ac101086a03aa719c76308a538c63a88e2c9c5f10c41e6871e88d700c41bf446588ca0ea42354e2d89460f9a70ec6d318ee38740344e2b805e000c034447d8cb611f2714c44502761232713c0250052341c040878300860cac05c823303321dea712c74f07cd036e06d827984f202ba711c6d30ea238861e883e69ab3023c6ac4e1f8db21b940358e1d8002020270dc52b03d11566015837c80ef0f1c03b451b8a3622a22a8c5510756156270cc1a509f5385e22280f69c23182c30683ba865b0cb432f4e0f8036064a700c21903cd37fe1c98037039937be1de83ba9a3f0f1465bc12108c52bf635c86b70b9222a256bc607032d2786301865e93ab14c42aa49cd8c120a024e5c133086e37bc04049c988720f8c1dd499386ce380233dc3410cf5022e0458d1c931f368c07a4943876a154a4a0c3b508c51dfe2ee8cb706951d1e255819a8e3314d4299842d880234ba105c20b09aa10b22f7c4450a8f043c68e452f89ba07141bb8203032a02b403d44ed8db6145a245c0251c190a1e6ff83e6812b02541438e0514fd10b603d837708be1562143c09502d20f441cb82871c0a2dfa143c16900560d9c2818e05131e26444ca899309160f9c3a7875318ee1ce43a3808301020df41bf821d043e088409680bd080e139c5c58b8507c6151c3938b83171a0a1c06685ef085a0fcc7084287850e1c6437e877f026a13b421a852f0e35122e24b84a3093a2e0c68a8b8483370f8c2454179939a1b2204ac16907a20e5c04a8a5b151e29fc1b381791282250c1f38751033629bc08380990fea2a64410c4d506ee10041fc82051bc11fd638286d30a5607e438f806b085e001468f80f883371d7c0728a9909aa0d7c1bb8a9307e6040421a845281cb1c14369852b03f21c7c036806b01ca20820bcc497094612745498d15152902560b4839707a2025457c89cb13922dfc012817907ce1d44369806b03da07e45e784d5106a15640e2819506ee182c29982831a5d05e624b84a3093a2f2468a8bca812b00ac0b483d1072e02540bc819b07cd10161d2870908a1066e1b3874f0e720df42038aff03361c6c202852b07e62c0c26a8376833710bc0cd8ad70813041c09d8d1c880b1d443af874f06ce1c6c293852b160613542a7835f0c3a114457e419b885e10d43fa8afc82f3125c251849d15fa345457f409582d20f441cb802500560d9c2818e0900d201ac07e81ed03f22754251810107ce1d443a787530e721b341be837f1946010c204840509ce06a40cd80c9055a06bc37f8095013202c46cf80af06da0fe4135817913af37844bcc5e50a3905e6015874f0e720df42f189e11c1d02565ac897909aa063c04a81790029275670b84d506be0ddc4eb89d51bc9385e6d98be48d831b0436a4e1589aa355a709c63f0962119c1da854e9c2313741bb4e0f80561d3c3a98c770e721b34683808106fa087410f80bd0ef538360358e098da638243a883e69c1714d429983fb182d382601586d10daa1ce43668043083e0df2703c36304bd380e1e88e0307cd1d5e37387569c0b02346504e038e9e31dc3a24e019a4a14a43a14dff8d9e1d5a35fc6bf0dd137f631f84609b5b138c6d64cef89c633ba6fdc73d0ea537e621a871e897312e425b802307160e241ef82c889eb13d41514df78032016a6fac18b016d37ce0f983d7191137c629885709bdf1b9c3554ded838e06dc6328097054537ae1c787da9bd30b4c30b83ba9bcf18742ab4d9987aa36626f2c4011bc70fe46f0cbc70aa5377e22184411b89377622183ba9bb700c41eb80808e871cf43a14dd99056062c1a74dd78a561c7a6c9c3951b251746335856a8a8f017c22783fd06be10e4093846308d2151c1dd84ab0ba137560878d40900f0f844034dd3842e078a6e8c52b03e607926e7c2171b9b14ac0f24bdb81f22f6c07a4c8b87ba322a6e5c2210a31372623384630ba6182c2de408b867203e203bc08b041601da6e3c449088e371626684df0b79105e20b837c9b8713740c84dc18722113a5c0c531170136fe0968d1c83a706fc0e94dbd87b21c6a1f7c3ef082536ee0898db9813203e26dbc6cb0da634626dac09b08160fc26d9c4dd06bd07ae1df81ea9b630ea422484471b5f13941bb4d2587aa34926d6c205032936ae00d81909b5304b40404da780760a8a63cc08118f201a26d2c531190f01846434da388d203e45edc3390ed107ae2718d82839b0f840e6416982d22f6c0f58d91878e084403d4d8d8a6233e203cc3c7011a082c03c41eb83d6364265dc5cf1b191f560478cba83d707ac1ca87d497ab101c5ea408587b604cc0424da180c2026405781810045367e05785d901611f560b487d51ae52f5e258846697ab0f54274837a978f14d429985bc97030f0c2a94afb81ae34824e7c37f042a139c2b747d583d62bec1c88bc7139e367c5c08bd500620f5c5ed82170a321b7c37086d30e7a0df42038bd703e2) (ReplayFast.packedGroup 6 0x1b14098879d13c215f43144145828e207c0aa806100be203c1178789195a3a94413883f10260bc411a814502932b9c0fc8b88828b051c40f822f0f12209c4078ea5102608d40308cad107e0bc40a481450e2a210433e824f102e0a941a5872d0262052a127c147103e08bc3c4801f0566063a117c147103e1c54420867d05b2093c118835b104e0c9c1818cc7107e0acc40582a706961cb409889e10ab60c3419b822f0ac2069441d430d8606051c40f824f06b60964159c147103e331c38a86b50b9e07141594303828e207c38a88410f8e093c1ad8827064e08c416c867d102e0a941a587310e5a1c4c0988303049a204c2b2832d0b4209d2181c231104e1c5442083270cfa205c152834b0e621c4c03082750b8e20fc30782d7066e0962127c80f003e064c6638eab0606209c3f480cf047e08d44058813033a0cdc11441478f8e05540a388270bbe0c344078605049e1712302c7c702aa051c41385df061a0c4e00f818f06261f0a186c05f04a60c322efc147104e05543e3805f1d7e094c1ae82128a37173428d42738e621c4c1394429885220f20a3c147003e063c189880f0f8e1f0c12685c583b2204a189c7c700a620ba0a3c1550f8e017c0a385df06261cc438085c50426324c11882510492202c40982a703321ab40d7883d0a063aca2e2c7c702aa051c2ef83130e621c4c41b87010e4220fc302872f0eb20b0433e860704620944124880b10260a9c0cc8723107a1aa441985c510621734754850305660aa615488168e47170428885dc8e431a8c41e82ab0d5a0c5476188168d5b017c109823104a2092440588130a2206640d745df85c20b6c16f883f102e1fa435286a3015220cc762883c86270c84160867d00be007c0a682130d5a177c189881703221de411e8813067e32fa356c05f0cfa05341098315102e0a941a6460786a20c543518817107a0a947614351907e0d442efc3450fd2033c18e82451d990d461898817054a0aa62e38274829b08c4128834b054e202a0a3c7c70cfa21041a887a719661e8c3918345029a1fa40b088330d6e0c5c0a3414d86420b7c0a641558cfa1f1c1dc83ad00c2153c2a98641195a207c0aa883d1d821a8c3568827108220cc19081470fd20b7c1a887a30f4e1c8c659814d95ae0d3407082a9100605343ec43518c0e0c8475d865f1026156c124822a828f0184656881f0c0e0c843e38159028e1f6440182a908ea177c3d38cb306a20d3412282db1016061440b415580c20ee41d6854f0c8232b440f85530cfa1f1c765882702aa1fa40b081591d8d055619082ab05be0d34398872d0e2620dc3908155032e168413a85dd102e1444766c185101505563e380e1100605540a68ec69d970ee41d6854f0d6220cc3e381651d893b260b581651d8f20cc762c4290fb1332e15585c105c218141a68ccb0c5116a60308ca905aa0a2c2d485fc9d87170c13a4ec18d5e0ae433144278fb2109c4184ebf803e064a75ec2ef103e0c2441f4ebb8aca1a34303832c9d4b01847524eb9866e0b5a73ec13317e1399619b85709ab3007c65d88af032108b6030805f045a2b52649c05f003e064c732819091e304f409f8d58861301841848cac83cf324c63981e703c60e8c47847c1886a39f43e0806c9d6f190c233412f803a04ba6dbc025005236dc0224eb5842a0962186c30d04253ace2e782b3856617f2758c3d7139d3abe18a84689d5b085412e4eab85f61e22754c701035d3a9e09886fe9d4b0cdc6544ea3828e1dc2750c64b0aa93a7e00680829adf07c46b74e9d8bda225a74dc5cd084519be337813f09213a660f08d248ee71b9c3b94c83886a0b147428c831c0104ae09583469d2f07ec72ac10500d919263a78c770f1508e632485bc80ff0f6c72a4041808208e403f4347841a01ea17bc34705ed38062968e009d2b1d3c63b8dca9d2700c46924e91858a14b4694481990321152747c08f01ae01540138083010208540968ce504ae05b40f680fd00d93a36251888c9d17035c02e4e89825a03240b846f5825a03240b642f78c460bda1d0c35d023605da1cfc39f00220e8474282c50dea1b0c0f44e87823e081c0394e85858a040c0774137813a04dc07a4e83823e01ca740c27d031939fe08d835d063d39f608080ea9cf71d8c0364e798386023c12f49438752250a73bc27d03220084137817b19fd39d664f81611b2112361eb848c9ce7135c1e382111aad273e0188c770e72273c041471d831e06540be827f0b791bce29581f7058a0e9438e86f30d8603bc0078e1a9ce300ac2038d4f06f939be25483e69cdb0e541b9448d8e7231dc01887a10102100c246437f80560dfa6a6c4d70aa11d9e22a8d4d0ecd1f5e1c787d69bfb10e42558dfc9c6738cc0364e6b871e35ca6d3c025050d00e601c8da69cd30f041b84e6781fe1fc2732c2510425398e3aa83e69a0b0f84682428780520f4414380428e9b00a4012874c9cc302cc72fc021032139761de83769cb70f5c3d04e598b12318a72bc43f0f19395609987449ca704a405b40a38146008a728c5950b222e32727c4110831393610289d482f300a40bc804491ff07e40fa8bf291ef0f3447ac49d07cd23ce47988ff11ee0b6c47d48f391e623e417388f491e70b8417788f29c9704741fe80b49c930f4404146dd80521b740414e4784d609c405a4e458246)))) (q (q (ReplayFast.packedGroup 6 0x65427181f9149d033e03d89bb00e625c41018263019e1b4c3e9806d12a615cc51a810513ce023c13e88668ae7113c1af839509c6291c2c68a4e85f313741ba40cf8ea20f441f384970946127451a8d15148101ee03d859b148d01ee03d8a4f019e0efc10185a4819f0f44039897104ca149c10b81f10ffe1b0c36c86e5192901ee039897103fa0f44132857319121b0c00080ce80e7080c03989bb023201ec5278595144101ce1018119011a01ca101c59f137607b41328267040625c417c8a350b42279c1028a4f1c361b0c51086d907a201b470f87ed01fa04b432b898c8b530e441b945a18b3e08044dd42f98b3e26ec101897103da09941338201040a279c5278e1b0e06099413181050c4e0be22cfc1ed0ae61b0c36c859f000216845ee89708b4328841088595149d167e0f685730d861b943c283d1144115ce13282671ba50e66134826718ee1af41cc80808a930f2c1bf41bb82160b2c09c80f281ab06ec02b80d500b106ee01a803318ea06ec02e440f8276111408580f4862300c41eb8e99191901260248bde84a30afc377404984a22a740248b8d1ca2166c1888bf88093094454e89ed13d6023c0248bf51b260e540e88bf90faa01642bd80dd17f6337466c404980921d441e883e70e761b7c1288a9d0b0216345fd8bf91ae214c45e980310a321e842358081042a139c238856f07c62fc2154c751055501261548be900920ff4159840e8093094454e80d700910c466c98bf480930aa45f48251153a070c1288a9d011e35145e9803113da27ac02a805d002e33941ca8bf500921d3c39c83111a4a2fea024c251153a0ef404783d113da27ac47b83e70b022fc42c6849717f610e412f8bf913920f8c2a4804885530aa4155c3d11c590aa6369874f05562e34154858917f50aa63698251153a1d3c1558b8d18ee15cc5e98dff055115ce3c98b8c855731dc1288a9d05562c1c4f689eb07a2070c747456d998a0df2245c3cd09360f9a226c55112862f6a214c3c5024e026421f8da30a8d109e10885568553166c5fa4251884e05a412882a917f20234728442784a222c410181690552103a210c6130ad5103e7288bf8881321242108892869717342fb425185522fe4583802519c205a41548bf908122f4c369875106960f441f384a304a11026583802502d20f2c70682a903f22fe21a8c1f9069b0f2c245434b871e16345fa433f86ce10c41e9871a866f0e3c04a42a982d235ec5f482a917a60f2c01584a307ce1d443a786d30e7208bc5f882ab160e34640808b5d064711142044313877e0dda188c739062208bc5f84311887212b41f1848c860700ac11742a99af62fa40b4830307920f7c5f8849b07ce0c0c01483df075e0f243a78c77055202045ae812d0f190c3622983cd06131c24731430386060aac58343039af62fa40b4830309460efc4f689eb004a0acc1fc8401178e0eec711806b1a3207b40808b5d089219446e28556860f1b543668928860705a402f8061160e2d7417ec3d105cb040416ccd190da638c2159c3bf1acd0abe1c88370855704645ef8d411ca236445fc42a997e239f4153c3db010109d610b8c7b0f090956018899284a70fac2074251889e2fa2127c573076215b203dc3c700f5093604c80f2847b00ec696422f87a6274a0a6c2af0bb9052e1dc83b30d0608aa0a2c62b0a89033e36c806a81530ee41d6801f07661f1c0a280a9101e052c067883d029a202c12a824d104e154c409869d03b2207c38a8193108215c46638565107e150c631415584fa064a0a6c0a9003e06a40c7414b81520c4c3e340cf8152051400f8cbb032502a60a280a902aa209c117883d029a20fc349802d049e033c40f8321047a204c115855b02961e944f08841067e08a40a3819d1015052e054814b02aa209c117883d029a20fc349805f049e084c067871306a1093e0a683b9075a153a0a6c14b045e20f40aa882705560514054814d030a205c76187110e5e0c2440f83210d3a0d32117c145015232ec3e3805f003e064471c8d5882ab02a40a283b9075a017c0aa822f107a3b0415c86ef0b9a093c2a78212849f007418880b4845f3b243e34155828a1f1c65d8ec91079052e0a287c705b2052c413815f0f1205ac0b287e9103e20cc3ec82e5102e32ec214414b815205140a588171976061441e814d828e202a0a5c2db1d79051e122869d005902a60a287c704a6209c0a3883f0612207c0a582db05be205c3f48cbb015202b4213883c82971f1c12988270492204c191825110160a9c118814b02aa20f4288869d06960534398853b0e021ab20aac7c704a2051400f8cbb03210536191834b0e6608843c3859e8297051c41f87c704a6209c1248813064609444058231028a007418a8317102e052c41e844d015d052e15385110b861a743bf41478f8e094c413824910260c8c128880b054e08c40a28697028e0d2c3988713106e1c8c41e8cbb0551051e1dc87c7075a18742a78253104e094440582a70492204c0a282d905c20bbc40f88170e2a32ec420883d02963a9c35641458f8e19f40aa8147103e1c544208145061220fc067823104a2094c124880b104e204c35a82a703320c9c0a587a50f4e1c04659814d05b216a428181ae819f1c544208309107e180c02f821305b20bf41838301104e1fa440b8327019e0a942e382750e1e) (q (ReplayFast.packedGroup 6 0x3fc0828b729acb2d640808be49ab307046c44d418b2e01220e0c1c1036a0a8a69ac13905961da2696c1f517c934963e08b6a9a430f44737425b925208540d4825a9a2b04043f8425b84b205ac12d40f98132041c07c4c49804231240ac80b49a170e6c1ce882280f710e408e807a99f3046c1ac817699cf0f2c7044ccb876a11a2631c0d718c52f7e0478bde998f140428e4cc5813232fe08380ae9973135c5ae4cb38c960f0c2ab46c9842a06a412c41dd8e9e39ba06fc029008a1b3c0bc80df01c60774355447d87ba10dc099847c81bf00a40bc804501be1b224e7c3d707c6273a291c1111a390d6e2f485e50a45097e1ad825e992b09ac137818c8ac714642b1846a992706a46db4c8d8d9e348a374c4ab1a610b0e16186e899130b1470d800f01d1320e1ad82589077169c2d885e7107531fe08280ff16c92fc60838bf084ef080413b469986b21a62208c4f31a0a10942b58203082216dc1404c7b84020962638c5b70c992bee0478afa98c73394690473580521cd262ec5e7049d2fee218845097f331dc3668e2697eb09f45f44a4f8fa61b4c5274bf1813233fa5f4c7e31d012f7e08e8cd08fab035c3ea4bdb82d216440244bd3806e31fa5c6c5e50bce1ae25aec2010b85088e1ee80290da21b5463b86cd0102020c1118042817f02fc0bb446596ba119205fc0bf02e52d7674d86ba8eff08043bf492f806e1fba0e6c3e109e60734212892f03792c1e11087998f3201aa005c06b0db21b443618c7700152b5e3708a9d8e7a1862005c00b01052a4633d817089b7136c2ea8194839b0f8427981cd0a46109401d85f5054624be113866d049d1dee0968215125d088e05c832b04461dea0f3c2c501fe079c6b24a4f80521b2c36f87831a0e06a475647c184fa1f022b6c02b0ad9279e4f38410909312fc42447a7858a079a3b4c10d0f4d0bfe19782ff0ed1291e08e846490cb08ec4324a4182fa008a2afc55f08f1002e0058dcc8cc312b421c8660946b15f46154a21858a38024fdc2c10c3a0c724f6c00f1a1527ae4028ddc93cf0fac05849e18b1231624e9c58918a1272e2c68bb2937737ec11749938b1a2eaa4c6c185016d074e0e98c7500b91c8e313810308a9037606e872292f30cc41b249718e720c0a0e7c3eb039e02ba4a9c57d156919e619a8678926f15ec5d748e18af62a2a455c4311bad185e30b82d4912713e41c64315862a02da433c17d097921261f98e608c3719c430d4841804202d241fc0b50042064a41ec10f1b7120ee32a86b4906f10dc37948338b1e15f461c48318afa2c7a417cdff0b1e2c6a415c26b04de0642413c20d1d0502ce138826b0165034e5dd85811781025e06980970161207e2ce8b3c902f071c0db82a2847f044407c4235847e08d447048138b2a1fa2407c58d15e237fc3f6480b886a040c37948038b1a15ec5de48018b1a16445df47ff8b1213d62cd8c5c891f0e4c24784f507111fb62bd8af48fd3163457847df8fbe162459d47df8b2a37fc3ecc59b16691f1e010818c8f8709f472944299056043c1e2843f1a863abc21447c18132044405747a7887e03da3d1c10f04990e661e283988f4310fc6dd479d804e36544124787886a040422a477f84fa046c18fc359063d1de61d483b50aa91d661e783cb1551168610485a08e6717a41c64731886214b46de4277838209da397c3cf0796303a396c43508622d9a393c27104da03e2391c1c700a91c8604c811104fa02d238ac44915211c4e2d882d684ef09dc0ca47118636042c16b40c58bd60314151470f8bd225e2364c6bd0d911c0e1e1864b02461bb206ac08f01a909561ea82548b67040c748427385c609ca25cc5b309711c061ed89ca8ddf0f4464a46c583de320a360c1010f811a4e3498cca8d5b0f4c73846a98786384a341cdd90b9519be0188df28caf0f8c393462b886a3a12314c4af0cdd0e7e009839e8c330f5c673461383fe1fb2105c3c7041514be1e0852e8b4b08142d2460783e622aa302c08d1d0d11ae1eb846a8bbf0f8471f45dd896239122e7c13b1a6904ae1e2812a8b970f041bb45c78a6e2002164c5eb05910af62e582bc8b8b192c1e182090aa9170e13e81948b43192c2a8427f8b7a09fc0c9457398e203c228ac3c31d4111ee047835904bd0e6621f8cf884f310fc086846684cb10c423d426381ae041c6d0805a84c3035c6804203997215aa00ac0151441044e25b851509fd019640e8278802b005451a83d100ca1d3c49b826100e701cc067c3bd07fa1fcc21d843d1b5d01ce24b83e680cb005451a83bd07fa01944c68113013210fc68e80b102a2118a032c015146a0ff41de807312e201944a98029004a0e64099811d148210e403dc4ad08c5019600a8a35019e01cc4b8826904ce370403d89fb00ca0d9c01886bc80f731cc00a8a3500f626ec13482650fe203a4520812d011e047406b84ad02dd0056067807312e200540fa89e6802b0f4400a86df040601cc4b8807b1376033c2b98953005202040968025023609f4134826704c6168403487df0d81168613e893704c204044c680991a3a09340dd80af0c32111c068881d09ca06d473b4015819e01ec4dd807312e2080c49b826904c2099c369857312a600a40128d19002a03f4080810506ce26344f389fb00c202640dd859f84fa08f440e80ae8ae7070c0fa89e704fa) (ReplayFast.packedGroup 6 0x35ca2f8cb07170a05a45f6859100920d8c2f849d183da22c40fc8afe8be32a545838b8517da05a42c68beb07a217c457f8a4f03da27422f8cb070be22e125ebc59b02d12c1e54a8b0717ae2bfa5efc57b02d12f5e0b480250b3616545f58bed03e201ac7358bd399ce2f2a583c1690b2a327c5f64a538422154a525c20304512926634834b06ed1e4601281f90f2128f60fc8b06947710946ad4181806e0e44011818100b528c630782d6945b035c08d816c93eb078472d49d5886a12644ddc13310ed24d634e893492431a1c3468681124124d634b8934915b1eb4456442987fa10a211fc449047d26264dd83e6930f12741f38dfb0c3125b631f8bd6929f020c3b9847892630f8c2b7400b83fa085c005491f89463a541f345638dbe1cec2b142238da231dc16882228def1bdc355491b8dae1c246b44811895e34c23fac8110fe90cc62b58571034a0cc4114490b8c82275227ec1011a31045608a834689770f0c6fe41a3834612ec27e462587fa2f7a06ac0d501ae2bec0e1862490f30464411487787b6101c6a78e5a9047022403a46a190461a8448d868d12611a8634586a11245208e34e869b0d0e247a3fcc533097911ce21c819b08e61cda3fac3bd1391121e6d5805a8907121c24183ba8e4f138c0c7470b820201a2153c029054d1bde37b870b104503ce07987268f670e445e94727816615ec2c685b9149103ce07980b30b2216342dc8a4a81e716e407940e78a56001400380e71c3503861e880e50dbe14ac0fc8ce100da00140008007010203840718c6d1c3516e60e28dc281e703cc3a880b304e216e439387578da60f440fc8ce100da001c07e87f48e4f261c05945b987a202cc072c6d319c2001c07240f386c602cc29d85b91c42163424b82c7145a122c51d866b0fee046c07940eb8de203aa283c26b054a1ed2276c26b04e2035c65f411f823e36421a6c005190909b61e88d0681f71114136827101f50b9e1f187f8854b08140e284d7032909ce3ab878482c314c41e189c882bb022464f40f384da09ac1ac82010631037e1368271021203ca059c26b04e20f4428380b3136e085c7258a3101be253c0148e470105037e28380b3136e09ac13880d7015e046408d896d13c607ec15240b384d609c47258507146205841358271094602cc03a80af12da032406b8da7129d02ce2838a310946058406f85b90b5e03f408c811b12da278c32a827302ba3514059894f07e613b468c427384da09ac43f887905ce22620b0c5070b7216bc1638a3104e6057c0b0811b13c61954251890a858f09ac1388e4a84e7141c046896d011e253c139898904d609c408084351a321b5c38480b507e6128c2294273820e141c030826f04e2008c01383d104da03cc393812d027628c40408a3d18ee126c71240df8a0e0a54137829704d609c406f82730f6e008c01e82c713123244135826d10ea16e42d7810b021a278c518865510f60b84311887706c6294a163c50701be09ac136827310ea0a5414b826f04e21edc011803d1cc6363206fc50713ea0d9c1e88295052e023c046894f007a25b4012834d0cee07b40308989192a06a406f8db684e70a54137829704e209cc011803d1b1a080428382c712da0d261e08e04858f36340f682a58a0e09ac1388e4b01ae02cc057810714622dcc1f98989086a128c71942738a0e08c413680610f72262416282c713c60d643dd82a5069239dc13987b29cef141c13687b900c22624731c2c50402278a28dc7b90f6e0b6c3dd45078a0e146a2ddc119069d146e2dd8e77052a0a4c11482971d0a35cc3da80910a36255a2ddc5bb00523a823dac2950512398c74c820503a916ee14a829305120a5c7428d731cc63a6410281d5127a08a4048851b871e085c01e851a8a0f141c6c98295052639846b98e99045226c4029804f042e146e3da86768a0f364c2dd829509c60acc6b98e991aea014c027851b09fa19dc3e687cb0a0e02a26b1c3cb1ac53a8675089c503523a62750c1ed1cc53a66137826b09c6064207dc13b01f51bbe3a8874f0da631dc3774e918f2a1d3a747c3bf09aa153a743c20f1cc521f643b887d05ce2222742c2111cc53a0e02f86769c3b1d4470e874e930f16344c34e7d87fa02ca73bc2051cc539c6110852d03ea1e62731c26f04d6138c0c94e61840a3632723cc770e9e38b26e1c26f04d6370a6c6c1c3192924761e18d8c9233375c39d49158e9e3882489c1271c8d243e01b86768e4f10fc393490b84da09ac487890b12320b6c489490b84da09ac17082ef1215243e136826b121e2454173891c9ca70f0c6f086450aa1394605b8eb31c9d08fe04c82cd047d39162718cec90430efc4104e3f8b022aea269c5851599131e26984c69c731c3c5e34e318af62cd2711c1c509ba2d7270fc44f06be13741cb4cb9838a32e2709c2051c1b138c2a84e098af637ce2c08ac89bb30e5c6b9446199320ef425584610d6e0fd433485bc9ba7026411f474386ce10c43a183029b7b163460e4dbb978e32ca32dc0990fe911fe087807487ab0f5432d849f080e11fa6dcc581183516ce2d9874e8abb15741bd45b78b6e193a060c0c10649368e58e8577163532260fb8c889b43160459a4d958b2e2cfa6b3c363096205da11cc6370471359608d827d063103b61fb809b016103a607480ed001e0e8c0f44b739aca))) (q (q (ReplayFast.packedGroup 6 0x1fe43a886d300da34645468d7512111fe64e787f9176127760dd859e939f2e9c4c48b9b139e370454649cf939e276624e8e02939f04b409989ce93a316045df49cf9cae2d424c4c419174d0cce1998364921b12341da8eb08ff3122c5d34549805600fc1b383791c5a1d443a786d318ee1ce42a4830317720c8c5a8843509fa1c7c57b8e490ace2f143fc8dd7178524260fc8bc285eb0bd4174890885db11b424942dd85ba0bc4176890c930f15ec5c5496d812a113a48dc391006e016a3eac1f50fa920ce1e1896c9007165441947ff8b2a1ffa400c59510051a4e2ca8800873301841cc468386421a4a087c10f0d0523d61b38d988be312b44c444cf899e17c223fc08908fd022e04c808a8f3b11046da4661827e19821f7c2051a99030e06183ee8e3b02cc50d40bb87ae02ea1c0c3e30701167e08d859e8bdf20ac38e41f3876a372204bc1f31a1901d60b485ef17ca23d419b83cd012e2a643ce8b03130e2d640848075011a246a4c3c097153223d419b83cd0bde2f944bece4700fd1e7604b8a990bde2f9447a8337079a1e741728b588f3b025c54c80250bde2f9447a8337079a27944f1897d1c5a1d443a986d30d9a01ac0f682a7025a1e342238449130e13943ce49878bde2f9447a83370936026408380971532369c0648d9f13c625f4153812d0f1a111c4f284490b7a0184520497d91ea0cdc1e685ef1c8e2f9204bc97d012d23d604b88f5153225f601b83910fde023c5c4897d1bfe261a47ac8f516060f441e085ef17ca381448dcb8904e709cc71648f58bde2f9448d83431a3117be2f78d17066d17be2f783cd0e9e23d22f7cc77012e17bc5c48d71153201fc0a88b58930f166c5f945ef812e166c6888bf2812f2f3c04b8b03078217bc5f2842907fa2d6403d833712e304cc21b849d10ed17be5e7809716060f2c25183e70e9e31dc018898701020cdc09685ef179e0f2c25183e70e9e1ce4235803118ee39244c383370ea20d9c5ac84350e3e149c2b389cf17ed025e04b8bcf07960d9c4b88be509460f9c3a889d10da61bc45ac81df80d201b421a80030e3e077c0774971812e2f3c4b88a99004a339c68c4971823a025c4b886d300da0d7c06b83fd016e062431287d492e32f3c1de83cb0ea20f9c7378497093a012419b843908c6158c2398bf6812f25c454c80fd13b22dcc1de844f01ae0ff41ca80ed016e01ec04b8bf31d66277472749d9979e27461e58323130e0cda4b8cbcf079627440a88be51c5a0c8c3a78971066d054621f83fd1cae1fcc0a88d0093a32dcc1de83fd00f60d4c19b49898872347a4bec58917ed25ee018866b07c6123e2b8856b042a139c68d427380520f44139441987a2261a1a9c3d3005612744c44275806e123a03ec275064611b403e841912f62d044be8b5906a603f406b808f01aa318c09f816c84eb106422582750b2a246e1918b7284eb106411887d500da1b6436886c318ee09d21a9c16919a60d0e36982a881cf0fe4402407d866e106403e81f901ce1f540e181ed1b1a27940478d0e80fb0cdc20c80e7086a0404001806d0d821b64368812d0d8631dc63980ef058201f44f189e504ea2e2406a822701aa19cc1a9834280fb040403686d90d86000c36086d1000a01f2073c101004a000c00280e715311f560fc81f11711039e0fc806d0d821b6436886c300fb039c03e8dcc883307ac3ea8531004a29fc1df8d750566321c0b48b7f07e62d0425183cb020210d420c47d58a6200943ea82b309c60efc1f98c8714de040421a81f1123601b23eacbd70a62364c1df8c8716ae35d41598101086a05a45e683f309460f2c20cc30908a509d6000800504e90cde0b48337149e2fbc20c8be10faa2fb42518e210e9e31dc6ba81eb13b22f2a3eac7d517d616340b447d5866e0e543ea89de88330cdc20c881b17d5106619b85030832125c1fe87f3023a035c21d80971ca110661fe833713a203f40b48a95179638843a787391cb6100c28180d7016e3acc20c89dd896235024e8c16913a22bfc71087510da601b41fe82b313b92a566e0833693bf2e1419b81690b3616544ef4a4f82d20cdc2bd858113bf2fb46c98bea93bb07e45f649db872200dc0e584dd00b616a41ba83a7195527464ed89d08fb70e543ed49db82d231b419b81191a7d27663c98b848ff30f1c2718e7319d91bee1088d428dd7009467345f182fa13dc3fc43378be22fb44ef8205066e276c0b48aff152a00944ef85f117da0efc01483d113b227745e98a4f0ea21d3c3a986d318ee1b340358d0701021e0c021832b033202e415686eb0df604d43858be117be01241e885971c4d293e0b48a95066e277c4ed8aff0be22fb45e983bf07a2293c0248bdf1c5a2f825efc63f0ef225b25e9c3d101fa057c68c8db70da206a463b8eb51a0d293e690816893bf0cdc04889db8be227465f687a9823236422f8c1690be22bfc19b808d18d917c60fc8a95004a05a44ef89db00d616542c8858d0af62e140248beb17de2f4c0e6c38f03990cde54a8337077e2fb42f88bdf17dd17c61e08aff004a0efc5f6802902d20f441d583a713a201ac3688c77010608545278bcb0f5217c2527c025149e01aa636c5951709293e36887391ac517c62c68bea866f05a419b8beb0be2293a583cd7d0e9d17c62f88b0703d62e12527c58117dd0cde2f88b07066e) (ReplayFast.packedGroup 6 0xe7439f855c80af015c01a803303a5015e02b8059037e31d2050c3631021014601e82c7009b037c07980df009a280c7308d8d038620ac38e81ed040212fc0b4852b020a189c0a2404d8b5e0a54144826f04d609c422783fd1cfa0d7c6e08395016a014402687170bfa284c28380a0858f0b1c01e45078f9614243e642c7858e037c28380f30e3a251c501802519c2009438e826b04e21b5436b86cd0e1224a469181a901923254057820101fa041c0b489810c4e10822dcc02514790a5e47a873a81bf037c1a4895e81bf0d2405985b90b1a25a201ec0df052a0a5c463803d134224f44cc802b01663a0c4ab89251195037e06f88c7127a00a44ab887b13622496137826b1b8613740d4819303da271206fc87b1362268405982950526017c33b8027045215ec2c889bd005a13cc127866b1356037c63b874f091634444d340df93420f44463893d00fe02044bb812d01bd233e14a8297007a19da463c9a10166231c465c58d1361231e0e58dc2916f248449a892490f721ec4db858d134122d62c8802c90f714ec43d48b3816627ba3cdc79b0fa50c5e18b8176912709ac1388c90910331bc724487b81662682363c87b05b622021f5c38f1a0a0eac29c837106e60fac6784565865602e43634515888a374a282c5050a290a0619a8280865b088c67041498aca0cb2060c46d0182052242ac85510ae19fc42947ef82fa16f23deca7514c203fc549477980fa04140818ad48943012419b84a102d1079e0fa81e68eaf00ec1f088928d2b2b7c58081031649063e0bd818e8a1703fc0828b708a0b0eac665447797b601d223ac4750d2a1a04468447591aa1a6c46744718fde1414285893288df15ec6264181865e0b4a0a4c1490302231c23b88d0830311d423888ca829322d4459846f116d025601282f280fb01f46a3816903020cdc0a48b8302a22d0404a89d914fd052604a8a7f15ce05a40128181066e0f3424c83e70ea21b4c3858b4100d203f43a78c7705e607b4225807d00520a1c04080c9025a05bc0b6878d09661ac43bc814885cb04cc701418182d20f4404a8a7f06462d0468b8b8300fa351c1728ae6812b025403e8181170e1d5c0b487bd0b02165c2c68b8b009201d40b084af1d1a2e0a3abc169125e01d404a8181170e0e445bf8581171614c43ab492f830216345c34181872a01f40e58e8a812b05a419b841916fe0e44497807d812a25045c1896d0ea21d3c3698c770e7205a41e8808915ce06045bf83670a321064235833706462d0421a870b0e3601f42b38b8a830302544b687510da60224573818100da261c1f98a4e830302544a08b8301122b9c06b80fd02022d040308099030202ba4c3c941170625b43a8809501122b9c0b484a307a21d7c70e8453025a10bc21a878d168125b60b4894105562e0a04ac0950121108621a89c10f0d039e25286210f0d025604a8c6b02d210845bf80e709c601d2073c987079625045c18e2d18d639a41e0805f132a26444b6833707c6039c1dd844108861392073c5d7132a2644073496d87961d441b3894111562e0a210c169012a31ac73485d70782017c4ca899112da39ac03a83f919e215ec5c583e1100e2014279842092db05a45c380951ae62a7204ac1690b7602541c78a95170d02561e080949283286c4a089e515ce0f144b64941951a2e2c0b4894102d22e2c7358581170d2a364f28ae7078a017c4ca8991151a2dfc54c8e6918d60fec1fa8807087a139254ec58d00e92a665468b7f071e2e1c4f28ae702d204841a78a958b1a084403a4a8d93ca2b9c1e28379089e025450dc9e501122b9a4ecc13313b127960b4844f14360e444f28b7e949f0acc3ea4a1b80c602424f5c1f905e5279668b8419066d278e1eb8e5b12f6100c4efc3b503351db61fe8cb687ab0f5454e876c891f00c41eb848e939f17dc63485c90a9d271e0098dd09387376c72d847107cd1d5e1e5897b1a8119d604c87568c23184433a4989800a386a4a0c57b00e90c26184845892130eac4a048ef8802172a476c52b0e870f4c3a147f995fa0972285c50b11dd1fbe28885090a1a23b22a4c049058a2dea0a0c43107b600a404b402d805a2e9a08ac4450a8e20f40a081151bd100b60168909042224241a78119121100b63fc8bb1178624240168c6b0a921a4a016c7f917622f0c48483c10fde2ee44e1802d138e1a4c2bd84d90a922f1473483e307f227ac678454987a20e541c78a8d0a922e6a484c90917362bdc3fc8bb1139e2e9c4ef8a8d072a262417c49df87ae1522484c9cf0ff22ec457b8ba70fde2ee4251832316a210d40808e6b071e13741ba83f3121238ca4e7c7f91762273c57b49d1804a352c23549cf974e273c1df89e2939f2efc5d389e30fde2ee44e1802d138e26241bb8ddf139e16045e249cf8a620f8c6cd49898fde2ee41918b51086a04044bec3f30eab128c22987090eaa38823fccba70ff22f0c6d986928ff300b43f78bb9174e0d7c0b084d513a22f123f7c9cf17622e9c1e689df16a21fbc4be8a8c8fdf1fe45d38989173600dc67580890fde0f1c1c989e38d262f0a4efc7f90232273c5d88ba709360f3421889df0092043c1f98e2d0ea21d7c22886271b222f0a4efc09913122e6c4e1802d138e27723fccaf7005a270c4e78bb10ff204045a88099138e26245cd810513ba01223fcc9891736)) (q (ReplayFast.packedGroup 6 0x15ec6a3808d16a22a645a88d47011a0f2c1b385950a5e10644058bb706462d3a5a8c7a91a8e02345a88589138e2eb25a8cbc114fe3142483ca8b14fe2afa119c233120d155e2ab8e6c8b87083c2e14b418a4e37e2581c59116552c061d783b50ffa15d24c5c4430a720eea08ac3c100be172c51f811513152bfe2bd8b288a5f0f0429785f900f92bde4e38b2695cf1e4c57a4125824a1fba54ec58917752a662ca8bae94d716445354a95889e36741cb47ed8b2a1fb2496cd130eb9178e04c855f17691786114824e83c317842f1837a833719ac23983b503361244201812d0ab207846ed48ef87c624b43d545cb8b9623bc6974a9387c63844548c3e31256323c1dd4a8d957e1624542425f8402097a4ddc1f500d9263e1008c82930f0f2c22f4901893a0bca2abc3a70756261c15545218bd217942904381825a08541c040a3872a072c02d84dd06ea028c0bd817d0a02147a232c20f08ca155a436c90100a621b23b6cd6d1b950d3636987050699021610b8084822f0f1408b809f131d10ce1fd84d90b95081e2278207072d07a621b89ba81e32b5c3c94085858a10dc09980850dbe1bc4382876d01e1065e29583cb06ce0f9c3a8874f0e0a375c7178c770e7207a42198ddb1cb602f40cb4a7f8f2629f663b874f055529d63f8874e93db14c423948198c46129c40c8e208d8b1b1421a839f13d924260f782c5042e1e4c36f86f10e0a18ac3b6c00f03c51b8e3718d388c9f0fcc18645138862126c22a4249873e202a103c81506be350c22785130492317410344638bd23172105c3c50ed9081e103820b078a049c40a835f089e0ff412484d90992144c1278463193211a430486a50c9d118e231890919e6390464c49df93be11ca3a3c4390e8d29be6a183fd024e37d41af48658cd62192262c3e3098909a60828ca4835f00a41e8874f0ea631dc3668083010224a40d78d22849b041c126426784ce09a435e482d82660f6c0808c788baf175c4164a4f8a560f5c26e820d06be01f45d482c50556040c694874e947b2ff424c8bfe944309343c684490301268602489a100f9286e1b3843119e927961ae86ba93b306742b749c79d2a0aaa4e0c031125d025e21a8096937b0a4414d836483cb135c0f249b7858a19ba4d8c6090b92357a4d5c2c51689269e0fa807c92f71ad45d08803186d1ad63ff880117750a762f285e70d690a3e147829d03a917ce2f985bc865f224c19749578b3a255a0f2c53503c924d60f78a20921f048c48742f59d0a0512178c2f105e920ee34689348997132c6c746af877e3852255c5c90d5d00ee1f0803a84470094111447387ae25ea208c3e108210cbe0478c6283e70eac0f942fb87862f7a158c4ab08e50a162f2883a83670cbc15882fb06c906be15681ae836306cc14281b0934316740b44999820235ba4cac28d193502ee01287d30da602ea4c8c3d7001503a616280e88dbb009436e49879d621d3a4bbc7410dce1e120d7c1990aca1bfc0d7496d8b1231820c1cc3b0b063102011c183004525a62ca8aec92af16442c28bc09283018421f891c8b6f16b42db493d895a33a249dc13b1c2d24e613e820f02362fa2499c59d167123e62cb802c91bf10d43b3486587c615aa357c6af04dd2166432885889f7237c12288f885330a6433684fa925f0f6c2188096924b0c0c646874091eb0e3c68247ef841a0d3a354c01d015d06962b581a50ae1168e29586d90da21b0c4e3871a898b14c42b541e58c5a153a005c1fd042e002c2958005000207946378784898313042d184c4887b10f453946478c8209f41078e7e8c77083c6dd463586be026c27244b784fa210437e44658c6a191c15984e307f21fbc37e443d88ca10f453a810514de09f410784b714fa190473f44b78b2e167453b8cb914d9119621e8a75020a29bc23289251c4629b2232ca790b1a29da21ec0fd1b6629dc21e858d14f110f653b859b14da24ec49c83c3125e29f4258836310662f7c354863b0c7e0ebc1da8439087a326425b846511ea15bc1248176925f165c53b49258b2a29e2487c4b11d6d131e263883291eb12c435b84651521232e0b887ad0bf912e61de82af07ea0fec2d4803707220ebc1db843d1096243c25c85bc918f31a41a58e5c91030ef41ca8e6d06e2132426c83f5193208e423344c7898e1aa243dc6d30ea223da425c5eb0bd20e121c4cdc50a9d0dbe1de843b087a33c41b783fb075e0ed464c84f1097a006c1c447dd9d1202023e5c4f710cd1c9664c83f5100a37ba282c64b0a091c5e15882b503211bf610781548bf304941a345af9c221f72194c299051607520cbc329032e04d437e87248ae70b5c18e455f888a03d2186c49b08620c3202bc1d1011e337402b455d8a520f440fc82210f32001400088811b990e4e01b839300b514fe099807f086e15ca20ec41d00fd09fe272827e81d703ac36f409b813604a413e83f7016914260d6885a8a0f0c0c5aa8d3a807700ec27c838888bf128c17944278ce6089c2ba439d89c63794159434d83e20d345ee42c7886a0404251836707ce1d44369875f0e3e01b429f8786813b02746ac42b983e20bca138c84b048a213a137c2b90bf109462e68250818f031c72141d38c2232f42aa41bf83de38020a2cd91078a138c1598e0b08be109a02cc40707460e7424e805901bf1dbc2af4059880e) (ReplayFast.packedGroup 6 0x49e2cb8127175107766bd8b3a83633a04094827d108104d61078cb2817b1634593407b817a01ec01f85e2817b02f403d81dd054a04541e5813507ce13142c8849703360aac595419b87c6066a09ac0bd03ba0a9408a83cb06ce1d443a78c771bb604b409a8b3f16061d3c1528367079607742958b3f0ea204546fc859106462b9209acb230a56375c6fc842f0f1a2b7205ec35300f7077403d823100a20a9408a80bd083204d40e181b10aae0f8c21c84ad0f5624f20d8c08f13ea12c469b896519ba089463a8c7d1ace05d408687ac826b045415280bd0832077453189f514d502f620c81dd00f60454254808f0386131c581807b03ba12a404781c30832131c29d82ab0e9e31dc39c85191bb6396c10a832b017a1a64329859103ba01ec11883cb06ce0124313858d1016218c0d881350df21bfa2abc5911665131e03d82a5079634dc10a85190dc231dc39e874f1cb60f9c201849713be131608a82ab164512a60ee82a5022a298449882ab0e9e2cfc53541dd86f207742638115054a01ec0ee81eb14ce023c40d8b3508322cbc25689f5167a231c25441dd854a04541e5836703ba2c9c20c82ab165e1d443a783e306462b846fc848d8a4e3ac20eec07b03d60a9203dc11500f6131415283cb08322bbc1f18439095a27d424681dd005901ee2ca84c5054a045403d8419165e27d440f407b816613141528115079614c41e184190f2a1d3c737855709c6171c6bb854f12ea2ccc3198645182e01ea2abc1150b36138c35a8932898f00fc70f44c5822a155c26289690832045415283cb05561d3c63b87391bb60dfc09684e70b2a22d457744c58aae0a9426385c7022a0f2c059886712c62bb459382b30f261b8439e837f0c3210b42738b230ce21312433c8670549204e338848e8aaf131c26e82a5022a204c576855714b1204e2ca84c7022a204c53f8a591b262bca409ca611b262c9a263c115098e0454152881310cf04540598a7f12b22bcc155841909c60acc3a78aef18ee1ce428c8ddb1cb611ac10a812d0806139c5a088670ce210b2573c49b17f5131e592859b15d90a962638af7054a178c08a8419166225cc49e42a5854a04542638b3b07960d9c59484a307ce1d443a78c7715ce376a57bc2a5022a131c3f68b3a8e4710d43914ae7825a14ac6eb8df9085e1e3457144c7898e36cc152857b022a2bda48fc32315dd0b3608582cd01ed131e15281150b0238c2152c1150a7602cc48f897316b2135c1528b29098e081472985d587ea0aca263c11516b22bd44b9853b0166167426342a5923e04545ac8ae7040a0a941f785d509ae25cc29d80b316ff0efc6f182b295cf247c08a83cb1c8e2b9a5acc115166e2d641bc8b7b9ae62f641cb4b59822a2d6248fcb7b1b3a2dec26b853b01660efc159891f038a1c662d2870f0e31247e2c481150796247c5764b7b86f237645ec8589022a160457845358a6a3772433c53310cd12a62548e9c96b3166c57a4b518b2e2cf25a0c3e3092a0ed42ba4b3f895e24324fac7370e8e04b420189f51bb5065e0028196927b023c49e49c387961b7c39d875113850d861b085fc95272bf470340eb81d6376a53ac633182d24361f1890c949f15ec2c28b3c9263045449840db81b633624b8c4350ea924f608e832f12790d6e1fe85dc80af08c402881d106b6015a498c41914c5131e59f811d098d104e3a38737023a03b409e84128fdf047441946b58a6235da15cc025057118be69982e6870300c463b873901060e046ed446783da3952219c2ab0ea21d4c36986cd0fa609043c1420b8c5e119a0a2ca750915049e4f6802c822b04542148127041610642c681448417345c08a4145828a014408a8c97024e26b45d9835f086613242c88c99005a12c41054127828a049c08a8c97169a345c4b88bb4828b04542148145007e04542f1c3791c3d05162ca8127022a336c53c8d1712e22b12093c6fb022901e60938079127e05121a3c3c10bc504561a48347022a1ad45274115868e04541e08e0517561ad43c0c59518951ad61bc83c1022a178e43c8e448ba30f0402f83770b960fcc29b8453085e0eea25fc5e316990d1e1a484bf0b1a1ea425f85810b362f042e88e210916165c1a345d187960d9c3a8874f18ee1ce428c846b042a139c20c8bb5064624c45a08b4c897f21e41a487a9022a12fc2e886b4897f04641e5836706f22eec1e08ced069e1fbc25f81ed00fa189c295880b0a8a2d2c3c08323067e2eca2e8c7a9022a10647488e21092e129c2ca85d118bd263606b898d19a1293e2cd858d17590d1e5da802d092e0d1a2e8c34718a904561a481148a5f32d405b41158a5e39cc2e88a4f0a5e04643f78075022a0aac20c874f0f2a2ed208ac4dd07820ddc1f985c70166017c23683e31316045421a81030ea917463d48a4f078202cc2978bad1466017c54c898b01e23112277c3e313162a4c32884ef0ba119ce1d483a70ce604fc24a4a4f8692293a5a4c13717e10d1e08c84730cd60eac1da853919420d1c3b881530fed293e2978b510b2a04645ac834f07960d9c15584190ea21d3c6eb8c77149e10bc6ed8dbf16912d66155874f18ee1ce46ed846b025a139c45ac65711691fae21a87ea96ab0fcc08747eb8c4e1faa5a8c3c10a5e017c2ca803d135210645d4898b153313742e385ca93170f8c4c5452f96a2))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c03d80a301e601cc3a886d307d101ce0798073014615ec0ef40f380f60aa42b1811501e6028c1e5836706f2372c370873d02e90aa615480730146077a154c07b022a03cc05183cb06ce0de43a8874f0e7205d623584e703c205d455e41e19ae6138c15983bf040a0e5c1fc8401038a275a0efc2ab157d01ce2ac8073014601ec1e5836703be0aa40fc80e107d201b436f89c301fa10f46ed8099025a157c0f043e983f2038403680fd0cb610f2154c3cb03be0f9c24b80a30da21b4c48689c303c30aac55c41df80e601ec05183cb06ce1d443a78c771bb604b436981f901c2375c036842f01fa347421e4073822a07ac03d80f301460f2c4a881df157a01cc08a81eb0146077c55e80310e9e31dc39c8ddb1cb604b42018e5714f2360466a8ac483bf04540f580a300f60f2c1b382a902eb077c23d806114f104562ac8114824f15745454115822a028c1e5812707ce128c5464127822a028c3a78c771b96241a08ac0a3024e04542ca82ab1509045609380a300f604541bc87510e9e1b4c63b85191bb604b40ba8cd30cea0caa0bac1e10b8e085c49f805108b205d20f0c215042e01441f6817581c229b2093c0a30166078409385c702ea0aac55e417581460acc1df82ab12960fa40ba412781460aac09341e1822a028c03d87510e9e1b4c63b87390a32376c2358215025a139c29081e106561e34580824c8a431d3c63b80a30a46178c26e85210d7b083c6ab45e38a46028c1bc8ced09c61482291c0a3077e14863c98a8887db148c11f872107520fb471e85208ab3028c2f1441980c21062290c4e519d913d624e8ac4897f33f4118805109c633bc2ea8205038a38e441a447b8da625440ef8a7908321be403a4419813208c4028820104fa116452084d11c1d077e37886d30202077a1f4c1e508590cae21e81010f79099e080843c83c301b40f889a683b7090411b8ca30d3e14620ebc6eb00f502e603d87d31a32009401583cb06ce1d443a7875318ee1ce413386cd0a32376c0f085590f06010c0cc80b906560ab40ed81d70e3e1af41f480e30d7d09761ac8c7a832f15ec5444175950a16745604127950a166c55d40a3824e15e409381c3014601ec0ba825d09ea18940cb81050a160c8c37e419780f614ec47f8be30202065a12ec17501fa049c0e1820101ae2fd20bac127046201440e180a300f60f2c27a808f01ae2bec20c806d0da21b4c2c88c770ea214646ed83e7042a04b424b825d02ea29346724419883213d4051853b11fe01ea20cc127058f070c100847a83630ff40d84127824e0e5426e81cb014614ec08a81d981ae12fa093c12700f60b1c27a841903b10b1e09380a30b1a0b1c5d584199a2e10645d942c7824e01ec05182c700fa07fc3ca42c780f6035c09380a3079609f408d87c1016e13d45a583fd058e2eaa27ac58d014512fe02d8df7104a084c1c0c27d023602ba0cbc4a3032e261a093c595014504461da83808147028c2bc81110b02028c0e18625024e04444e38c4a8147028c40d84be898f16045dd40a3824e04442ad80b300f60de425f8395039613742908e6d06ea0eb41d480a3104a36ac0f6827d04f602ac0568e3b01162dcc3b644bf824e04442c08a9c824f2f6409343098b022f8a093cd7b022201ec6c98309024e16040ec4309856610041fc83f3077e364c271811101660f2c2c08589175626d45e384a30612153a1a9c10500f907665d5810106a5049e2c4811180f604445ec812703b20a960e1862483b303f40e1808f01ae334402e836d16ba1f8a093c11117b2070c09381d90c4a31420ecc0b302222f64093807b14a2023c57d80d519ca106415584a318b21d44191813f0da61d7c3788b7d145a01b403484350f0e01d400182e901dd049e08881c30c4a049a0d8c2010361049e059811117b201ec1e581270bd617a42f38a3308320aac51f874f1c3a31dc0968519042a2d02093c1c3011e337406a4111816601ec0938111178207643778c51103613d20ecc0b3024e04442638bc0822302cc093807b022212fc0ec8101054912fe08880b3024e01ec25f86ff00ea03fc0a88d1708322dda37fc3fd01ae1f0a25fc1110166049c03d87e304fa1bfc25f47e380ea2dcc08283230f5b106462244bf8d3201ec08080d70f82166c5bc41118166049c263811103b32eb440d8bbb08322ed44fa88f8822301ec08887d500f601b436886d30ea2270c7108bb5092e2432088c07b0796106415587510e9e387436986f118ee04b403680690a3207640018d55169a044425f46ff89ba0e540e580d7090d1bbe080810516fa089403a46998b36312a22cc23f085a1c82093cd7b024e0acc1f983bf1b26138c03d86ef0d322ebc03e89bf0556128c08287510da61d7c1fc840100da11645e381ed1bcd1a666c981270d311bbe34c89bf08c91a6603d821703e2166c37782ab1899049e6bd8699077e01ec37f807d024e041407f8b47083236945d441278dfe364c3d68bab0832049a3d6c53100f634f40f68795868601b237fcd930f2a1d3c2cd859d0556313c4f686fd8832310a34cc4e30d311be608289ba88cb0acc20083f9178e0efc271846486131874184469982361bf413e80d70fc5155e298820f1a79104e06b8412898f35bc03d44c58b3623e2254c1051add0a9608282a516990d4e0828b4b054b01f4112c0d70f81) (q (ReplayFast.packedGroup 6 0x9ee31983f0833b067427180ab0a620f0c6c186b507c209ec3198281066109ee271853101560f0c2a7419d833a02ac27186b50786360c19482930ca233f40a3c615028d067627180ab0786360c13d84e30ca2084405589410a6204d430a83c31b061ad426783e10cea061445782db076e32644238d870bb6067422d855885b7250465482110a76247404887cd0f721eec3db868305b61f3c02489cd057519d62718651015614c430a83c31b061ad40a386450a9d051e10880ab099e32642fb891d01221f343d881470f7519465c080aa8c2b0f84298892a861f0f8401b82ef007631d402d42b58c2a00b2117c22f0d2e1a7444f422f910e1a3c444418d89c2083c26783e10a620ad42aa822f061e063230ac86b046e21c2055c5570155068612288fc833b0ca414781d5034206742ba4559812222b2291c55910b10cee30d852286372214346889a80d70d6418d833b0c2a01aa30dc69b0d162282035c35900d51566120823710b5148e291889881571ea405542b586520ad435e40ab89c602aa15dc2bb0d3a1a3445041b381ea03dc0d98e5e8a2300ec33a43338ffa3994654416f82de0ccc0bb450b91c62394473868311d10fb6221861a867b018404c823d17e10bbe2f5873285c302a428687cc815735d4055414b8ab205a2055c0ab029602b415942bb910e1a1c445414b83d6052c29883e1065209ec49584cf0322007c1f640a381461444287889c829707ac0a5827b852a09ea0d2c1a5045215c2154c65102d10a0e43e86c705c20bbc43a427b85120754415426b8d2a142c5ab810117c502ae6ba826b0a620f8419e82bb04f60a0c0f580910a620efc159854f015605bc0b686b105521aa2135c2bb04d607ac0a546bf885e05a20a5c3e10a6224ac26783bf05660fb42a783f90d5e052c2b846bd851e1af40ea42bb83d635d43da82ba8d5325e42b8433d86820cf42b842bb87c214c449584cf077e0acc2d483ed0a9e0fe400f86a90d5e06440d282ba8d7b06844ec42e38d7a0b8c59546bd820a03fc5ba46518d76194403e46af8ba62112217cc7f085e2c5a352c71501e9063600f818c8d3f19ac25786b885c7040c57240b985c602e2178c8cd0d0e2342171c5110a1e234a16ec2dd11e60bc448882e3122d0d1649088b710761a3c49142dd868a0b744794675818a00e466b4673842e196e01483db12521a7c041408583de02120bdc17b091519462ce80488bc7178c47245e982120d3a12ec1a904b9178e474868511d50fb61df83ed0a9d019608d8064868f188c1a3456380fe2d2a1f8c4390b7a102c1fa83f08ab3166c03e452f83ce2f8a291c68f112d14861df854e8a332a8c2e78aaa896f04cc24d8e028953364c5ca4483963617b45904421801231e21bfc02d0b36307a0a2c10102890d560818144863f18740504077858a01da17bc2270cda0d543fc417b8ea21d7c573407783de040c17b87a70e5101ae388831e805f040c017406783d6019c73986fb00ed019e210832300e601ac210895f12c20de46bd807709ae0dfc107847b02aa046c35e80d1004205ec25b8cff00ce19ca1bfc07300d62b6c6bd837f15d624240b4442f82062b6a210c06b00e62c64039806b01e22baa1f4cd490a5d05d6018817480d701ac6bd842e80d701ac03b837919dd01ae6ce85311d1e187435781ed00e60fa4541802500560dfc03586d10daa1b5c39c86cd0e120c0c0218b9f06462d14192c1010841031e063832487d30fa41bf837915290fa60398d531292251c1f443ed87da0dda23dc20f070200840aa446f86462d121bfc07700e60dfc7398b1686ff01cc5ce8073085e2ab401883d7140e280c03b85310f0a1b8426a8e8f0d9a1cf41bf83031946139c61281a90a3a0f8c23289b1091d10be6c9807687db3844216422f93162a4203bc07300ee08bc0f58b9c82eb2b5c6c0407780ee08bc0f583bf00e605d45a28101086a27545cf89ed005a12944d28051056611941f98169079707d4719417587ae01cc6d28b9f0862101c30c84990e7e1d0443b876f0dce04b423c85190f1a196410a83af1be101de1bc8dd9077e14c403983cb02ea01dc58d8adb13aa2c641f189ed091e2c844e784a50bda023c44b87cd09050f2e1df80731b4a05d403b8961163212642188877025a023c06b8107065e05b20bac3bf19d605d21ddc1330dc50d1e2528786845f01cc1a38c2700e600c41eb87850dc21cf41178c2513da0eea1a3c23107960fb40ba8379068d0fb60398a13142e0fa66b7810508ca05a21e5c379068e08c40398175079635cc1bc8397046205d415984e3077e01cc743820f12160d2c0f884650b8628a42f6886c879712a40b443bb8b3230b21a8c5571a920aca154c6090d4a19420f0c7b1048a1eea0efc061034d05d60398b1b15d601cc01883d70f0a1b8439e8619163227b40ba41db949615ba0ebc0611b8e0eea0cdc191034611c20bac599164102e645c850d1175028e42f850d10c101ee2c6846e80e701ec039835102ea01ec03980a306f202cc0eb87d303da076c70f81df175a02e46258e231a5902e60ba8379014602cc1e5807300f6075c05c83e71c3e1f4c0ed81ed03be125c2c0859718a2314c0cd87ac83bf138c15983bf07f210046f085e903c226a20bac0730796075c05c8e2c822b1574565407381460de470f807281e710b46c5407386ce) (ReplayFast.packedGroup 6 0x84048801d004632f407a820f0a960acc05384b31a920674249860f0c1a225444b887f01f214342a440f5804200741158091004632f427183bf0566029c25985d307f206746f0802d03aa148a062c10b01ed02961f28e108043008426b81c50e1e008c10284db16fd00866bd8205003a008c65e84e30566029c69e860b0a6635241ac8e79009200845908c41187630d455b8025014a08840d4865a804300740118cbd0566029c27182051a7a182c2998d4906b201246ae894300e6170c27f80211aca3522010c27706160c1470781930042031407a82d7053610b2062c1b50672031416b838d026e27fc0e040c18182058c0ab816b01ee1afc429868710ad03060ce815302be03dc35f82f10d361a2c46b40a584b23864238404989661a82011c02309ae0d7c0118d4d003a0fbc115821109ae140c29d8d931d1e12cc04884930c2221c444c88951136180c2608681014a0522011c0490786008c00e84e30566029c1fa8cfd0aa2153c5e382050c2226f41a2802d1452162452a405384461f4a024c0c10522007406086790092008c7098053014e12cc0ce80aa81bb1dd406e4053803a19e40b5809102a6057c2ff84e3077e35cc2a78053076a02ac0d9814e826b12cc0ce40c1809200747068205014e138c1df854f0c220d14055c02d026a01cc62083111875028e2bf85991749019e2ce84c50b0a2ef2024c023003a14ec03383c7193e364473a82111ad6074c2aa815f0212154430b84e1045601241a282a9005a0b740c484930a1608cc0d04049857a02ac024807d09420632033cd75003a008c0a385ff1c1a081464e809100ce138c0514067812219e4060819d00ce21540ab814b04d5053e23a86bf0b2e09aa0a3c01d028e17942f38345145229342c08a54828f35d47068205004602440a3818506520a3c4d08283067a32a20a3ce0d040a024400e84e3014e08bc05180c1805a25b461d40a786960aca033c15f02c60cea011c20f1c19007600e853b00ce22cc01185c70a620acc0f58e8f0ba6013c53a80230a623a3c15981eb014e007429d80671166171c06083e306620fe40a340c1804614c474781eb009e0acc00e853b00ce22cc2e380c10c5a10b2060c0231ce607ac6c980670a623a3c00e82b304a6029c17f8ec10122155c1a8819b092612cc3068897033a03e4204804918320b8c0ad814f0181067630d889b0d0e225a0cdc3351399065630b833282ff2004069417b80c60caa08bc43b022d052e0838a20828f179c35741319d0e119202bc39500ad02e62f585d6815b0a7423040a9871e0dba053c0230b8e14ec033801d116614c40f582b31d1e174c05383f50c6616f4027c29f009d029e01185311d1e0acc2e98e731b2607ac0488067003a155c1df85c709ae140c29d88b30ab6029c23683e31b4a13bc4958cad01521eec3dc84c107f210b419087770d5e180409886650fa1029e01182b31ce6364c0f5809100ce00741df85c70a7622cc05381e5015a06e4027842c815b019c00e802305660efc05381e50b8e135c29d88b30e1e10b2053c0230a623a3c26b85030a76156c1a884930966180430488851136225418d83270cbe1304052c72b0f49013e14d822908c5012e65d866303920652011cd730a62051c27182b307e6019c00e82450c7e34f402786a703d6187419883b307c602e4025802302f5012e298804f0a76019c00e88b3048a051c0f586a7066202e41d98d3d0496118c1ab827a804712ac0cd80a3014e012c011404f8a76019c00e88b3048a051c32084e3015a02e40ce853105b607ac31f82b31ae634f4029804f034612bc1f9861d02f605fc1708c65034e02940a581e110a6143442841a3830a2e3435c866d0ffa09ec170851b179906760568245028e18e445440b9803a3762056c1ef0a62051c27182db03d6019c00e82450c8218fc30e819d051a0acc6b983f302f611c4051819b0346012c0ef80ad017209bc149859b085d0a360a3869f03df138c00e8245028e1a8c0f586391d6617f40c8828d0516068c2f041e184de07bc0f0810315b10676033801d0a62138c16d81eb072e0672148cc9f02be364211ac5b519690756148829f03a908ce11a823311c901566588cc11b560afc02a417b981630040bd8c1285b70f1c52942959b560372149caf916a604045e44281814e397a13dc1c719b237b2122c53109c614820cec091111e220c42e850f048a2e520a3c067003a07ac09a81470b321674600418d833a06342f1426f95d20d4c5c841ef820a07862cd8bfc815f397c057419d920a23f43428902831b08d4119416182c201f40f88af882c307bc0fa8ae8828f2e3c2628b94826b0dfc60340ab996209bc16e401d9cd6007200fc757059208f200ecd75015614ec0ce816100be0a04048801d05120a4c14a80b300a2251c10b81d504521424509401d828e02ac0ce816105020f8400b82ef003e0074267853104f604d43c483ed07e2138435a87170cc20d9209ac3c30a62063409a4147850202ac0ce816103c209ec37480ab19fa0a0416d80ab033a05840f0827b07c2005c177801f003a2504267853107e20fb46548329028e1c9a16dc0ab0a62138c09a41e180be0244144829500a207540f0427b87c202ac0ce8161002e0bbc00e84cf0c8a09ea140c3e1015606740b0801705de00741e184cf0462360c726805109c2))) (q (q (ReplayFast.packedGroup 6 0x10c424d814082cf37fc3f64165824612c4321835d02e602fc35b83410285052673386d10c2503be2cd8ac8806712c4674803318cd022e0008c8a80b708540968706808f0e1421281488057163c2be8c271bfe30aa002c0050056011c077805b1036022a02dc05b000a00ac02380ef0fb6022a02dc0ef014e0014015804701160e5417c83f3039613740398c0d1622126c21880d700b6121c412827d03da059403a40ef808e387c077411790f61f4a077c0470056029c00283cd00e6303455386490915022e2cd80731835011e023816f011503761cc853707820f8421f805f025633f44038725022d022e0238deb014e0014015849d079a166c564864907cd011e0238dc1008e34440454047808e276c02380050056029c3ec8699072200dc1e6849b0b361ffc66b840304c62de4099810104ca1fc43b586d10de238aa023c0050b12022c015804701ba053c59d40dd800a00ac05383cd01ba0ae455e40dd8b1204dc0a78ace8117011c002802b014e0f342cd8b3505722b22023c005093a029a017c3610d6500ae2ca800480270fac208400981162d22002c00910f2029c0098009000a300c0158ab2800b16ec0f680b518522acc1e087d7186e06b424c821700520f6c218812502d2196c041800500061b7c372875f0de21c142fd802f048e2dac08781e307e60b7c22940458962048c1ae81390bba3a6c0bb4009802630fc38e8a1f02ce029c0098c3f163a00246018045156603746b7404586061cec3a086d30d9e1f4c1208ca280132c7438e8a1f001234443eb89db18520ea41d58ab3099600941ed8029105a2dac22c878d02d204b40828c7880131c7450f8167186e2c7400480dd006e0e441318b6b0fe21b44034806d000608dc20f4009956606b458e802517ba1b4436a86d718e61b343848045008e002406480ef020a0404692807481df12642188d3b0ece0fcc30e8d0116d618ac077807505820d74175416781d230a206ec105020201d41128b6a8027029c00980dd0b1e30ec2c78ab1142e284c074858f030d02d6090834f102a0d7c1fe8a6f1226062c05a8167019e006467982ee83130b240e780b4830f00a44978c2681bb004c053858f01ba21e458d4141820a05020b7c089004d05ae5fe824916bd05960828e32828339ec13441398962190c4f240c582720b2c06240a980162c5a013c3c10b5222c40c38d2a8027029c0b280130782009c1c78c6b1cd2051c0a0812107ea15f45128a23188212c4054820b19e105064a981411469009e0b280a71c3e05ac013816b00570f4c0158977060505ae0788a9e82c710c424c862708a1009e0a08bfc8027004c0538163004e344458b402792c2257c1c78431093215f458f8d0507c2197427983eb0806009c3cf856b07b6085432c894e80270594053816b00262c241b383d306061cec70f88ab162d004e26e835f014e05940b58d030dae1c243688c730db21b0c0fe816f180e27bc4f88bfd147a10c41348169023609f41ae80130eb6171c22c8b5f02021e1c4fd8d0a80271b5c384826902d214ac13e89f113de1b6436186db03fa168c35582190026301470d85c70582116418e8b5f030b18743c3416f8e720c0c053416b89ba297c54f816b06be2ab20b5c1fd128e2524218849902d61b443ae806d04d204040b48a7304fa018404c84590f8206ec0be8a41103a067c0c8416b8a560cfa0b2c7db072a13740e581d882c703740534033806a00cc34440f78226035c48d40dd87b6002a053c0a701ee03740afc9cb1769056e40287ca81bb03dc05380dd0b3631520abc3d1001503de07b80a7176a01cc5c9857b176e053e0a3814b89ba1502085c0d7072503de08580a700e6037407b410b814e042c06e83c100e61f5c60a41498592279a0a3c38f09e60f8451d88f48217029c08580dd188a2b145978137805210ca085c0a701ba01cc0858c14826b01cc5c9410b9bfe278207bcd11182903762ca80a7814e36cc06e40f59a22387a06ec0a7173e30d461880f5024a03dc6188c2507821f5c5ff836709ba0cdc5078a0b0b8e0f5c2e585390cce123c337880b075e0b0406e40f98e46105c22b40f78afa30ca07acc31173e15f46198b19173e30c40538a0f1416002c4c883c917fe03b627983eb071e00ec0ed40e98962033a06ec83d16cd030632a8ca719f502ae06b8380814f2e7c618858f185d02960fa82f2814707d4074406780e62a0202ac0670b0e19f402a406780ce19f400e8a230041019e33e853b0166008202ac0510041012603f877308f9008e03380a3014e2e82010c7a90042008c0528d93003a35d40554023814a008400e8023197a012402a80d7018218cc3258645023a03b406e85bd1b8a05f4729898d08ba33a438b816e81bb26f415d40c1804602940248055003a32f409a4055818201540e5866319760a5202accaf00a9030626b854b057a330465880dc809335ec052802100460074024815f02ca03d407b80f903960fa417f8cbd018103e64ca801d01ea03e426b83930a3a02bc11a850081f30bfc00e8cbd09c602bc65a80c18c1a019c06040f782ca138c23d4049814a00740118cbd009203d62e48d930bed029e2c38c38814b35ec01080910046007405380f5041e153415984b30fae352424987c5014903d60538021003a08ac048802309ae007465e84b30926012c0ce82b4814f) (ReplayFast.packedGroup 6 0xd74408861d13222d7c21a810100da1b5c384832508ae0fcc06b811b062a228a0aec1fd0896173c0b486bf02ba2d7c03686d90d8605ac10b87e482bb112c2e786bf03fa044633584af07ae3334036812d0da204443b84135987a264460240a998522e745fe83d70151037e0168c3f180e26445904059804e057402c40d98a5a08643624059804e036402c8d93003a060c6c980dd8b12166c59b40d980b2009c00e8b1f15d6364c0b74059804e35ec01380d901ba35d409a8027003a35d43ad80d901ba364c02c80df0b022e6206fc07301b101665de8bab172a127402c40dd9b2600746ba859b00e6162460e40d9804e35ec01380d9173e2e742188499173e00745d283d91b262e846ba8b8f06ce101c5ea873b0e7e037c38f40d9804e364c00e80d91866160c61740d9804e03746ba8d9301b2058c0cdcc2706222ff20b1cd7502c610c46c9858318022da40188133020220b400180ea83170c445b441639aea09841fc840109da126421883bf1b2600741f28583142e2f1c0eb855303da058a06ec01d188230ac2188499003a30ac0f88a23144a058c06e8b6d0da20da20b1c3bf04c20fcc20083f91c662f1c08281690c8208fc1c44059880e01640b1418395e2160457a416f8b062c6a0b1c367086238bc39d876b06f6158423c4117976e16045d9410f8b022eaa045c21b07ba14b40f8834d0f321b7c04540dd96da30ac68a8c3281b300740c140a78b0630ea044c3111635009e0538005004e011c0448cdb15122e8c24e8e03025a04cc068ce57169902265d183cd00a22eb443c8a8900e62e5c01482ab0e9e31dc03f8081169a04b4033c54708920ed404c805f1372043c21684d1148205f463583830979011e0138005005a029c0238045174612742588af3079a370454483e70ea21d3c3698c771a3203f45798a89004a2e8c14382a70122338a023c027000a2e8c02880a7175a011424d8af3079a26e40338a89004a0f9c3a886d31a321c2c0828b4d00ea0184023406780ce05145a64067806e0e441314045974601cc5cb4027808a0014028802d014e009c068808900ce24dc21483cd093a0f9c3a78c7700fe0672033c0670112036402783c1079a1f5c06e849d07ce1d3c63b858d0ac503661f083cd1352127401483e70e9e31dc03f82a701062d1c0968215021202642a387a3076a111c2b785710f3e13dc27c8299108620746cf408980ce05bc54284b102de24fc06740678112019c1e68073172212741f3874f18ee01fc2148b4281130f340448cdb104611fc4138b9101fa2d1c03e8367106d03460538005008a00b4013811703160f043eb80271002009c08b858d07c2122c3a78c770ea21d7c1e680510ac626d42f4810900520a9c041812d042a151c3d183b502c615bc2b880d101b213dc27c82990545062e0b788e102de06241c781471cd106262c68a86822f009c08b8165879a38b43a78c770ea21c143af8073093601fc1538b43025a04643d185e9058207b40b180c913120a1a0b1c099016233141f9830102c601f208bc02700e621e454040278b7608340138a83134a01441ed80290b7607b407483c1173a23b45c787d71742126403e8627086214ac1248b4516aa058c08b84050ec2001c366836a82730fcc0b141178c4e1a440b140bf86d61512013c08919b62e74413847f004e01f45a28b8f06ce0f4c4054095901e2ba2022c18b014e02540028189022e011452c849d12b20f3402883e70e9e31dc153807f045a2b54023c09913b9011608b8189012a0014028802d008e04e42ee85cd0c860d7425886b7053a048c0488165008a05cc05f8d35047e1e842fa83f70cf6356c01c85df1085011e08b81890316029c04a8005079a011c0cf8a84808f0144048849b079a011c012819b071e23dc17987bf0ea214f4717419b804a126c1e688f705e61d3c3a98c770d9a16344d989af1c4d011e08d893f0b1a2a1c1c7857b15160f841f584f30076011c101881c822f062c002819b0312029c0c58005022d067e24e802513d50626053818b012a0014016819f0312203a0cfc0a7000a00b404a818b0312066e0398ae883130d6c06b811b0336246c4ed8188833b15ec5a74189806e0e4413e81b703120e1c66b838b074e35841b9419b80e62e4424d82251686064e0808d150da21d7403681918a861e1a0c5c005012a00b4053818b03220d6c5ce419195d62a0c012835d134a0144218849902360244014882d168a018404c81bb0322167c5c74191924a1bd4356418b800a025401680a706ba2694028818b173a190c25881230bba04e41de888107f609e421188ca83172bac06b80ab0f82024c5a281f902661b020b3c3a7075e243a04ac005005a029c0c88167031602540398ae90b1a34445784095822e34440fc83cd093a163404a8a86822f07e40398117150106460c5816700fa014403983bd03222ba424e84b9055e0fd41fd81f700e62ba44ac84b10af62bd44038213101906466e0807300fa05440c8418b82ce2bac03e814902a22d120b3c1930336062c576816700e62ba41c78431079a024471687510f7e375a0b3c07302ce2ba20c5c193031607e403e818d022e2a120c5c19b0326140c03e8073031a2e442bd818a8337064c3f4807d031a264a0c9caeb03f201f45ce8431093205020c8c149168506360fc818683172eac6ff8bae830f)) (q (ReplayFast.packedGroup 6 0xf441a480510b1a059c0b582ab0b221d3c58a8c7702c505ae1f1838f11ea13cc425840d08160fac2b582030ce206f4678851e82cf00a41e882ab0e9e164463b8b3902c739240aec08102b30854096862e82af1d3c0d780071a25027609d8445081e1ebc166809f09ca02720a0c35904021dfc6b2813d0c1e031614d82d6813b080422280c5013a103a09ec11b0efe080413e8d650c1e19342d685ab0802210413f4013871e0734009413583fe0502089c20117e904461e88110821b0e3c0864111804a07e422f410d89e613740e2851e81ef05041cd82f281730e3c63584c91cd20f0402f88f5028e262c05c40eb83ee092206fca7d1a1103661b186c881a704cc00140a780e62c2a022c63f09620ff4523402b808a0074015867d1b26008a02cc4ad021a04ec3b48173056e0b3c0c04045805601640538ba3008a034c6ff895681a719f42628bba808b016402280a78056167402c802b0b3230dc33e80a6815b1644056405980561644015867d014e0164056c58b1741029e1ca81cb09ba0be42928cbb04a2121a04ace7b01cd01662c9802b90f200aa01ec59b0f0100ae0158059007a0074053809500e62e642c084a8812b016401e801d012a029e1df80d8812b00ac01e801d00e6364c044c5890b36307201ec02b00b2035c044802d007a345c04a8bad135201cc5c8803707be0e443b2891b02b20e1c089840d0b520ea43148275132502560158059011200b4257803d01ae025408d835d02e22e3409e813f00e6029c5cb83df02b209d406940a781ae12bc1ae811b02e204fc09e812d171a00f419180a700e62d0c57483d103f2000a04ac089007a00b402c80d7005602544dc8073172e00dc1ef83910eca246c0ac8387022610342d483a90c52205a04ac08900b200ac01683230ef2035c039809500e601f401e81f900da1b5c384857b015a00dc1ef82ef02b21fac5a740ad8fd62d0a044c02b00b2022406f80730b2a02b206fcd170236224c06b84af06ba2e340b8813d027e01cc06f80eb014e3032075c07301ae12bc08d835d02e204fc09e8b8d1a2e224c05381571615037e06b84af02360d740b8813f027a04b45c6889306461654053807316222d8c08083d10946000c12188c4814f00dc1ef8391123609d41c3848915f9000e08086c100061082044c0a70056022403980ad9846166c62f8dff1cb1029e01580591a2e01cc05380890e3a3034519816313a5029e01580730112029c03a83431d2d029e3ef8b1081131654015402f86ce0f5c405402b90f201640158089005a00f44d284af014e12ec31f8d9307f60fd47058d77099a37140568669005d029e5ce83bf1b26007406b8323168a10d40538b8f07be1d942d4891b099a13fa053cd93174200745d282971d25022602c80a7005600741df8089161203661ef876501ee16a2044c01d163e364c04440a989e217ca053c02b00b2029c07e80a90e0610e40b4883301bd02a6053802b00b20364616810101510366323815c814f00ac00e805901b203ac6208d93014d03ae21c87ee81b300ac00e80d90116310206cc0d90c8e00aa06cc0590056007406b83231b260efc06c83df0eca246c08985a881b305a400e80eb0222066c1ee81fb01b1044600e8d6f180903ae5af818b16d900ae02c802b005a2bac25780eb01fa04d45ce843902d605a41ae864302ce1adc3148669022105ae07f846e826b040423740eb80b200ac0168aeb026a03ac21c802d095e1fca075cba301d62e8c1ef8037174a269401e80d707221d9448d8387022610342d4857712f60ea4314827481d72e742578b8f02d60d741918b45086a03aa0b5cb8f00622e745d283dd0a5205a423780f98c4e0d9c21a8df90e361cec3ae80f8826b269401e8163026a2e7439b812d15d62e8c6678b8e826b269401e813502c7035c0ac41358b9e2d1421a8aeb095e2e3c09a835d01d70f5c01880d7023605c409680eb000631e209acb8f07ae0d9c2e78b451746202c0b4402b80b200ac09a8b2082bb0c8c35f4135963a20c458e882f026905666ff866b006e12bc1c8891b19ae00ec57e840d0d1104d658e883106462b6c58483d70062104c04b8b1681bf03fc054c32316dd00ae0158c3f0afa310406f8dff0b1e30ea015c02b0152022c61e411186ba0c8c13e85728153016401580a9022215f46e08c2a82230444080832301162db2088c11102d207f403686d9026a15f4088816906ba12bc5b681fd01ae046c0b8812d0d82024c1c041358d861454160860682230f7c0fe81050c4e01b436b87090afa0c8c5b6843508ae0fcc06b83910eca0dd4089891a815315f409a402b80b212bc477815900561c7461487370cc2104c1c88511038e0c3a015c15900b202a401b866b07c60e443b28cd709ee00ac33083bd0f2e06941b883b90a7219dc05c40a982220d744088643015104460ae816903fa0444036415d8b9e104c35f41118da231cc36c86c303fa173c0888bfd16be1cdc0968c8882b3016433584af02ba37fc0ac835d0d3e204457e863d0846246a0acc05902ba37fc01b85cf0cd612bc47783e302d207ec0ac871d16d60e4466b840d00761a24109819515fa0b1427d415982d2189c0fd844b00b2173c35f815d1bfe01b436b87090426058c1928391114a22fc0ac886882c7163c5b4415d8b9e0574601899916d505762e781fd02ba) (ReplayFast.packedGroup 6 0x1cc5cb802902ca0aac5c9874f18ee020c0408215025a1644317802c813b001c000809c81bf000400383d100e6266c4cb8ae9013a00745cb802509460aac179874f0ea616345fc409d80e6037c5cc407d89ca17ba033cdaf09ca10040ad842c800f000404e800700a2019c05c807d01ee00a41e8869305561d3c63b815d010503de03e801d01d901f61f0801d0782017c02889b9169a12dc5da898b0272128c15587510ebe0494272807d02061742033c00700a202e400e806701ee173c34940f7803a019c076c591004d019e03383231769019e01483d109161d3c63b8081025a0144033409d8002027400383c10fae05fa04ec0070782017c735811f00fa0274076843502060d5408b83df0a6a206401684af05aa046416284a3118103b65a785811695027600382110bd1001e04880ed000e027400e81450b1a057c32e8019004a128c6d380f701920e0403e415f85fa2d2a04ec01d013a0f840288aef12b20f4401484a305561d3c63b8083042a057c1c788f509e60fac44684850ae9057e00e87e915e5027604e802508da00a4416814b169902762368166800f03b4003809d028a15ec17e8b4e828b0bf45a640ed80a2051400e83e102d60c8c4d680ed02bd05ae00e816b004a126c1e68da705e603243e087d482d711b400e816795e6052e2c88046828b001c0a2891f06462ed42ae8bb6828b11b44ab8046800f027425183d109c6009416c82f3020a001a04ec0df15e9001e03e81ed1aba04f2000c09d0002001a070c58d1549000e08084350005001e00380e100e6375453881450c0a2a3a0a2c3d1003a03ac55340e180e6001c5548d6b001b15ec5534007828a052c0398a5d094629c421a83d1003a2a9c0c98aa30b222aac070852b0db61aac003800d02c5052e03981450296129c24d8518829705140b3801d154e164455589450b9e2a8c218813508322a3a0a2c14502ce05bc0b58073029505be0398aa882d7059c0398a71086a04040b584d512fa0c4a0b5c0730b022a920a2c3230289059e0398a5c828b1d640398aa9028a2a8a0a5c55d154d051624d816b1229000604e800081cb00740bd40038a5a07d4162839f0ded00061a48051029600040b8818101ca004c1ac81450b1a164456680031586173c4088a770c3a128c21a810108aa1d8c07040038b1a0f4424d816f000629da0a2c013028a060c562414582ce051453c416792a21062072c17100022b3c2c68e231595000e0998d1500061d740c840a983f21b4c072843d00d900060b88167000206040548013030604140ff858d0b2201b456686d70b9e128c384872314ed060e564859709460aac56887510b9e02843af818514f102a64aa8acf0b1a16442518acb15a604d4054843514f50606534817b80260602000c1710001059e03a8a9b0b1a004c54b400182f6004c0c0818302ce00020c1c1ff0b1a061c5614167958a0f4408381668303299c0bec58d14c9000608283d1158a000453c417b94d22b3c0c68ac682e300740b88e6b159600742cb8ad30c82384a0b8c01d14d2007454d810502e229ec21a875507e60aca0b8c323003a2a6c0828ac70c9e0aca0a5c14b078235ac3eb8e08829701440a5413d826209f4271813c8297052c711858109a6191c2bd8ac882df253420c416b98ee088474f8730829715ec0a54155847a00220a5c155089605ac533807514f22dcc21a84a31be6052c1f983ca8003399c09986d10eba000c034851300020ba41dd416b9cd6112c0b5817b05660fcc2c0897114ed05ae1e78a5b14ae16cc1554155820e0c8c1e7815514ce01d45628167893604144a88e21061a38741f9812d1b6234720aacd73020e0264159836d040a113204ec0df013904f670782ee82730fe43ce40a9827602a207bc1ff01ed04462c68b0e821b03ac5e6409d889601441a483d1005201cc04e810d0a7604444b98b1309460aac3a8874f0ebe31dc040812d02722cc41918ae3086a1c8c5828359040209f408d877f027a187431884af08a205cc1f9879d189213940aa413992e601fc57184190f1a2c1409c8db08223044408640a9895e0f7c1c784451c5218a4248840d081606f43348cf10a4a02a428f410d80a204344b98b3b02af0efc0a0c2050739043601483d100a2043415984e3040a0aac3a8874f0ea61b4c63b86cd09fa3464040878301fa041409681a91b5a1c9c6c485d902fa09f44f486a516b5043652882ab0ea21b4c27e8d1916fa04140a0401382d6004a04ec157004a0074039805102ce02740b8810d13e627dc0b74171948a290c0b7c1af0555027600e80730896140c0b7809d09460e9c1f083e314920e5c61184b3124d05be00e802907a20aac3a8874f0ea61b4c63b86cd1a32341c3c18105042a06a44c780748283106403a409d80520f4422584a30556369c3a8874f01921b4c63b8d19010203f4082812d00ea0d640b88141013a12ca0b3c11102ad058e29581f919c21e64368821518ee36a43174157803a0d240b18157165e00740398b1107c225bc01483d109161d3c63b8e49010201fc10a812d15c21064126878d0ffa2022009c3e1071e212c009415780e60f442c6816712b625740ab8b0c82cf0f44086896712d62cb40abc2ab0862055a0b1c01d00e600a41e8834900a2058c588816b166a0aac3a78c771c92020410a812d0c5e2d420b1c0730052)))) (q (q (ReplayFast.packedGroup 6 0x8c404880c500aa00042cd803d166901561c787d7074e212c17c83790166034402a814681a308c411580d0818b35ec06240d1842e21ba062c7a900020efc00e87d70b12166c06e81371899019e09c83a90886019a05ec3d104e500f609b803c81531654000407984621674002406b8b120002006c0ff0879001e1e281210dda17c4256843900be0f8c3d585af00d60ac2000c00d000e000454280731502014405e8007001a02a40008a8500a2031403c8a88818b001c00688e08153001c0068001150a01440398a81015202f600e808303122a22054c007001a29640008a85015235ec54440a9801a001c093406b878a017c4e4853707c204842f884ad0dda07cc2d7840b0e8d0036006806b013b02d470f406b801a001c000809d00d5029e2248066813b00745d680731722014405c899280d7001c0008baf00e62e4400683c10fae043a006c007001a01ac00e83d1013a345c5da88f70e9e31dc3a2807f025a034204ec01d1a2e03b2041c3bd0cba23d41c780170bd60dc43fa814680d7001c006807300d6020c04e8d7b178102766bd84c6810733f402885031a2213744cd899d132e2ba45cc8b970baa18ec11181610fa501ae6d98800801b001c0488001001a01ac00e814b175901ae00e8bad132601cc5c889a900a201562ad8503071e23d427987d709ba171c2058891111e12d4275877d0e96130c2df85bd0ce21c32006c001000e2bb40398b91175e16042ae8bab1cd62eb2003c0070002014402a806b0106081c039894505ea003455440838002001c02a806b0106007403d80731b660382041c001000e01540358083097e01ea041c16f00e6157452e407b80e62a9a035c07315410156003800100a201ac64b805480d7001c000805100d601540728013003a345c04e807b0b1a13d4710407b9a2e05443a8874f0106254453c8ac500f6399c03a408382a2020a04ecd1702a22b0c564894d14ee01ec0a48a9680d70144003800100aa01ac6888d7b1c122b3a041c3d1015101ae688817d0b1a045202ac055003a2af4009858d1575015602a8abd157e39ac71f40558af62afa003c349000d00864c580158272019a003c007000200540108e1f00e6007460681f900e60f4400e8c0d004a1f4c17985910da212746088c7700aa3022010c05100260084035801d0026345c041801d013a07b40a881f500ea0d6403d8d6505361c4a04ec3d1004a0bcc04e849706c602965c680ce813b0f44179859701ed020e62a88f70e9e31dc03f815116f101ae028801300d6008203dc6350c6e1dfa035c05107a2009429581f90f320bcc10a849708c6033a010c025003a00841e8806b188a020c47b8da705e61d443a980c903da1b4c3668d19125203f40d48bf51a5901ae00e8c4b0b2e314c1b1866b014212bc2e7869f15fa172421180550dbe1b4c68c87d301fa2dcc0f68bf480ab0f4413681590e890086010858d004a28bc5158c43035e23da010c58d004a0f4401481630b22313a00ac001000e01440108e1f00a20054010404b9aca18dc0628238802b004c00e8015166a25bc2cb80e91679005668b801302a2163400a8adf05ca2cb2010c0a7003a004c05e8b24802b127459640078002001c00a8d17014e1cbc0128073181e157429682210b0230343cc8c0b040a138c0e283bf03ea0fbc2d2818f179219040258533198d005600080071a2e0054010805100aa314410283bf14720e7202ac3d100aa01ac102802507be0c8c09e858102ba14bc5b8406b8b02312a02ace231cd6045a00acd170042157400a807b146e00a41e880250a0607e44e2874d0a561e6410f821d055a032c640402180a2008404e8afe804300840ee8d111af63682010c96302ae2c9a003c001000e387c0398c0900e6303c58388f6800f00040288007014a01ac010857b0b1a344462b402187a200841ac8123093a037a010c0250a760f4402a802108ed015601288f7093a0152052c06b013b15ec2c68d11166d01ae0358e2300f501ae1e88aff0af600945f38c47004307fc4804007800e008403580a501b2344404e40f7893a316a06fc02505e60f9c0f6874f0ea631dc366826d04b6037a04ec02507a202741f3874f0ea631dc366826d1252085412e40d9949e2cea052c06b028a344401283d1013a0bcc0f680a480d708242e285a1076203dc094850480430f440108c510b0a01ac62940a581b20f9a035cb27004a311404188f700ab0bcc0f680d8804339ac08f820907a201541f380d900410156104849709260d6432086bb0d6e3acc0354007800e01546bd8d1100ea00941e880a5013b02742c0849d18b103663a986cd0e9e31dc012826d01b224a202ac055028b2cec2c08d111669015673580550c7e384a07bc0f71c15015602a85811b29015602a8b38800f0f440038117822e01d2003ce6b077e05140ad849306c6057c00387d282bf009436886d518ee1b341368929042a06a4102825882bb0884626415b804a0f4400382f2828b1f5c08fcb290b022c9208bcc51164e009473840f786da212a06fc0290fba369a003c1f5000d027624e8c5481071274622400786122f9a000c0070002020c00e8a89127e01440398a8107c202742c8858d005a2a1c33584f307d615aa04ec0ed1511020e00080071516065c000800700e62a045458e6b0b022a1a003c0070002037c04e83d1003a) (q (ReplayFast.packedGroup 6 0x7fc0fd80818aee03f2029c5b9015100d604787b3030215dc06d401781d605a2001c23100a2013c00184dd038a005c15983bf0e31005e2bc803107ba005c01a8183004a07c42968a1b024e0c8c0bf40358a5215e4281803107ba286c029814b0342067c01a40538a52112c2bc850300620f74711832302d200040ff80f9039604440e48052802f137400b835f02c1005e2bc83790a06387c0fc819d0336014c054400386f22dec0278003002e061407e80ed037200d6012832c802f0f74749873f0e821dbc3738017006a15dc0c1817f1b2e101c3a18431093215a423c403586f20e5c2bb844f02c1005e00b8577030600940f8801b8646049a00bce930e821b9c274837900620f7470f832302c202a408b825513a2038c040400380620f740018017030a03dc29482a51436057200bc3790ab613a41528afb0032005c00d80350156031c20a816903be04142bb817f080e27544648107024d000e01883dd000606140728529054a0c8c01e815d025202640b4400387ba0a9457d8323003202ac0b481df0aee000c09341df8aee058204cc26b01f1013e024804f013200ac03a819105a21b7c38281df034639ac06c81d502a60c8c098818f126a05a20efc57d00e902660d38049013220840d140998a5a15e40c881a7009200cc1ee8e2302d203ac0c780610646041c04c81530e8603643eb823d07520022027c04d009e077a0abc1690896063c00081331a4e1c8a027c1a70092055c02741fb84421e6a0f9c4df08020c4a0f0c1e102dd07c61b383dd086a040438589d10da231dc38d85671a0d07be22b841708a907b608281eb9afe01a20f2c627064a010a0f1c0250e6902de658834b016d01be0ff806e83bf160c03a40338066077c1a4816f0f5207862be816083bf00cc0b141dd810a049a0edc935024d076603d81d78afa060a0eacad70ff5000600086be83a700044d541d180021cb20e7c001090507360008828839700044c141c9800225fa0e3c001128d07060008a1c837b000461e41bb800230e20dcc001142906de0008948836b00044c241b38002287a0d7c001140d05a60008168834f00044af41a580022c7a0d1c001163906860008a0c833f0004504419d800228120cdc0011401065e0008a26832b00045114193800228620c8c00114bd063e0008ada831b0004590418b800228a20c4c0011449061e0008a0e830b000461b418380022aca0c0c001180505fe0008c3082fb000461f417b80022e8a0b8c001174905be0008b9c82d700044d141678002267a0b2c0011349058e0008b1682c30004614415f8002280a0aec001184d056e0008c2c82b30004612415380022c620a5c001155d051e0008c32828b000455a413f800230aa09ec001188104de0008b9e825300045b4412780022daa091c00116d904860008980823f00045b3411780022d9208ac00116dd04460008a72821f00045af410d80022d12085c001174103f60008ab081ef000461740ef800230ea076c001142103960008a1681c3000460240df80022ffa06ec001153d036e0008c0081b3000458440d180022ff2062c001171d02f600089f08167000460340a980022ab2044c001156d01ee0008a8280eb0004575404d80022c6a024c00112c100ce02480f50056074408580010056023c0e88cdb12be2584584811d01ae24f4019832f02da2c64590812d07a901260008049162e309c1a48583173901262ad811d00920f147028d9112f6160c02a404980020134015804914bd01360008b1b023a01341028074809300044af89611a2e05440678b1915b6125c258804916410136000804c80eb0bec2bf8b2080e70ce4518405580022e842bb8ba2809f00046d1404d8aee2c7201ec23100a20132000c001007a00aa026c08f06b228b408d80d7027e01ec478403d800235c4000808f009e01540398089007a013400e89f903860aac3a886d315f6035400c8ce5044e02ac12b846700e9022600081c3009e00746b8803d00e61894606406b86b2028434f806b0c7a108a01ec03d058e000201ec0011ae216340398001009e00f402b8bcc807b000402a83d10b1a01cc044844b009e07fc0c3859100ae00f2044c001009e015c039858d054a302a035c06b06b20284257831680f7006406d40558002023c6a8800110f2013c00e807300aa000203cc08f00ae12bc47782f701a901ae1b1866b095e2a4a02acb1100ae0442027c0010056013c5ec8000809f013c000802b00e601546108073000215e46de4055809e0004015857b00e600042bc8db8809f000401bc391006e1f2401540018152000201ecc1f1826173c01e40478242017c00385f10dda1f8414485af02a617f434f403d981604345b04001807a000403d8073003a000401e806b15510006000803d1c3d00060008073007a011c05e8c0c808f011c00e800100e600f46ce8088808f00f4059804700d60acc2718211003a01cc4fe83c71bc9011e00e800100e600f40358c0f1626007403989fd05660fcc2518d850db604c428b810517a100f6027803d00d62b3c0238001016602e40774047809e00f40008951016608c42ce8ad100d62b3c07784f307d62194023404f807a007473580010b12166c565403d807a0f0402f80c500021f5c059823100f21ffc0278020807b0314000803d1a220f443c586df0da636143ec403d8002) (ReplayFast.packedGroup 6 0x5fc30c87410dce00c41ed81b302c227540528126801b0a94015400b801a0044019800b0096037c09b83d703fa340c3cd86d50d9a08ec651400b804e00cc008800d07b60184005850307b603140b3816b013501861ed8011001a002c02ec02b00f5012e015814a8067053c013c00d004e02b400680138b26009a008c00d02a601d401581910052004449781628023069c0a98011010603640ba81ca8023069c02480e90125003600880330462014400685030026015c02581a1033e07e406f80bb0295012e2188499026a388c0b4401f9c4605a4689875d04d100360088033009607e400f81d1023e01740a58029004a1f4c3a686d50dae1b3438481e5001a0c9202ec101011e35c406f836707ae035c0e1805d01fe1bcc0b4401f8022012c0fc80f7030e00cc00f80df006201840a587d30db21b5420c83ff0d9a05a429580f280c3012c01981870896023c06b8107065e05dc03084b2803f061c00f404b802200cc2188499009600a4012882d026a05a403987c101921e42039c025005204a43bf852b03f2338430e86d90daa0ffc36680be809700cc24c843107b60044225804b010e023c03984b301ae33e40b486530c4e09a441c892c810f03b406e4073889601860478363046201440e1825f19ba0a1406a404b9ae207e41ed804b01a60442025c1b7003f08c40288008802300cc118805102a60044009805701b223b40c840118066054c0438191002223b406c40118066054c04381910896007c00884b3039e063c099849907b614ac0ab8359023608043bf804b1aca01cc46e4011831e12641ed852b02ae0d8c01482011aca0b0438080110a7d007e118805100920026030801f00120ea422380a6810f00cc0a9808f0f6603b406c4033819e08c40288033033a066c0ac83db010e140c009805701a2026c054408782b206bc1188051010e02a4012879119c203243688c770e7201fc1538619022e04b40688d010f1a0fe41d480a6810f05641ed81af011e1ecc0688031080e186439f87410ede1b9c0528117026610dc0f48481010e125c1768659042a0d8c3fc40a581ae023c1188051020e0cbc0bb816d096604b467b81c5010d00ce067803300ae03d204dc3030e761d0436986cf0dce06fa019c23100a200cc01f80a502a204bc0c3844f023a026c1cb412f814a00fc0a1812f19bd050e1ed85eb05420a6c2f281b501ca062c0a183fd026617b446c88db0836078a097c23100a2047404dc3fd06be0ef467e84d1193211a404d81690b6e07fc403874d019204ba019c0a5054a00cc07e40a5846201441b184b10149033e118805102a6058c067818d093e072404180d903d2072e0a8818e8393024c067c4b1009208c402880ce838b085469b41bf9c4e1f4a0dcc11b022506ae2c9808882ab009468181ad060d03fe100827d16ba1f1c30f40638e723ac472d83b500c503e638481ee81e7009431380be81db00c4295803481c706b433940cb9992093a063c593022903062c9815a817b163c09440b782fa02cc4c8818c81632644068409b813608e2055ce110181028e311817c81330eac29c8537085a0dda049c04d0117162c0c640818a72204a031c537100a100c079405580a2004a019c58b01110036006816880070204001855b00aa001666180048007000c1e080a30116018c0198055012604dc0bd85290e8603143eb809880ab0154040c7a90005015602a8003078202042fc81688103020416886df0e0a15f419181da8103022c0eb4055800604941ee808b0006018c0198093005201540b480a302f60f0429487d7018a0c8c040810c81470d24001405580060d2402a40998aee042a049c34900f5022e43c80028103040c07c404f81fe028a025c8a7016d00161188004806b0f4c50d4009820e0022006c61d0efd000e02783dd000600ac048800d006a009402584e30442341c36e86df01921b4c23d806900b304140b4404b811600ac01a83dd02f608840fc879a806b022c03d400d80560f742ad80350a0613740068025009614ec115822110e6341c36e84c10dbe1b8406480cd01961d2c38286cd125206a407a8939033a066c0b7816903560b0c0df404b805603d40f0400d89ba00ac03d81c7036e02a40258cfd03b2175472e8e0b0c7607546bb8169029635bc02c800c806b0f7401a80250102088468386e10d9a24a46bd815d035a05ba040c55b03c2345c013867d004500d601580a91af60762001c04f046201440018035010208141df8e6b017a0e72040c579046201440408093004a388c0f68168812715e404081c509ba06dc0c180dd0fae0e3c1d683a905f2024c140810702a9020602580251a121b7c3698ce1030234440b0404b81ba344405440358462014402783dd006a138c5ec804b01020264082816908f6032411086dc813300940f54081877e08140db839c80970efc159820509c635ec0f983f9035e378201ac0030462014402783dd006a012c0408183004a08842968d090f321b7436f81f501921b4c0b487c10e16049a040c3dd0a5216e4040409387ba099c088822103f203ac0b4820106b2046c3bf8d65117a183c75c40538862126409a404b806a0f74025818302c2088436e80c91a2e04741fe815102fe1f0c058812702d2024c07f841c809700d41ee852900a60d7c0a884d1013205a410083590136012c3bf409987ba))) (q (q (ReplayFast.packedGroup 6 0x2e007800b002604da005c3db00020044007800b024a05a4009805102ca05bc29580eb0e86043400480c480230004005803f0139003e1a4800080170004005800f0296071c05c80dd002202a41ed80171382017200bcdd5002e0442008c00f0296071c05c80dd192e03c402e400f80ae00aa005c001001e052c07e83db002202a400c81110016005e3028016803303f46ea800a802303f464b800a801f21e4000400b8b1e0172000c00b0002068c00d801102c2003c0158183005200941918127086a040438586d10daa1b5c39c86cd0e1200640c083d706fa15b46bc804280331c2c36b87090e3a06cc1f1838f0cba13cc1f5803b10ca05f41a3801902d1006e00081a300160614007802b02f6060c0d68029004a1e0c36586d300220584385801a801f000438e81b30346002c1f1801102c2003c0c180271ae205f40c0836707ae0c8c0938435007a05a41a3875d0e721c6c235852709ce109c06a400f80520094191812702021c2c6db86d50dae06a436687090086032419281b90c3a05a405080a28003002c00780010056024400f8d17005e00940168323006600dc68186d70e1200e406380e7016d00e668186d70e121b5436686d10e7200940148039021e04040f2816906ba046c6498270807312bc4f1403787c601440b2810d018a1c2c3688081008100ce058816e805b007c005800f0002345c017802500520f8c1c7865d09e600ec4258323006600dc0168d030daa1b5c3668709018e039c0f2819702d20fac00cc203003100b60868067005900de060816e806719ac0658656805f00ac02e8033038e06dc27983eb10ca06aa00fc0010056002c0c880750052345c0b1801f01b20f5c1918097031d007e005800f000201d40d3804907d613cc43285930319006600c806500710006007800b003e00bc68b832300021b4402580290462015402883e3009a020401b8041086a06d2000c02500d2388c000404d804a043c38586d50dae1b34384804301ce0c9418f80b28097345c012823100aa01441f181af01a2020471b804180c63ac426c8098805f08c402a80d907ae345c1918e23005d00de1eb8367091a1c6a017c163031e10d41b3816900021bca00fc23100aa015c0c880dd06ce0f5c0188d17015200bc04484a50646044421a801e805f0d9c2e780a10222099c30e852b086a37e41d2873b01f1003e005800f007e00bc048803700220104025810b0b2603ba025c1550b1600b2020c025005212bc2e7804b021605740948d0302021b4436a86d718ee1b3438481e502d20d7408d817702e6213c064812d0081012e012802902aa05bc086870b0daa1b5c36687090086079406483a102d100de026858f00e900be007800b0022012c012802f006e01ac005800f0052004402d804b006e00bc01283e300b205a400081ff00de013c36c86d10daa1b5c1ff86cd0e1203cc0f285271d62043a02cc029004a01cc03081af0efe01642d68c7080b70044007800b00960094017803700b601ae0ae80ef0252019e0808621094a237a02dc00b001e00a4008804b006e00bc012805b02d200040ff806f009e1d3436c86d50dae189c1ff86cd0e1203cc19283a3022a1294134405b801e00a40058011009600dc017802500e6016c030c70b02021b546db86cd0352010c06481b880b706bc09c8058805f003c008800b005e02841b1869f0b92173c012816900021954037853908861b44173877118ee1dea017c00b095e0d8c5c6802e80970134025808a80b308c4028835904021dfc08d827d1aca183c32684e5080220fa025c16300920d8c25785cf0cd6063c017816900021fdc0fb80eb0a72110c173805b0ee100be05083630d3e17242fe828b1d6619ac2578afd0b9e08c4028806b040218c416b807d06321104751400f801e00bc015805d032200ce4c880dc805f003c0058011006600bc06e80a906ce0f5c1918111086a012c044892d01cd012e1eb8367095e24644f1402f8016009c01b804b02d2016406d815d005e04a202cc00b004e00dc0258169009e162c059802f0229013e2c5815a8097012c072803c8097012c01e811b0b4e16c42f281b50316193408086210bda2352025c1af007900de191800a80670044007800b032203640b183d70646063c02480eb007a05a2013c23100a201e2008cd170015003e0058011004e00ac02e81b7038e07f468b80a906460444133806d0db21b4436b86c318e61c240738089001e04b40338770801f01740fe8e35001e373a013c00b0022345c1918033004e35c40fc811104ce025404440339a2e0c8c1b184af014219ac34f8d710c3a2bf475985c903f202a408882670a56108c21a806d0db21b5c1ff87090a8a212422b40279ae202a2008c0370321002e008800b02fe068c0c981c107b600940138503006606042038303124a05d439d873f0e82032406681270ebe1d243b786cf0dce05446518d97054e34040b0819907e610c424c856508a210ac23c878f0b8219fc0a64033829e009e008800b034600940bf8027030224940ba80c9024e05446808cc502c20fcc13e80590a0d009e008800b030a068c012817f004e038c0bd40278022002c0d180250e3a06cc0bf8029004e05844168009024d009e0bf802507b60544093813300fe05e436f81a90de21c140d8804f02d100460058183001a002c0158d710302) (ReplayFast.packedGroup 4 0x44a005c003000206940128029031220b420c81228013000c0008145004a054468b8123028e04cc1ed814902f205a40d481b0800f0004001800d027e00ac0de8d71038603841eb803101ae06e40b4852b01d600d40a383230245000600e8007000221e40c18029078238140bd800b02c21c740d9805f024a05a410b800906460084093818102060b1403b83d70dc605f40968d3308e500260038001078221e4702812502d205ec0c1871d036605fc1ed80850f16049c37080090e7a0c0c0c0400b800e000438e8011000e0004005817f025605a4046817b08520772005c8150001001e000805f00160f044c5800f007e0f8c092816903ee004c00380ab002a006416a801b0206005a00dc05f0782262c09081b5153202f200bc627058a005a00cc349024a0f0402f898b07c6042409d80fb088a24ec3d7855f0ffa0b4c04f849509ca36bc061828101720ca200ac12502d20f0402f898b02be06bc1918015022e26dc0684007824a0f041f1805f102a001c67e88cf1bd6011a009c001069204940b4800b0782017c4c583e300a2004405580130c4e0c8c08c82d503a6043408188c2802f23ec3f380711185004e1a4816e801f002c000800f024a05a402f83c1131608c401581c7036e0c8c00a81cd0cde0372008c12b000d003e000834900b9)) (q (ReplayFast.packedGroup 3 0x400180050782381440181708017345c004c0090002000c09f8147000e00a400283c11c0a24bc0b84009800a00040018147001203840ba84290245002605a8004800f000c000800510f20512002c0070002000c0de81a5028a00a4012800902e2340c0aa86d50dae06ec3668709001605a407a813f03ca048c19180048017000c000814502e2340c36a86cd02aa06ec08d80251252348c0d480c904fa13740574009800600040d28007028a009401481bd001204fc0058169020a01bc36a86d70d9a1c240f281230646014c0a3400b8236000c00081a5004a002c0a38323024604043858db70daa06a43668d230192) (ReplayFast.packedGroup 2 0x40018005000e00240a28171001604fc0c487a9026206940488169045600940828217109a079c083812280173674022802302790026002800100060efc0ca81890281001e0028bd9005500160008003037a002400283c10002000c0038029001604fc00680e107ae38141918171012e048a006c0051bd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25419 : (runProg 6 (evenMask 217) (s25419,get4 s25419 0) p25419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4226,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1132 82),(R Z6605 u104 104),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R Z7772 u104 104),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,Z3105⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4847 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u74 Z1352 74),Z6820,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2408,(R u56 Z3266 56)⟩,⟨⟨Z680,(R Z5470 u36 36),Z680,Z680⟩,⟨Z1531,Z6988,Z1531,Z1531⟩,Z2646,Z3510⟩,⟨⟨(R u82 Z911 82),(R Z6262 u104 104),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1791,(R Z7635 u104 104),Z1791,Z1791⟩,(R u56 Z2865 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4502,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z6621 u104 104),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u44 Z2233 44),Z7794,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3172⟩,⟨⟨(R u74 Z486 74),(R Z4902 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1392 91),Z6850,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2443,(R u56 Z3284 56)⟩,⟨⟨(R u80 Z712 80),Z5750,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1554 27),(R Z7015 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2697,Z3589⟩,⟨⟨(R u91 Z971 91),(R Z6462 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1883 37),(R Z7663 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2915 57),Z3881⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4690,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1214 56),Z6681,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2313 101),(R Z7817 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3199⟩,⟨⟨(R u91 Z548 91),Z5131,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1447,Z6873,Z1447,Z1447⟩,(R (R Z2564 u18 18) u34 34),Z3321⟩,⟨⟨Z766,Z5986,Z766,Z766⟩,⟨(R u91 Z1598 91),Z7332,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2764 56),Z3651⟩,⟨⟨(R u82 Z1026 82),Z6489,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7685,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u57 Z2947 57),(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4796 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1254,Z6725,Z1254,Z1254⟩,⟨Z2376,Z7851,Z2376,Z2376⟩,Z3234⟩,⟨⟨Z621,Z5333,Z621,Z621⟩,⟨Z1504,Z6929,Z1504,Z1504⟩,(R u82 Z2585 82),Z3385⟩,⟨⟨(R u80 Z818 80),(R Z6072 u104 104),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u80 Z1651 80),Z7366,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 Z2811 56),Z3745⟩,⟨⟨(R u21 Z1057 21),Z6521,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1996 101),Z7718,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1136,(R Z6609 u104 104),Z1136,Z1136⟩,⟨(R u44 Z2179 44),Z7782,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 Z390 80),(R Z4857 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u91 Z1378 91),Z6826,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2427,Z3271⟩,⟨⟨(R u80 Z699 80),Z5587,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1535,(R Z7001 u104 104),Z1535,Z1535⟩,(R u56 Z2652 56),Z3524⟩,⟨⟨(R u82 Z924 82),Z6282,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1814 u97 97),Z7640,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u56 Z2869 56),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4542,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z6628 u104 104),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2242 44),(R Z7805 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3180⟩,⟨⟨(R u74 Z497 74),Z5022,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1400 27),Z6854,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u44 Z2452 44),Z3296⟩,⟨⟨(R u74 Z716 74),Z5789,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1565 27),Z7025,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2703 37),Z3598⟩,⟨⟨Z989,Z6472,Z989,Z989⟩,⟨(R u101 Z1891 101),Z7673,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121),Z3903⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4744 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1230,Z6694,Z1230,Z1230⟩,⟨(R u101 Z2322 101),Z7836,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3203⟩,⟨⟨Z565,Z5167,Z565,Z565⟩,⟨Z1470,Z6878,Z1470,Z1470⟩,(R u98 Z2570 98),Z3351⟩,⟨⟨(R u80 Z806 80),(R Z6000 u104 104),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1627 u16 16),Z7338,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2788,Z3666⟩,⟨⟨(R u82 Z1030 82),Z6498,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1958,Z7699,Z1958,Z1958⟩,(R u121 Z2973 121),(R Z4027 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4803 u8 8) u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6729,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2380,Z3240⟩,⟨⟨(R Z639 u5 5),Z5401,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1509,Z6973,Z1509,Z1509⟩,Z2600,Z3401⟩,⟨⟨(R u80 Z822 80),Z6086,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7373 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2821,Z3750⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6528,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z7722,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 (R u91 Z3040 91) 121),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4358,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1140 82),(R Z6613 u104 104),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2219 u108 108),Z7786,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R (R Z4863 u8 8) u36 36),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1382 91),(R Z6831 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2432,Z3276⟩,⟨⟨(R u74 Z703 74),Z5606,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1540,Z7006,Z1540,Z1540⟩,(R u56 Z2665 56),Z3564⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z6450,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u98 Z1848 98),Z7654,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u56 Z2873 56),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4598,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1201,Z6662,Z1201,Z1201⟩,⟨(R u37 Z2278 37),(R Z7809 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3188⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5039,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1421 91),(R Z6859 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u80 Z2477 80),Z3306⟩,⟨⟨(R u7 Z738 7),Z5851,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1584 91),Z7029,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3616⟩,⟨⟨(R Z1012 u18 18),Z6478,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u101 Z1896 101),Z7677,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2935 121),(R Z3986 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4762 u8 8),Z185,Z185⟩,⟨Z1239,Z6704,Z1239,Z1239⟩,⟨(R Z2350 u38 38),Z7840,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3207⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z5177,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R Z1494 u85 85),Z6882,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u98 (R u82 Z2577 82) 98),Z3372⟩,⟨⟨(R u80 Z810 80),Z6020,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1631 u16 16),Z7342,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R Z2801 u120 120),Z3690⟩,⟨⟨Z1034,(R Z6503 u104 104),Z1034,Z1034⟩,⟨(R u37 (R u7 Z1962 7) 37),Z7703,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u121 Z2977 121),(R Z4046 u8 8)⟩⟩,⟨⟨⟨Z287,(R Z4819 u8 8),Z287,Z287⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6770,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2389,Z3251⟩,⟨⟨(R Z644 u5 5),Z5409,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1515,Z6978,Z1515,Z1515⟩,Z2623,Z3443⟩,⟨⟨(R u80 Z826 80),Z6093,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7384,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R Z2856 u120 120),Z3756⟩,⟨⟨(R u21 Z1098 21),(R Z6572 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z2112 u97 97),Z7726,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3074,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1152 21),(R Z6617 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2226 44),Z7790,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4887 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),Z6836,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2436 44),Z3280⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z5691,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1547,(R Z7011 u104 104),Z1547,Z1547⟩,Z2688,Z3574⟩,⟨⟨(R u27 Z941 27),Z6458,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1878 37),Z7658,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u56 Z2877 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4667,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z6668,Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R Z7813 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3195⟩,⟨⟨(R u27 Z518 27),Z5082,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z6869,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2523 121),(R Z3315 u120 120)⟩,⟨⟨(R u80 Z753 80),Z5966,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),Z7033,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),Z3642⟩,⟨⟨(R u82 Z1019 82),Z6484,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1903 101),Z7681,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2941 121),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4784 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1249 u120 120),Z6719,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2355 u38 38),Z7846,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3211⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z5282,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1500,Z6923,Z1500,Z1500⟩,(R u98 Z2581 98),Z3378⟩,⟨⟨(R u80 Z814 80),Z6056,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u80 Z1646 80),Z7350,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2805 u120 120),Z3727⟩,⟨⟨(R u21 Z1044 21),Z6513,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1972 37),(R Z7708 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2982 121),Z4098⟩⟩,⟨⟨⟨Z297,(R Z4831 u8 8),Z297,Z297⟩,⟨(R u74 Z1345 74),Z6776,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2403,Z3262⟩,⟨⟨Z669,Z5443,Z669,Z669⟩,⟨Z1525,Z6983,Z1525,Z1525⟩,Z2639,Z3460⟩,⟨⟨Z830,Z6249,Z830,Z830⟩,⟨Z1765,Z7392,Z1765,Z1765⟩,(R u56 Z2861 56),Z3776⟩,⟨⟨(R u21 Z1105 21),Z6592,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z7731,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,Z3100,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4230,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1133 82),(R Z6606 u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2170,(R Z7773 u104 104),Z2170,Z2170⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R Z4849 u8 8) u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6821 u104 104),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2411,Z3267⟩,⟨⟨Z681,Z5492,Z681,Z681⟩,⟨Z1532,Z6989,Z1532,Z1532⟩,Z2647,Z3517⟩,⟨⟨(R u82 Z914 82),(R Z6263 u104 104),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1801,Z7637,Z1801,Z1801⟩,(R u56 Z2866 56),Z3816⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4506,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u7 Z1167 7),(R Z6622 u104 104),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u44 Z2235 44),Z7795,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3174⟩,⟨⟨(R u74 Z489 74),Z4906,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1393 91),Z6851,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u44 Z2446 44),Z3291⟩,⟨⟨(R u80 Z713 80),Z5751,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1558 27),Z7022,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2698 u120 120),Z3591⟩,⟨⟨(R u91 Z977 91),(R Z6463 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),(R Z7664 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2916 57),Z3882⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4722,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u56 Z1216 56),Z6689,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2316 101),Z7833,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3200⟩,⟨⟨(R u91 Z554 91),Z5136,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1449 21),Z6874,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R (R Z2565 u18 18) u34 34),Z3326⟩,⟨⟨(R Z776 u71 71),Z5988,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1603,Z7334,Z1603,Z1603⟩,(R u56 Z2768 56),Z3661⟩,⟨⟨(R u82 Z1027 82),Z6490,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1939 101),Z7686,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2950 57),(R Z4018 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z4797 u8 8),Z247,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6726,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2377,Z7852,Z2377,Z2377⟩,Z3236⟩,⟨⟨Z622,Z5356,Z622,Z622⟩,⟨Z1505,Z6930,Z1505,Z1505⟩,(R u98 (R u82 Z2586 82) 98),Z3386⟩,⟨⟨(R u80 Z819 80),Z6080,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1652 80),Z7367,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u56 Z2813 56),Z3746⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6522,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z7719,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4290,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1137,(R Z6610 u104 104),Z1137,Z1137⟩,⟨Z2207,Z7783,Z2207,Z2207⟩,(R u121 Z3136 121)⟩,⟨⟨Z391,(R Z4858 u8 8),Z391,Z391⟩,⟨(R u91 Z1379 91),Z6827,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2429,(R u56 Z3272 56)⟩,⟨⟨(R u80 Z700 80),Z5591,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1536,Z7003,Z1536,Z1536⟩,(R u56 Z2654 56),Z3525⟩,⟨⟨(R u82 Z927 82),Z6284,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1815 u97 97),Z7641,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 Z2870 56),Z3841⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6657,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7806 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3181⟩,⟨⟨(R u74 Z501 74),Z5026,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),Z6855,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2464,Z3297⟩,⟨⟨Z717,Z5793,Z717,Z717⟩,⟨(R u27 Z1570 27),Z7026,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3613⟩,⟨⟨Z995,Z6474,Z995,Z995⟩,⟨(R u101 Z1892 101),Z7674,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2932 121),(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z4752 u8 8),Z174,Z174⟩,⟨Z1232,Z6698,Z1232,Z1232⟩,⟨Z2329,Z7837,Z2329,Z2329⟩,Z3204⟩,⟨⟨(R u44 Z574 44),Z5171,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1476,Z6879,Z1476,Z1476⟩,(R u82 Z2571 82),Z3352⟩,⟨⟨(R u80 Z807 80),Z6008,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1628,Z7339,Z1628,Z1628⟩,Z2797,Z3668⟩,⟨⟨(R u82 Z1031 82),Z6500,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1959 37),Z7700,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2974 121),(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4806 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6730,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2381,Z3245⟩,⟨⟨(R Z640 u5 5),Z5402,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1510,(R Z6974 u104 104),Z1510,Z1510⟩,Z2615,Z3403⟩,⟨⟨(R u80 Z823 80),Z6087,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7374 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2853 u120 120),Z3752⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6530,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z7723,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4398,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1145 u85 85),(R Z6614 u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2220 u108 108),Z7787,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z406,(R Z4876 u8 8),Z406,Z406⟩,⟨(R u91 Z1383 91),Z6833,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2433,Z3277⟩,⟨⟨(R u74 Z704 74),Z5636,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1543,Z7007,Z1543,Z1543⟩,Z2676,Z3566⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z6451,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1854,Z7655,Z1854,Z1854⟩,(R u56 Z2874 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4650,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z6664,Z1202,Z1202⟩,⟨(R u37 Z2284 37),(R Z7810 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3192⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5065,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1424 91),(R Z6860 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2482 u104 104) u108 108),(R Z3311 u120 120)⟩,⟨⟨(R u7 Z739 7),Z5854,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1585 91),Z7030,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),Z3617⟩,⟨⟨(R Z1015 u18 18),Z6479,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1897 101),Z7678,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2936 121),(R Z3990 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z4765 u8 8),Z186,Z186⟩,⟨Z1241,Z6706,Z1241,Z1241⟩,⟨(R Z2351 u38 38),Z7841,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3208⟩,⟨⟨(R u74 Z593 74),Z5180,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1495 u85 85),Z6883,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2578,Z3373⟩,⟨⟨(R u80 Z811 80),Z6021,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1640 80),Z7344,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2802 u120 120),Z3691⟩,⟨⟨Z1035,(R Z6504 u104 104),Z1035,Z1035⟩,⟨(R u37 Z1969 37),Z7704,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2978 121),Z4050⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4820 u8 8),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z6771 u104 104),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,Z2390,Z3257⟩,⟨⟨Z665,Z5431,Z665,Z665⟩,⟨Z1516,Z6979,Z1516,Z1516⟩,Z2626,Z3446⟩,⟨⟨(R u80 Z827 80),Z6096,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z7385,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R Z2857 u120 120),Z3757⟩,⟨⟨(R u21 Z1099 21),Z6589,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2117,Z7727,Z2117,Z2117⟩,Z3089,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4478,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1158 7),(R Z6618 u104 104),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u44 Z2227 44),Z7791,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3155⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4888 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1389 91),Z6837,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2437,(R u56 Z3281 56)⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z5735,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1548,(R Z7012 u104 104),Z1548,Z1548⟩,Z2693,Z3575⟩,⟨⟨(R u27 Z945 27),Z6459,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z7659,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2878 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),Z6674,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2307 101),(R Z7814 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3196⟩,⟨⟨(R u27 Z522 27),Z5085,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z6870,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2529 121),(R Z3316 u120 120)⟩,⟨⟨(R u80 Z754 80),Z5968,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1592 91),Z7034,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2753,Z3644⟩,⟨⟨Z1021,Z6485,Z1021,Z1021⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7682,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2943 121),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4785 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1250 u120 120),Z6720,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2356,Z7847,Z2356,Z2356⟩,Z3219⟩,⟨⟨(R u74 Z605 74),Z5289,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1501,(R Z6924 u104 104),Z1501,Z1501⟩,(R u82 Z2582 82),Z3380⟩,⟨⟨(R u80 Z815 80),Z6065,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1647,Z7351,Z1647,Z1647⟩,Z2806,Z3729⟩,⟨⟨(R u21 Z1046 21),Z6514,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z7709 u104 104),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,Z2998,Z4122⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4836 u8 8),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6777,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2404,Z3263⟩,⟨⟨Z670,Z5452,Z670,Z670⟩,⟨Z1527,(R Z6984 u104 104),Z1527,Z1527⟩,Z2642,Z3463⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6250,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1786 u36 36),Z7394,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u56 Z2862 56),Z3778⟩,⟨⟨Z1109,Z6593,Z1109,Z1109⟩,⟨(R u98 Z2160 98),Z7732,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3101 u108 108),(R Z4214 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1134 82),(R Z6607 u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u44 Z2172 44),(R Z7774 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4852 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1364 27),Z6823,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2414,Z3268⟩,⟨⟨Z691,Z5493,Z691,Z691⟩,⟨Z1533,Z6990,Z1533,Z1533⟩,(R u56 Z2648 56),Z3519⟩,⟨⟨(R u82 Z920 82),(R Z6264 u104 104),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1812 u97 97),Z7638,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u56 Z2867 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4526,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R Z6624 u104 104),Z1181,Z1181⟩,⟨(R u44 Z2236 44),(R Z7803 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3175⟩,⟨⟨(R u74 Z492 74),(R Z4956 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1395 27),Z6852,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 Z2447 44),Z3293⟩,⟨⟨(R u74 Z714 74),Z5752,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1559 27),Z7023,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2699 u120 120),Z3595⟩,⟨⟨(R u91 Z980 91),(R Z6464 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7665 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2929 57),Z3883⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4726,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 Z1219 56),Z6691,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2317 101),Z7834,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3201⟩,⟨⟨(R u91 Z557 91),Z5141,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),Z6875,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R (R Z2567 u18 18) u34 34),Z3339⟩,⟨⟨(R u80 Z804 80),Z5996,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1606,(R Z7335 u104 104),Z1606,Z1606⟩,(R Z2778 u38 38),Z3663⟩,⟨⟨(R u82 Z1028 82),Z6491,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1940 101),Z7687,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2952 57),(R Z4022 u8 8)⟩⟩,⟨⟨⟨Z264,(R Z4799 u8 8),Z264,Z264⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6727,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2378,Z3237⟩,⟨⟨Z628,Z5366,Z628,Z628⟩,⟨Z1506,Z6931,Z1506,Z1506⟩,(R u98 (R u82 Z2587 82) 98),Z3388⟩,⟨⟨(R u80 Z820 80),Z6084,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1654,(R Z7371 u104 104),Z1654,Z1654⟩,(R u56 Z2815 56),Z3747⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6524,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z7720,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u121 (R u91 Z3029 91) 121),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4342,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1138 82),(R Z6611 u104 104),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2214,Z7784,Z2214,Z2214⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 Z393 80),(R (R Z4861 u8 8) u36 36),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u91 Z1380 91),Z6828,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2430,(R u56 Z3273 56)⟩,⟨⟨(R u80 Z701 80),Z5596,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1537,Z7004,Z1537,Z1537⟩,(R u56 Z2658 56),Z3550⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z6285,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1817 u97 97),Z7642,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u56 Z2871 56),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4550,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6658,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7807 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3186⟩,⟨⟨(R u74 Z504 74),Z5029,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1402 27),(R Z6857 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u80 Z2465 80),Z3302⟩,⟨⟨Z724,Z5799,Z724,Z724⟩,⟨(R u27 Z1571 27),Z7027,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3614⟩,⟨⟨Z1008,Z6476,Z1008,Z1008⟩,⟨(R u101 Z1893 101),Z7675,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2933 121),(R Z3978 u8 8)⟩⟩,⟨⟨⟨Z176,(R Z4754 u8 8),Z176,Z176⟩,⟨Z1233,Z6700,Z1233,Z1233⟩,⟨Z2341,Z7838,Z2341,Z2341⟩,Z3205⟩,⟨⟨(R u44 Z585 44),Z5175,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1483,Z6880,Z1483,Z1483⟩,(R u98 Z2573 98),Z3353⟩,⟨⟨(R u80 Z808 80),Z6016,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1629 u16 16),Z7340,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2799,Z3670⟩,⟨⟨Z1032,(R Z6501 u104 104),Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z7701,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2975 121),(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4810 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6767,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2382,Z3246⟩,⟨⟨(R Z642 u5 5),Z5403,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1511,Z6976,Z1511,Z1511⟩,Z2616,Z3434⟩,⟨⟨(R u80 Z824 80),Z6090,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u98 Z1752 98),(R Z7375 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2854 u120 120),Z3753⟩,⟨⟨Z1095,Z6532,Z1095,Z1095⟩,⟨(R u121 Z2096 121),Z7724,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u44 Z3069 44),Z4182⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4422,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,(R Z6615 u104 104),Z1148,Z1148⟩,⟨(R Z2221 u108 108),Z7788,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z429 u10 10),(R Z4883 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1384 91),Z6834,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2434,(R u56 Z3278 56)⟩,⟨⟨Z705,Z5656,Z705,Z705⟩,⟨Z1544,Z7008,Z1544,Z1544⟩,Z2677,Z3570⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z6452,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u98 Z1860 98),Z7656,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u56 Z2875 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4662,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z6665,Z1203,Z1203⟩,⟨(R u37 Z2285 37),(R Z7811 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3193⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5066,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1425 91),(R Z6861 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2490 57),(R Z3312 u120 120)⟩,⟨⟨(R Z747 u16 16),Z5872,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1586 91),Z7031,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),Z3619⟩,⟨⟨(R u82 Z1016 82),Z6480,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1901 101),Z7679,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4766 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1244,Z6712,Z1244,Z1244⟩,⟨(R Z2353 u38 38),Z7843,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3209⟩,⟨⟨(R u80 Z596 80),Z5190,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1498 u85 85),Z6920,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u98 Z2579 98),Z3375⟩,⟨⟨(R u80 Z812 80),Z6024,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1641,(R Z7345 u104 104),Z1641,Z1641⟩,(R Z2803 u120 120),Z3692⟩,⟨⟨Z1040,Z6510,Z1040,Z1040⟩,⟨(R u37 Z1970 37),(R Z7706 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2979 121),Z4054⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4826 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1330 u10 10),Z6773,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2392,Z3258⟩,⟨⟨Z666,Z5432,Z666,Z666⟩,⟨Z1518,Z6980,Z1518,Z1518⟩,Z2630,Z3447⟩,⟨⟨(R u80 Z828 80),Z6100,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z7387,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2858,Z3763⟩,⟨⟨(R u21 Z1103 21),Z6590,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u98 Z2148 98),Z7729,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3096,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z6619 u104 104),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 Z2229 44),Z7792,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3158⟩,⟨⟨(R u65 Z443 65),(R Z4891 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),Z6838,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2440 44),(R u56 Z3282 56)⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5736,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1549,(R Z7013 u104 104),Z1549,Z1549⟩,(R Z2695 u120 120),Z3577⟩,⟨⟨(R u91 Z967 91),Z6460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),(R Z7661 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2879 56),Z3879⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4682,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u56 Z1210 56),Z6678,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2310 101),(R Z7815 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3197⟩,⟨⟨(R u27 Z531 27),Z5088,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z6871,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2537 u97 97),Z3317⟩,⟨⟨(R u80 Z757 80),Z5982,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1596 91),Z7035,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 Z2757 56),Z3645⟩,⟨⟨Z1022,Z6486,Z1022,Z1022⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7683,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2945 121),(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4789 u8 8) u36 36),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1252 u120 120),Z6722,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2367,Z7849,Z2367,Z2367⟩,Z3232⟩,⟨⟨(R u80 Z608 80),Z5295,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1502,Z6927,Z1502,Z1502⟩,(R u98 (R u82 Z2583 82) 98),Z3382⟩,⟨⟨(R u80 Z816 80),Z6067,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1648 80),Z7352,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u56 Z2807 56),Z3742⟩,⟨⟨(R u21 Z1049 21),Z6515,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z7710 u104 104),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4134⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4838 u8 8),(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z6778,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,Z2406,Z3264⟩,⟨⟨Z671,Z5457,Z671,Z671⟩,⟨Z1528,Z6986,Z1528,Z1528⟩,Z2644,Z3465⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6252,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1787 u36 36),Z7395,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 Z2863 56),Z3786⟩,⟨⟨Z1111,Z6596,Z1111,Z1111⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7770 u104 104),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R Z3102 u108 108),Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1135,(R Z6608 u104 104),Z1135,Z1135⟩,⟨(R u44 Z2175 44),(R Z7775 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4856 u8 8),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1377 27),Z6825,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2416,(R u56 Z3269 56)⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z5535,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1534,Z6991,Z1534,Z1534⟩,Z2649,Z3522⟩,⟨⟨(R u82 Z922 82),Z6278,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1813 u97 97),Z7639,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u56 Z2868 56),Z3829⟩⟩,⟨⟨⟨Z88,Z4530,Z88,Z88⟩,⟨Z1183,(R Z6626 u104 104),Z1183,Z1183⟩,⟨(R u44 Z2239 44),(R Z7804 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3178⟩,⟨⟨(R u74 Z495 74),Z5021,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1399 27),Z6853,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2449,Z3294⟩,⟨⟨(R u74 Z715 74),(R Z5771 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1560 27),Z7024,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2700,Z3596⟩,⟨⟨Z985,Z6470,Z985,Z985⟩,⟨(R u101 Z1889 101),(R Z7666 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2930 121),Z3886⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4730,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),Z6693,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2320 101),Z7835,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3202⟩,⟨⟨(R u91 Z558 91),Z5165,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1461 21),Z6876,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2568,Z3341⟩,⟨⟨(R u80 Z805 80),(R Z5998 u104 104),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1621,Z7337,Z1621,Z1621⟩,Z2784,Z3665⟩,⟨⟨(R u82 Z1029 82),Z6492,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1941 101),(R Z7697 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2953 57),(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4800 u8 8),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6728,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2379,Z3239⟩,⟨⟨Z634,Z5400,Z634,Z634⟩,⟨Z1507,Z6971,Z1507,Z1507⟩,Z2594,Z3390⟩,⟨⟨(R u80 Z821 80),Z6085,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7372 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2819,Z3749⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6525,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7721,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3038 91) 121),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4346,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1139 82),(R Z6612 u104 104),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z2217 u108 108),Z7785,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u80 Z396 80),(R (R Z4862 u8 8) u36 36),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1381 91),Z6830,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2431,(R u56 Z3275 56)⟩,⟨⟨(R u74 Z702 74),Z5601,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1539,Z7005,Z1539,Z1539⟩,(R u56 Z2660 56),Z3563⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z6449,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u98 Z1847 98),(R Z7652 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u56 Z2872 56),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4566 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1200 u71 71) u85 85),Z6659,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2276,(R Z7808 u104 104),Z2276,Z2276⟩,Z3187⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5033,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1403 27),(R Z6858 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u80 Z2471 80),Z3303⟩,⟨⟨(R u7 Z735 7),Z5820,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1580 91),Z7028,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3615⟩,⟨⟨(R Z1011 u18 18),Z6477,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1895 101),Z7676,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2934 121),(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z177,(R Z4757 u8 8),Z177,Z177⟩,⟨Z1235,Z6701,Z1235,Z1235⟩,⟨Z2345,Z7839,Z2345,Z2345⟩,Z3206⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5176,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1489,Z6881,Z1489,Z1489⟩,(R u82 Z2574 82),Z3359⟩,⟨⟨(R u80 Z809 80),Z6018,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1630 u16 16),Z7341,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R Z2800 u120 120),Z3689⟩,⟨⟨Z1033,(R Z6502 u104 104),Z1033,Z1033⟩,⟨(R u37 Z1961 37),Z7702,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2976 121),(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4816 u8 8) u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6768,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2388,Z3247⟩,⟨⟨(R Z643 u5 5),Z5405,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1513,Z6977,Z1513,Z1513⟩,Z2621,Z3441⟩,⟨⟨(R u80 Z825 80),Z6092,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7376 u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2855 u120 120),Z3754⟩,⟨⟨(R u21 Z1097 21),(R Z6570 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u121 Z2106 121),Z7725,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u44 Z3071 44),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4446,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z6616 u104 104),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2224 44),Z7789,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4886 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),Z6835,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2435,(R u56 Z3279 56)⟩,⟨⟨Z706,Z5661,Z706,Z706⟩,⟨Z1546,(R Z7010 u104 104),Z1546,Z1546⟩,Z2681,Z3572⟩,⟨⟨Z936,Z6457,Z936,Z936⟩,⟨(R (R Z1869 u104 104) u108 108),Z7657,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u56 Z2876 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4666,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1205 56),Z6667,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z2291 37),(R Z7812 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3194⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5072,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1426 91),(R Z6862 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2516 121),(R Z3314 u120 120)⟩,⟨⟨(R u80 Z751 80),Z5946,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1590 91),Z7032,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),Z3620⟩,⟨⟨(R u82 Z1018 82),Z6482,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1902 101),Z7680,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2940 121),(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4767 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1248,Z6715,Z1248,Z1248⟩,⟨(R Z2354 u38 38),Z7844,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3210⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z5191,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R Z1499 u85 85),Z6921,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u82 Z2580 82),Z3376⟩,⟨⟨(R u80 Z813 80),Z6054,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1642 80),Z7349,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2804,Z3696⟩,⟨⟨(R u21 Z1043 21),Z6512,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z7707 u104 104),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u121 Z2980 121),Z4062⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4827 u8 8),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1344 82),Z6775,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2401,Z3260⟩,⟨⟨Z668,Z5441,Z668,Z668⟩,⟨Z1524,Z6981,Z1524,Z1524⟩,Z2632,Z3449⟩,⟨⟨(R u80 Z829 80),Z6246,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7389,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R u56 Z2860 56),Z3775⟩,⟨⟨(R u21 Z1104 21),Z6591,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u74 Z2150 74),Z7730,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z3099 u108 108),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z6620 u104 104),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u44 Z2230 44),Z7793,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3166⟩,⟨⟨(R u65 Z450 65),(R Z4901 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),(R Z6848 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u44 Z2441 44),Z3283⟩,⟨⟨(R u80 Z711 80),Z5737,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1552,(R Z7014 u104 104),Z1552,Z1552⟩,(R Z2696 u120 120),Z3578⟩,⟨⟨(R u91 Z970 91),(R Z6461 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1882 37),(R Z7662 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u56 Z2881 56),Z3880⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨Z1212,Z6680,Z1212,Z1212⟩,⟨(R u101 Z2311 101),(R Z7816 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3198⟩,⟨⟨(R u91 Z544 91),(R Z5092 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z6872,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2541,Z3319⟩,⟨⟨(R u80 Z760 80),Z5984,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1597 91),Z7036,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2762,Z3647⟩,⟨⟨Z1025,Z6488,Z1025,Z1025⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7684,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2946,(R (R Z4011 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4793 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1253 u120 120),(R Z6723 u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2374,Z7850,Z2374,Z2374⟩,Z3233⟩,⟨⟨Z619,Z5315,Z619,Z619⟩,⟨Z1503,Z6928,Z1503,Z1503⟩,(R u98 Z2584 98),Z3384⟩,⟨⟨(R u80 Z817 80),(R Z6070 u104 104),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u80 Z1649 80),(R Z7362 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u56 Z2808 56),Z3743⟩,⟨⟨(R u21 Z1051 21),Z6516,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1995 101),(R Z7711 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4139⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4842 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u82 Z1351 82),Z6818,(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2407,Z3265⟩,⟨⟨Z679,Z5462,Z679,Z679⟩,⟨Z1530,Z6987,Z1530,Z1530⟩,Z2645,Z3508⟩,⟨⟨(R u82 Z910 82),(R Z6261 u104 104),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1788 u36 36),Z7634,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 Z2864 56),Z3789⟩,⟨⟨Z1115,Z6600,Z1115,Z1115⟩,⟨(R u74 Z2162 74),(R Z7771 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R Z3103 u108 108),Z4222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25419 ok25419)
