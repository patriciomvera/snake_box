import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s17449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 882803942785318926) (lf 57349) (lf 57349)) (lf 1515687) (lf 1108016365720846502) (lf 3244399)) (node (node (lf 10403111059) (lf 130852219371546) (lf 10403111059) (lf 10403111059)) (lf 4362592303) (lf 2056439) (lf 1080980469271134236)) (node (node (lf 10478164998020038606868) (lf 7231970430594467725324) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1810573) (lf 9445872513900345131196) (lf 131954281644096)) (node (node (lf 11342766215) (lf 8191345245313766752282) (lf 11342766215) (lf 11342766215)) (lf 6376104027) (lf 3162395) (lf 1080990367291850816))) (node (node (node (lf 89070240841860) (lf 999920075568562268) (lf 89070240841860) (lf 89070240841860)) (lf 12953526453) (lf 7449960547) (lf 3408255)) (node (node (lf 7822122132367603810436) (lf 108864805060676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11806492703664705601592) (lf 16980582645) (lf 7379508364282998194206)) (node (node (lf 1302559) (lf 9445723834631716569100) (lf 1302559) (lf 1302559)) (lf 1513262256791076936) (lf 9445881521099733975230) (lf 138550008840288)) (node (node (lf 163834346553378) (lf 9445732872617296904260) (lf 163834346553378) (lf 163834346553378)) (lf 53332690034719) (lf 3309873) (lf 9150620998433449492552))) (node (node (node (lf 10134610055) (lf 140746884644876) (lf 10134610055) (lf 10134610055)) (lf 855787295844221082) (lf 16175177901) (lf 711654509474201628)) (node (node (lf 153933305790484) (lf 130855843250256) (lf 153933305790484) (lf 153933305790484)) (lf 14295801989) (lf 2023655) (lf 9371846801737359360040)) (node (node (lf 12953313437) (lf 8707754993589701623822) (lf 12953313437) (lf 12953313437)) (lf 117112149942421) (lf 141304359002305) (lf 837768493180338228)) (node (node (lf 130854635823270) (lf 8781713150650979549278) (lf 130854635823270) (lf 130854635823270)) (lf 53332690051153) (lf 3162439) (lf 1144052852273938528))) (node (node (node (lf 1216014782356905990) (lf 107762072190996) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 103916399665325) (lf 131957436235950) (lf 6862999529118679597084)) (node (node (lf 837756402579759250) (lf 8707502790911056789516) (lf 837756402579759250) (lf 837756402579759250)) (lf 13490512069) (lf 70926889492573) (lf 1116988376643207214)) (node (node (lf 125906229436579) (lf 9445615752638705991700) (lf 125906229436579) (lf 125906229436579)) (lf 14967038151) (lf 3195149) (lf 1080973874214535226)) (node (lf 103916265447589) (lf 6778560549) (lf 3277149) (lf 12013830180)))) (node (node (node (node (lf 155655) (lf 891811142442729492) (lf 155655) (lf 155655)) (lf 1466519) (lf 6913040457) (lf 3539315)) (node (node (lf 1220629) (lf 114360215797796) (lf 1220629) (lf 1220629)) (lf 12953575611) (lf 2056371) (lf 131951865102364)) (node (node (lf 14832345243) (lf 8707745985290935238668) (lf 14832345243) (lf 14832345243)) (lf 6376005711) (lf 70927023726687) (lf 109962706288712)) (node (node (lf 15503515783) (lf 8191246184813662093372) (lf 15503515783) (lf 15503515783)) (lf 68725987057755) (lf 3326235) (lf 954873078608461896))) (node (node (node (lf 4630618117) (lf 78074720927756) (lf 4630618117) (lf 4630618117)) (lf 12953526441) (lf 1941613) (lf 16106913859)) (node (node (lf 7822230220957885309060) (lf 129755526299716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 17248559293) (lf 16980549861) (lf 900806793335734302)) (node (node (lf 12819095707) (lf 8117234003248553295886) (lf 12819095707) (lf 12819095707)) (lf 16174948553) (lf 70927023841377) (lf 139654084264062)) (node (node (lf 129753983254668) (lf 8191345269503022563398) (lf 129753983254668) (lf 129753983254668)) (lf 69825364451359) (lf 3309885) (lf 1144046260170244168))) (node (node (node (lf 13356032135) (lf 103363622961166) (lf 13356032135) (lf 13356032135)) (lf 35738222026805) (lf 16980484269) (lf 756690505747988508)) (node (node (lf 10268893333) (lf 130856648556636) (lf 10268893333) (lf 10268893333)) (lf 98530627489893313900199942) (lf 16712114361) (lf 131952670408744)) (node (node (lf 1581213) (lf 8781641049076476379150) (lf 1581213) (lf 1581213)) (lf 16443416773) (lf 1157564759124410608) (lf 900818887963639860)) (node (lf 4362461225) (lf 1585337444088922204) (lf 3260747) (lf 1135039062794535012))) (node (node (node (lf 11745222791) (lf 122055723565076) (lf 11745222791) (lf 11745222791)) (lf 106115557138589) (lf 141303419363565) (lf 9150395794262824747036)) (node (node (lf 102265185853586) (lf 6936642381429482881036) (lf 102265185853586) (lf 102265185853586)) (lf 876623) (lf 68726792364093) (lf 954862088592457780)) (node (node (lf 125906229469349) (lf 9445669795834234535956) (lf 125906229469349) (lf 125906229469349)) (lf 9076798001593970114710) (lf 3326221) (lf 1080989267377553466)) (node (lf 103915996881045) (lf 134706081079461) (lf 3318163) (lf 13289021510)))) (node (node (node (node (lf 548883) (lf 882803944261713956) (lf 548883) (lf 548883)) (lf 2023591) (lf 6912811049) (lf 3506553)) (node (node (lf 99516071190675) (lf 140748495257636) (lf 99516071190675) (lf 99516071190675)) (lf 12819325087) (lf 8389599349) (lf 1117024659453181980)) (node (node (lf 10537312397) (lf 8707754992490189996044) (lf 10537312397) (lf 10537312397)) (lf 7449731143) (lf 141304358985967) (lf 1144024268058640456)) (node (node (lf 101166412513444) (lf 8191246189211708604484) (lf 101166412513444) (lf 101166412513444)) (lf 68725987057693) (lf 3309861) (lf 1117002666804510792))) (node (node (node (lf 11074117765) (lf 103363488743436) (lf 11074117765) (lf 11074117765)) (lf 9150449853405299277976) (lf 200119438647402) (lf 1135001674298916888)) (node (node (lf 10671562903) (lf 120959567364166) (lf 10671562903) (lf 10671562903)) (lf 581699) (lf 16443547829) (lf 94569275064360)) (node (node (lf 12819095695) (lf 7231862345302922264590) (lf 12819095695) (lf 12819095695)) (lf 51132995625029) (lf 70927023611969) (lf 8412616113201252728878)) (node (node (lf 516143) (lf 8707863110767084290118) (lf 516143) (lf 516143)) (lf 105785658228184424664121374) (lf 3522881) (lf 1135039061720793172))) (node (node (node (lf 17985282052) (lf 120955809267726) (lf 17985282052) (lf 17985282052)) (lf 68723570860085) (lf 13503516619794991923246) (lf 783720903631814684)) (node (node (lf 1515673) (lf 140752387571806) (lf 1515673) (lf 1515673)) (lf 117661167575174) (lf 8389615675) (lf 9150611973642008690728)) (node (node (lf 11208532131) (lf 9445804900524521013262) (lf 11208532131) (lf 11208532131)) (lf 134704470204565) (lf 1157564758855909568) (lf 1080980470881746996)) (node (lf 434227) (lf 126459139874978) (lf 3211601) (lf 1144052859924365436))) (node (node (node (lf 1712271) (lf 90170288537626) (lf 1712271) (lf 1712271)) (lf 139100905971869) (lf 132507124990160) (lf 9297996768450533867548)) (node (node (lf 51129237069845) (lf 6936669403027247153164) (lf 51129237069845) (lf 51129237069845)) (lf 1486246157188972610) (lf 139105067180221) (lf 1144013272942362676)) (node (node (lf 6641602578041397330052) (lf 7305757414586021543962) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16711868617) (lf 3260687) (lf 1080973874617188416)) (node (lf 6936804533563976614036) (lf 1062975421309026468) (lf 3178861) (lf 15838576691)))) (node (node (node (node (lf 1335429) (lf 990900781685899334) (lf 1335429) (lf 1335429)) (lf 8120639541) (lf 8120770601) (lf 3416479)) (node (node (lf 99516339658901) (lf 120958896275516) (lf 99516339658901) (lf 99516339658901)) (lf 17114325151) (lf 8389566549) (lf 864785697058848798)) (node (node (lf 14832607389) (lf 8191291194421656813580) (lf 14832607389) (lf 14832607389)) (lf 7449731087) (lf 140204578824415) (lf 125355869110368)) (node (node (lf 12349415588) (lf 8191291225207982391364) (lf 12349415588) (lf 12349415588)) (lf 12839492372788973043740) (lf 3309867) (lf 1080989268317077576))) (node (node (node (lf 13221798021) (lf 120955675049996) (lf 13221798021) (lf 13221798021)) (lf 105016045559963) (lf 16175177957) (lf 1080981568514342936)) (node (node (lf 14429642899) (lf 140750776959046) (lf 14429642899) (lf 14429642899)) (lf 11953868501719538221060) (lf 1040503) (lf 8412616109902717845544)) (node (node (lf 122606218076303) (lf 8707745986390446866446) (lf 122606218076303) (lf 122606218076303)) (lf 12544308438262509764628) (lf 70926620958785) (lf 8486529190285791756334)) (node (node (lf 7449468943) (lf 8191345275000580702288) (lf 7449468943) (lf 7449468943)) (lf 14967029918) (lf 3227973) (lf 138554572243040))) (node (node (node (lf 11611119757) (lf 140747018862606) (lf 11611119757) (lf 11611119757)) (lf 68723839311901) (lf 132507192058031) (lf 94568469757980)) (node (node (lf 10404369013426501156891) (lf 5682236762817187397644) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 44535120453701) (lf 17114816699) (lf 1117024660258488360)) (node (node (lf 10773348921001831055364) (lf 9445426601454356086804) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 12618104419007622332438) (lf 3416479) (lf 1117024661063794740)) (node (lf 1466531) (lf 7315693637) (lf 3539285) (lf 12013649934))) (node (node (node (lf 1812111379) (lf 114359544709146) (lf 1812111379) (lf 1812111379)) (lf 9298023808194401632412) (lf 111830139851395718072385586) (lf 900805693824106524)) (node (node (lf 33537050976269) (lf 8117261023746805940236) (lf 33537050976269) (lf 33537050976269)) (lf 1810629) (lf 141304224522429) (lf 1135009372222488634)) (node (node (lf 8412526040113556504708) (lf 8117504225823265783834) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117661972889752) (lf 3375385) (lf 131954281021504)) (node (lf 466967) (lf 7449927751) (lf 3309933) (lf 15973376110))))) (node (node (node (node (node (lf 155653) (lf 990890333842407438) (lf 155653) (lf 155653)) (lf 1515671) (lf 1108012517094375590) (lf 3285391)) (node (node (lf 14161207443) (lf 140747824168986) (lf 14161207443) (lf 14161207443)) (lf 4362592287) (lf 2023603) (lf 963856088607408156)) (node (node (lf 10537361557) (lf 7305757406889440149516) (lf 10537361557) (lf 10537361557)) (lf 1941645) (lf 9445872513900345000124) (lf 1116998272247857216)) (node (node (lf 15503532199) (lf 9445723842328297963546) (lf 15503532199) (lf 15503532199)) (lf 6241869851) (lf 3195163) (lf 1117024661869101120))) (node (node (node (lf 1089541) (lf 1062971569863491678) (lf 1089541) (lf 1089541)) (lf 12416622761) (lf 8255299691) (lf 3178881)) (node (node (lf 7822230220957885309074) (lf 114362363281476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953575613) (lf 16712114405) (lf 1080962877219045406)) (node (node (lf 52228882915343) (lf 8781650055176219508748) (lf 52228882915343) (lf 52228882915343)) (lf 184723389923400) (lf 9408965512754617893054) (lf 139649520484448)) (node (node (lf 103915460010125) (lf 8117504250012521594950) (lf 103915460010125) (lf 103915460010125)) (lf 69825498701911) (lf 3391797) (lf 9371981927318366765128))) (node (node (node (lf 11208351879) (lf 81373390077966) (lf 11208351879) (lf 11208351879)) (lf 1126004373065261234) (lf 16980484325) (lf 9371657643955939688476)) (node (node (lf 1261038683667218452) (lf 140751448047696) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 1026937276696404100) (lf 2023639) (lf 954855486422417448)) (node (node (lf 1302681) (lf 8781541969884674048014) (lf 1302681) (lf 1302681)) (lf 14832804037) (lf 141304358904001) (lf 1080966177230372916)) (node (lf 130853629116558) (lf 70925010329693) (lf 3227975) (lf 1080990369707769956))) (node (node (node (lf 1216014783430647814) (lf 108861583835156) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103916399599773) (lf 139654084812974) (lf 7084360458003596869660)) (node (node (lf 86871888846994) (lf 8781289767206029213708) (lf 86871888846994) (lf 86871888846994)) (lf 14027399367) (lf 70926889492541) (lf 837768498280611892)) (node (node (lf 99517413531813) (lf 8117459186528457113620) (lf 99517413531813) (lf 99517413531813)) (lf 14430036119) (lf 3244301) (lf 9298059835337991585850)) (node (lf 103916265447573) (lf 59930162274341) (lf 3342685) (lf 12617932860)))) (node (node (node (node (lf 286727) (lf 936847138716516372) (lf 286727) (lf 286727)) (lf 1564839) (lf 6913040425) (lf 3252619)) (node (node (lf 29139004497941) (lf 120957285662756) (lf 29139004497941) (lf 29139004497941)) (lf 12953575599) (lf 1859795) (lf 1116978477548699676)) (node (node (lf 86322065875085) (lf 7674737324360576057356) (lf 86322065875085) (lf 86322065875085)) (lf 7449747535) (lf 115457138711704186634747966) (lf 131954818515016)) (node (node (lf 8486285992611741450374) (lf 8781650081564498575420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 68725718605853) (lf 3490077) (lf 9298113886230101524552))) (node (node (node (lf 4630683653) (lf 81373255860236) (lf 4630683653) (lf 4630683653)) (lf 16711688377) (lf 68726792478821) (lf 774711505085333528)) (node (node (lf 2080579607) (lf 130855037943876) (lf 2080579607) (lf 2080579607)) (lf 17248559289) (lf 16980549845) (lf 9371846796239801221150)) (node (node (lf 14966579355) (lf 7231817309306648477710) (lf 14966579355) (lf 14966579355)) (lf 14430134419) (lf 70927023841345) (lf 1135043457082949752)) (node (node (lf 129754989961356) (lf 8707854103567829532742) (lf 129754989961356) (lf 129754989961356)) (lf 69825364418591) (lf 3350935) (lf 9372062992111659581512))) (node (node (node (lf 891803995751956615) (lf 107761669537806) (lf 891803995751956615) (lf 891803995751956615)) (lf 35738222026781) (lf 1135039063399366828) (lf 8412471988117571960860)) (node (node (lf 1253527) (lf 140752253354076) (lf 1253527) (lf 1253527)) (lf 98531217785703672605851654) (lf 17249018041) (lf 1134999473396383784)) (node (node (lf 1581209) (lf 9445723835731228196878) (lf 1581209) (lf 1581209)) (lf 14295802005) (lf 9482770506747171700928) (lf 1080973873811882036)) (node (lf 20401471528) (lf 1585337444088922192) (lf 3293515) (lf 1117024664419237990))) (node (node (node (lf 11745353871) (lf 129752305074196) (lf 11745353871) (lf 11745353871)) (lf 139101174472885) (lf 132507192107217) (lf 9297969746852769595420)) (node (node (lf 1286173) (lf 7231790286609372577804) (lf 1286173) (lf 1286173)) (lf 745539) (lf 114852675792889672658419772) (lf 98967590010932)) (node (node (lf 99517413499013) (lf 9445723839029763080212) (lf 99517413499013) (lf 99517413499013)) (lf 14430150857) (lf 3162383) (lf 1117024661466447930)) (node (lf 134702859460773) (lf 130307497435301) (lf 3375457) (lf 13960110160)))) (node (node (node (node (lf 548899) (lf 999897534573559844) (lf 548899) (lf 548899)) (lf 9076653869361316282518) (lf 8121000009) (lf 3539321)) (node (node (lf 99516339626131) (lf 107764756545596) (lf 99516339626131) (lf 99516339626131)) (lf 17114325179) (lf 8121131109) (lf 1135039057962696732)) (node (node (lf 12684861589) (lf 8781541968785162420236) (lf 12684861589) (lf 12684861589)) (lf 5302181903) (lf 141304358887647) (lf 116559776055380)) (node (node (lf 101166412513444) (lf 8781541999571487998020) (lf 101166412513444) (lf 101166412513444)) (lf 68725718556701) (lf 3326245) (lf 1135017065582428232))) (node (node (node (lf 13221601413) (lf 107761535320076) (lf 13221601413) (lf 13221601413)) (lf 1531963) (lf 1639378441399517284) (lf 7379562404179991855128)) (node (node (lf 10268893319) (lf 122059079008326) (lf 10268893319) (lf 10268893319)) (lf 680003) (lf 16443416757) (lf 1026915284315570216)) (node (node (lf 14966579343) (lf 8191201123528620867598) (lf 14966579343) (lf 14966579343)) (lf 64327672045637) (lf 70926889590881) (lf 8486403089496225153070)) (node (node (lf 385039) (lf 9445732873716808532038) (lf 385039) (lf 385039)) (lf 105785658228184424395685918) (lf 3547567) (lf 1144046260975550548))) (node (node (node (lf 17985404941) (lf 122055320911886) (lf 17985404941) (lf 17985404941)) (lf 68723570860061) (lf 13503584176538449985582) (lf 810742501396086812)) (node (node (lf 1269787) (lf 130857722298476) (lf 1269787) (lf 1269787)) (lf 126457260597382) (lf 8523833403) (lf 9371972902526925963304)) (node (node (lf 15235063971) (lf 6936669407425293664276) (lf 15235063971) (lf 15235063971)) (lf 9003002017000365523092) (lf 1157563659344281792) (lf 131953475715124)) (node (lf 483379) (lf 1876069) (lf 3244369) (lf 9395658764))) (node (node (node (lf 1712269) (lf 103364428267546) (lf 1712269) (lf 1712269)) (lf 7084401006900703232156) (lf 140753663541456) (lf 1080969474154692636)) (node (node (lf 33537051025421) (lf 7231817308207136849932) (lf 33537051025421) (lf 33537051025421)) (lf 1712325) (lf 141304224719085) (lf 864793394579767354)) (node (node (lf 8412526040113757855906) (lf 8117414153830718210074) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16711868569) (lf 3293455) (lf 9150485886046581620800)) (node (lf 9002857885867424759972) (lf 1099004218327990436) (lf 3195245) (lf 15839158380)))) (node (node (node (node (lf 1204359) (lf 990906279244038224) (lf 1204359) (lf 1204359)) (lf 4362543145) (lf 1621361843262521384) (lf 3539325)) (node (node (lf 99516071190661) (lf 122058407919676) (lf 99516071190661) (lf 99516071190661)) (lf 1581121) (lf 8389566517) (lf 94568603975710)) (node (node (lf 103914386137229) (lf 8707800028486463782924) (lf 103914386137229) (lf 103914386137229)) (lf 1712209) (lf 140204578824383) (lf 126455380754528)) (node (node (lf 163831125229602) (lf 9445669822222513602628) (lf 163831125229602) (lf 163831125229602)) (lf 139103053717661) (lf 3326251) (lf 9150611991234194735176))) (node (node (node (lf 1105927) (lf 122055186694156) (lf 1105927) (lf 1105927)) (lf 138001528627387) (lf 132507057823917) (lf 131951596666904)) (node (node (lf 14429708439) (lf 120960238452816) (lf 14429708439) (lf 14429708439)) (lf 11953940559313576148996) (lf 974935) (lf 8486403086197690269736)) (node (node (lf 122608365592719) (lf 8781532962685419290638) (lf 122608365592719) (lf 122608365592719)) (lf 14832804051) (lf 14167680482238421467232) (lf 9150611976940543574062)) (node (node (lf 131403384938639) (lf 9445723872015111913552) (lf 131403384938639) (lf 131403384938639)) (lf 17047478430) (lf 3260741) (lf 139654083887200))) (node (node (node (lf 1417357) (lf 84672327663636) (lf 1417357) (lf 1417357)) (lf 68723570810909) (lf 140203907735727) (lf 131952939335708)) (node (node (lf 10404369013426366930962) (lf 7231763265011608305676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4899528773) (lf 139654890217658) (lf 900815594529030190)) (node (node (lf 95119098552483) (lf 7231970434992514236436) (lf 95119098552483) (lf 95119098552483)) (lf 12618104422856248573974) (lf 3514795) (lf 1135039059573309492)) (node (lf 1466515) (lf 7315693605) (lf 3359063) (lf 16577052686))) (node (node (node (lf 10134659219) (lf 120956614574106) (lf 10134659219) (lf 10134659219)) (lf 9298010295745849426076) (lf 2056437) (lf 1080973872201269276)) (node (node (lf 51129237020685) (lf 8191048000041778364428) (lf 51129237020685) (lf 51129237020685)) (lf 1941701) (lf 139104664527037) (lf 900825490133680192)) (node (node (lf 8412526040113757855876) (lf 8191291202118238208026) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 136353804877976) (lf 3408153) (lf 1116998268757999680)) (node (lf 516119) (lf 131407143526599) (lf 3342701) (lf 846775145632071692))))) (node (node (node (node (node (lf 286725) (lf 1112510063769780238) (lf 286725) (lf 286725)) (lf 1564851) (lf 1108016365720617126) (lf 3309935)) (node (node (lf 14161240211) (lf 107763145932836) (lf 14161240211) (lf 14161240211)) (lf 8523358271) (lf 2056419) (lf 9371909845535072895004)) (node (node (lf 10537361549) (lf 8117414146134136815628) (lf 10537361549) (lf 10537361549)) (lf 1062970472298741900) (lf 9335178535360133824700) (lf 1135012670757371968)) (node (node (lf 15503515811) (lf 7305793462074738245692) (lf 15503515811) (lf 15503515811)) (lf 6376087579) (lf 3277083) (lf 1135039060378615872))) (node (node (node (lf 1409392645) (lf 1071978769118249054) (lf 1409392645) (lf 1409392645)) (lf 12416622745) (lf 909419) (lf 3309953)) (node (node (lf 7822230218758660702340) (lf 120959433146436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17248559295) (lf 16712114389) (lf 7379562407478526738462)) (node (node (lf 10671579287) (lf 9445732841830971326476) (lf 10671579287) (lf 10671579287)) (lf 184724396580942) (lf 2105473) (lf 136355549380728)) (node (node (lf 130304812884133) (lf 8707800060372300988486) (lf 130304812884133) (lf 130304812884133)) (lf 53332690001951) (lf 3506485) (lf 1117024662405972040))) (node (node (node (lf 13355835527) (lf 84671925010446) (lf 13355835527) (lf 13355835527)) (lf 1126004372998078618) (lf 139104127590573) (lf 774711505353768988)) (node (node (lf 153935386189846) (lf 122060555403356) (lf 153935386189846) (lf 153935386189846)) (lf 1630279) (lf 13872528070710259515448) (lf 9298113868637915480104)) (node (node (lf 1581215) (lf 9445624756539425865742) (lf 1581215) (lf 1581215)) (lf 16443482325) (lf 141304224751857) (lf 864790090944610356)) (node (lf 130854635823246) (lf 70925010329681) (lf 3162443) (lf 9150621013826612281444))) (node (node (node (lf 1216014783430770703) (lf 114359142055956) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 139100906021037) (lf 1144046262788341934) (lf 7379508363183486566428)) (node (node (lf 102265185861787) (lf 9445372553860781031436) (lf 102265185861787) (lf 102265185861787)) (lf 114362699792580) (lf 70926889361469) (lf 864790096044884020)) (node (node (lf 95119098552453) (lf 9445624759837960749076) (lf 95119098552453) (lf 95119098552453)) (lf 122609976631495) (lf 3260685) (lf 9371846811632964010042)) (node (lf 101716973625493) (lf 130307497681061) (lf 3162463) (lf 13154803780)))) (node (node (node (node (lf 548871) (lf 999897533499818004) (lf 548871) (lf 548871)) (lf 2023615) (lf 8121016393) (lf 3375481)) (node (node (lf 46732801155093) (lf 122056797306916) (lf 46732801155093) (lf 46732801155093)) (lf 17114341567) (lf 1859763) (lf 1144000075715575836)) (node (node (lf 103914386186389) (lf 8117459182130410602508) (lf 103914386186389) (lf 103914386186389)) (lf 5436465167) (lf 115457138711704186634616894) (lf 1117002670294368328)) (node (node (lf 1384489) (lf 7674737355146901635140) (lf 1384489) (lf 1384489)) (lf 68725987057749) (lf 3195173) (lf 9371900862525073948744))) (node (node (node (lf 4630814725) (lf 84671790792716) (lf 4630814725) (lf 4630814725)) (lf 12416524441) (lf 1639378441399517284) (lf 94568201322520)) (node (node (lf 5838675991) (lf 140750642741316) (lf 5838675991) (lf 5838675991)) (lf 1153027620231151800) (lf 16980549813) (lf 131951999320094)) (node (node (lf 10671546511) (lf 8117261024846317568014) (lf 10671546511) (lf 10671546511)) (lf 117661972979858) (lf 70927023808609) (lf 1144050656337707128)) (node (node (lf 1062952877763625100) (lf 8781641079862801956934) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 105785658228184424664186958) (lf 3375425) (lf 9372081006510169096264))) (node (node (node (lf 1155085) (lf 108861181181966) (lf 1155085) (lf 1155085)) (lf 68723839311931) (lf 1957999) (lf 1080956280014962716)) (node (node (lf 12416393365) (lf 129757271130206) (lf 12416393365) (lf 12416393365)) (lf 127008023060679) (lf 1153058410315284664) (lf 8486529186987256873000)) (node (node (lf 105563720745112) (lf 8707863079980758712334) (lf 105563720745112) (lf 105563720745112)) (lf 16443416725) (lf 1157564759124410560) (lf 9298059832039456702516)) (node (lf 20401618990) (lf 15504023779) (lf 3342667) (lf 1135043461646352504))) (node (node (node (lf 95668115988614) (lf 130851816718356) (lf 95668115988614) (lf 95668115988614)) (lf 103915996946589) (lf 141303419363537) (lf 7084387479601361141788)) (node (node (lf 15944730714125) (lf 8117234002149041668108) (lf 15944730714125) (lf 15944730714125)) (lf 876611) (lf 141304224768237) (lf 131953476337716)) (node (node (lf 125906229502117) (lf 8781650059574266019860) (lf 125906229502117) (lf 125906229502117)) (lf 16711868629) (lf 3211535) (lf 1135039059975962682)) (node (lf 134702859460757) (lf 1099008066820260036) (lf 3514795) (lf 14765416540)))) (node (node (node (node (lf 1106053) (lf 891816092325429308) (lf 1106053) (lf 1106053)) (lf 1515577) (lf 8120999977) (lf 3187075)) (node (node (lf 117108525670547) (lf 108864268189756) (lf 117108525670547) (lf 117108525670547)) (lf 12819226783) (lf 8121131093) (lf 1144046257217454108)) (node (node (lf 14832345237) (lf 9445624755439914237964) (lf 14832345237) (lf 14832345237)) (lf 7449862223) (lf 141304358887615) (lf 131955623821396)) (node (node (lf 11342758052) (lf 9445624786226239815748) (lf 11342758052) (lf 11342758052)) (lf 12839366271999406669852) (lf 3162411) (lf 1144024264971386952))) (node (node (node (lf 11074183301) (lf 108861046964236) (lf 11074183301) (lf 11074183301)) (lf 4094124059) (lf 200119438647396) (lf 900803494800850968)) (node (node (lf 14429659287) (lf 129755660517446) (lf 14429659287) (lf 14429659287)) (lf 1613893) (lf 9298276040562678857908) (lf 131952939434024)) (node (node (lf 14966841503) (lf 7305793436785970806798) (lf 14966841503) (lf 14966841503)) (lf 51132995510293) (lf 70926889590849) (lf 9150485876150976970798)) (node (node (lf 909359) (lf 8781713137456840015942) (lf 909359) (lf 909359)) (lf 140202699579551) (lf 3178821) (lf 131955757416534))) (node (node (node (lf 147336437276676) (lf 129751902421006) (lf 147336437276676) (lf 147336437276676)) (lf 35738221977629) (lf 13503584176538181550126) (lf 837764099160358940)) (node (node (lf 50031738724379) (lf 140753327095916) (lf 50031738724379) (lf 50031738724379)) (lf 126458200121478) (lf 17114833147) (lf 1080990365681238056)) (node (node (lf 1351717) (lf 7231817312605183361044) (lf 1351717) (lf 1351717)) (lf 1761367) (lf 3252619) (lf 1135006070466150452)) (node (lf 1482931) (lf 7315693667) (lf 3293521) (lf 12013633548))) (node (node (node (lf 13959807116) (lf 107762474844186) (lf 13959807116) (lf 13959807116)) (lf 9298023808194401697964) (lf 140753663525072) (lf 9298023790048298139676)) (node (node (lf 51129237069837) (lf 7305604284502109274124) (lf 51129237069837) (lf 51129237069837)) (lf 1810641) (lf 141304224719037) (lf 900822191598796858)) (node (node (lf 8412490009117514285188) (lf 8117459189826991996954) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16711852233) (lf 3326223) (lf 9371846814931498893376)) (node (lf 9002857885867424759956) (lf 1099008066820014244) (lf 3244397) (lf 15838666860)))) (node (node (node (node (lf 1335431) (lf 999913478498795600) (lf 1335431) (lf 1335431)) (lf 8120705081) (lf 7449976939) (lf 3359103)) (node (node (lf 117110136283269) (lf 129754989428796) (lf 117110136283269) (lf 117110136283269)) (lf 4362592317) (lf 7852564565) (lf 131952939352094)) (node (node (lf 121508719730837) (lf 9445669791436188024844) (lf 121508719730837) (lf 121508719730837)) (lf 53331750412361) (lf 140203773386943) (lf 16107536480)) (node (node (lf 163834346455074) (lf 8191345268403510935620) (lf 163834346455074) (lf 163834346455074)) (lf 138553297895580) (lf 3178801) (lf 9371972920119112007752))) (node (node (node (lf 1543626759) (lf 129751768203276) (lf 1543626759) (lf 1543626759)) (lf 138001394393243) (lf 16980517101) (lf 1134990677303361560)) (node (node (lf 14429642887) (lf 122059750096976) (lf 14429642887) (lf 14429642887)) (lf 11953940565910645915652) (lf 2040055) (lf 1080973873006575656)) (node (node (lf 8191210140077751713934) (lf 9445615749340171108366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14295916741) (lf 14167680482238421270592) (lf 9150620984139798331438)) (node (node (lf 131404458745999) (lf 9445732879214366670928) (lf 131404458745999) (lf 131404458745999)) (lf 139652943757470) (lf 3293509) (lf 1135043453861691488))) (node (node (node (lf 1171471) (lf 90169885884436) (lf 1171471) (lf 1171471)) (lf 11658900736126696767516) (lf 140203773452463) (lf 1116987276057837596)) (node (node (lf 102815008792731) (lf 7305550241306580729868) (lf 102815008792731) (lf 102815008792731)) (lf 5436416071) (lf 2072701) (lf 1035923583350390830)) (node (node (lf 99517145063587) (lf 8117414150532183326740) (lf 99517145063587) (lf 99517145063587)) (lf 14967038163) (lf 3547567) (lf 1144046258828066868)) (node (lf 93091568025198314593337364) (lf 7852564549) (lf 3408215) (lf 12013699092))) (node (node (node (lf 10403094675) (lf 122056126218266) (lf 10403094675) (lf 10403094675)) (lf 9298023808193998979228) (lf 2007267) (lf 9298059818845317169180)) (node (node (lf 51131384569877) (lf 9445426597056309575692) (lf 51131384569877) (lf 51131384569877)) (lf 1613965) (lf 139104127525053) (lf 954868685662224448)) (node (node (lf 11342766243) (lf 8707800036183045177370) (lf 11342766243) (lf 11342766243)) (lf 136353804779672) (lf 3490073) (lf 1135012667535917120)) (node (lf 1515699) (lf 131407143526567) (lf 3162479) (lf 936847138179645452))))) (node (node (node (node (node (lf 548869) (lf 1071955127135223822) (lf 548869) (lf 548869)) (lf 1466535) (lf 8121016421) (lf 3391859)) (node (node (lf 7748434236364146507923) (lf 108862657576996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8523341855) (lf 2056403) (lf 1026906483659112476)) (node (node (lf 12684861595) (lf 8117450174931155845132) (lf 12684861595) (lf 12684861595)) (lf 5436465223) (lf 2089087) (lf 1144019870012129344)) (node (node (lf 15503581351) (lf 8117459208518689669180) (lf 15503581351) (lf 15503581351)) (lf 1810525) (lf 3293467) (lf 1144046259633373248))) (node (node (node (lf 2483134469) (lf 1153043562411065438) (lf 2483134469) (lf 2483134469)) (lf 16711622837) (lf 1007723) (lf 16107536451)) (node (node (lf 7822230220957683957892) (lf 122058944790596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953559225) (lf 16712114357) (lf 1080969474288910366)) (node (node (lf 10671579279) (lf 7231790287708884205582) (lf 10671579279) (lf 10671579279)) (lf 184724396580936) (lf 70927023841401) (lf 138554572636284)) (node (node (lf 130303739076749) (lf 9445669823322025230406) (lf 130303739076749) (lf 130303739076749)) (lf 69825498701855) (lf 3506491) (lf 1135039060915486792))) (node (node (node (lf 13355901063) (lf 90169483231246) (lf 13355901063) (lf 13355901063)) (lf 1548349) (lf 15906676909) (lf 7822176177757792567324)) (node (node (lf 153935386189844) (lf 129757136912476) (lf 153935386189844) (lf 153935386189844)) (lf 98531217821735768226848834) (lf 17249018101) (lf 1026913080728879144)) (node (node (lf 1286297) (lf 8191345238716696985614) (lf 1286297) (lf 1286297)) (lf 14832803989) (lf 141304224751809) (lf 7822320306140008218676)) (node (lf 1071961176664227982) (lf 70925010313297) (lf 3195211) (lf 1117024664285020260))) (node (node (node (lf 9961593105864873598982) (lf 120956211920916) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106115557138605) (lf 139654017630382) (lf 1080962877084827676)) (node (node (lf 102265051635858) (lf 5682263784414951669772) (lf 102265051635858) (lf 102265051635858)) (lf 745551) (lf 68727329366109) (lf 900818893063913524)) (node (node (lf 99517145063557) (lf 8191291198819703324692) (lf 99517145063557) (lf 99517145063557)) (lf 118211661586583) (lf 3293453) (lf 1135009369001033786)) (node (lf 134702591025317) (lf 125909316706469) (lf 3277151) (lf 16577495108)))) (node (node (node (node (lf 286739) (lf 936847139119169562) (lf 286739) (lf 286739)) (lf 1368215) (lf 8121016361) (lf 3408249)) (node (node (lf 83418980840616371454885892) (lf 129753378816036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325103) (lf 9224480056518695862450) (lf 1080989265364287516)) (node (node (lf 103914386186381) (lf 8191246158425383026700) (lf 103914386186381) (lf 103914386186381)) (lf 6375989319) (lf 115457138711701987074490430) (lf 1135017068803883080)) (node (node (lf 335909) (lf 8117459212916736180292) (lf 335909) (lf 335909)) (lf 53332555767837) (lf 3227941) (lf 131954817892424))) (node (node (node (lf 10000375941) (lf 90169349013516) (lf 10000375941) (lf 10000375941)) (lf 16711622825) (lf 200118431989860) (lf 131952939302936)) (node (node (lf 10268893331) (lf 114362497499206) (lf 10268893331) (lf 10268893331)) (lf 565315) (lf 16443547861) (lf 1134993975838244894)) (node (node (lf 14966579351) (lf 9445426598155821203470) (lf 14966579351) (lf 14966579351)) (lf 1744981) (lf 70927023808577) (lf 1144052855360962684)) (node (node (lf 1433647) (lf 9445723866517553774662) (lf 1433647) (lf 1433647)) (lf 105784551419033653416149022) (lf 3408193) (lf 131955623198804))) (node (node (node (lf 147336437276676) (lf 114358739402766) (lf 147336437276676) (lf 147336437276676)) (lf 33539064504349) (lf 13503584176538450182222) (lf 9297915703657241051164)) (node (node (lf 1253525) (lf 130856782774366) (lf 1253525) (lf 1253525)) (lf 126458200129735) (lf 8523849851) (lf 1080989266169593896)) (node (node (lf 303139) (lf 9445732842930482954254) (lf 303139) (lf 303139)) (lf 121510330671253) (lf 1157564759124345024) (lf 9371846808334429126708)) (node (lf 20401618984) (lf 15504007331) (lf 3178833) (lf 1144050660901109880))) (node (node (node (lf 1171597) (lf 140747421515796) (lf 1171597) (lf 1171597)) (lf 139100905971885) (lf 141303419347153) (lf 7379535384781250838556)) (node (node (lf 33537051025429) (lf 9445399575458545303564) (lf 33537051025429) (lf 33537051025429)) (lf 876635) (lf 141304224768189) (lf 1135006073687605300)) (node (node (lf 125906229436549) (lf 9445732846229017837588) (lf 125906229436549) (lf 125906229436549)) (lf 14430150809) (lf 3244303) (lf 7822320312737077985344)) (node (lf 134702322458773) (lf 1099008066820260004) (lf 3309929) (lf 14899634270)))) (node (node (node (node (lf 1204357) (lf 936857586157355078) (lf 1204357) (lf 1204357)) (lf 3825639449) (lf 6778593321) (lf 3219847)) (node (node (lf 117110136283283) (lf 114361826410556) (lf 117110136283283) (lf 117110136283283)) (lf 17114325167) (lf 8121131061) (lf 810742501530304542)) (node (node (lf 12684861581) (lf 8117504218126684389388) (lf 12684861581) (lf 12684861581)) (lf 6375989263) (lf 141304358756543) (lf 1135023665873649748)) (node (node (lf 12349415590) (lf 8117504248913009967172) (lf 12349415590) (lf 12349415590)) (lf 12839492374438441861148) (lf 3195179) (lf 8486529204579442917448))) (node (node (node (lf 13221666949) (lf 114358605185036) (lf 13221666949) (lf 13221666949)) (lf 94905178124558541550665754) (lf 139104396091621) (lf 9371846792941266337816)) (node (node (lf 10671546515) (lf 130855172161606) (lf 10671546515) (lf 10671546515)) (lf 11953940565910847266882) (lf 991351) (lf 8412499016312405999656)) (node (node (lf 105014032031887) (lf 8117450176030667472910) (lf 105014032031887) (lf 105014032031887)) (lf 12544200348022960848916) (lf 70926889394241) (lf 9371846805035894243374)) (node (node (lf 7449468943) (lf 9445795924111591833670) (lf 7449468943) (lf 7449468943)) (lf 17047478486) (lf 3195205) (lf 136355548954720))) (node (node (node (lf 11610988677) (lf 130851414065166) (lf 11610988677) (lf 11610988677)) (lf 68723839311925) (lf 140203907735783) (lf 864785696924631068)) (node (node (lf 10404368998033204142098) (lf 5460875833932270125068) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1646665) (lf 16980598971) (lf 9150620980841263448104)) (node (node (lf 10773132748219717271556) (lf 8117261028144852451348) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12618104422856248672278) (lf 3318163) (lf 1080989266974900276)) (node (lf 1532083) (lf 7852630117) (lf 3342673) (lf 9396215820))) (node (node (node (lf 1204243) (lf 108861986488346) (lf 1204243) (lf 1204243)) (lf 9298023808194401697948) (lf 958547) (lf 7822320292945868685340)) (node (node (lf 51131384569883) (lf 7674539165976971395084) (lf 51131384569883) (lf 51131384569883)) (lf 1941713) (lf 141304224653501) (lf 131953878990906)) (node (node (lf 8412526037914533249156) (lf 8191246166121964421146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295834777) (lf 3277077) (lf 1080980471687053376)) (node (lf 9002839869819446395028) (lf 1892455) (lf 3260781) (lf 16577822828)))) (node (node (node (node (lf 1335443) (lf 1062963873282097232) (lf 1335443) (lf 1335443)) (lf 8120639513) (lf 893035) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 140750105870396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8657575997) (lf 7852433461) (lf 1135001674701570078)) (node (node (lf 8117414155484147122316) (lf 8191345237617185357836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1513262256791076936) (lf 9445881521099734106302) (lf 136350985551968)) (node (node (lf 163834346553390) (lf 9445723865418042146884) (lf 163834346553390) (lf 163834346553390)) (lf 1826911) (lf 3211569) (lf 1080990367828721736))) (node (node (node (lf 4764852231) (lf 130851279847436) (lf 4764852231) (lf 4764852231)) (lf 138001528610971) (lf 139104396091565) (lf 7895918118056491204636)) (node (node (lf 7895918115861830975622) (lf 129756331606096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 15369674949) (lf 2089207) (lf 9150485872852442087464)) (node (node (lf 1302685) (lf 8117459183229922230286) (lf 1302685) (lf 1302685)) (lf 14295916693) (lf 141304359002361) (lf 7379535397975390371892)) (node (node (lf 104465350049934) (lf 8781650099156684619868) (lf 104465350049934) (lf 104465350049934)) (lf 139652943757470) (lf 3342661) (lf 1144050653250650208))) (node (node (node (lf 1215997190170861574) (lf 103364025614356) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 106115557187765) (lf 139654084813030) (lf 1135001674567352348)) (node (node (lf 102814874558611) (lf 8117206980551277395980) (lf 102814874558611) (lf 102814874558611)) (lf 5436416069) (lf 68727732019293) (lf 131953073684526)) (node (node (lf 99517413499043) (lf 7674728321559367811092) (lf 99517413499043) (lf 99517413499043)) (lf 14430134471) (lf 3178765) (lf 864793389479493690)) (node (lf 93091568007182266614972436) (lf 7852564517) (lf 3195229) (lf 12013748250))) (node (node (node (lf 14161191059) (lf 129752707727386) (lf 14161191059) (lf 14161191059)) (lf 4362592315) (lf 2007219) (lf 9371846795140289593372)) (node (node (lf 51131384569869) (lf 8707601870102859120652) (lf 51131384569869) (lf 51131384569869)) (lf 1941725) (lf 9445872513900345131228) (lf 105564659777600)) (node (node (lf 11745435815) (lf 9445669799132769419290) (lf 11745435815) (lf 11745435815)) (lf 136353670561944) (lf 3522841) (lf 1144019866924875840)) (node (lf 1564857) (lf 131407143297191) (lf 3211631) (lf 999897532962947084))))))
set_option maxRecDepth 524288 in
private def p17449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c228bc5f305d210c445a434585d2203218ec4c3097e0eda182c207091a10020c4c30503120be417e892f128e0c74185830d068a145c40188df100a0d84170894f07720edc1678049008e04d449684570426034409f83790cf60d2c0768928868b0c140c48947067701144a7430583120be449783091189062649789470312263c184830b061a0ba4173831b114e0cec182804510950cee1b083b9026624dc18088da860b0134182836107720edc16a8121025e04cc0958135097e145c49c8801125614641fd83ff042603441a283ed091e0cec196837b002e007c03f8a11045e05dc493893101da0f6c001842e868b0d14264837a927b03b4513492f928e0624184831d06160c341c383c7125e24f452a492f929a24ba4a7c2e10bdd253652488d0925f0bf44728951129e0d8417083b9076e0b3c0958457125e03d409f867a928f06241838947078e22e24a3c30711420c1c2c2c2f9116108ee0d7819e831308ec0c48585060e0c2c18d88b70a260eec17e8935826601d22c2c18904760c1c185830d126a248c4c945818c06161206cc0530abe18542c0823501b106260c48946925b04cc095892c928f08ec1b0823b06160c341dc83b70a26251c17e88e305c2252602282d0928f0c2c1868a4a924704cc27ac5130775062611d898f06160c340c4892289df13bc27a848e927706fc2334933831e27ca491c36107720edc28981330a2f24ec17c894883130134185830d06360e1c182836105c20edc16782d1097e144c28b8189008a011c403821301a2208e265837c800717c42fc86150bd216042b38002901b2034028423b931e0c1c184831d06160c3417482e70636293c11d88b3008a214a3ffc0cf0696028211dc23b1165131e27480ff058310c44e8805284770be417e82e105a20b4c261835f06c608ec19782c106da0d2c1a484c707f60ffc410848f0a220a943ff854c854b0a9415582129043076c0ec80208fff13743ff4813809e20364e884308fff2314466883b086217dc30185e10732151607d8868898f248c4df89c112da009407d804f0ad216ac2f1839909ba13a44c582a908e2154a11dc8cf05c20b441b1835f09860b4c17c82fd07f60ffc11d81db03b21ffc4108823004200e401b8813101a0f6c07d8a448477294452c84cb098e2934109848f128e0a9411d854f09de06ac385423b929a151426d823b126606ac274870e94b30dfc0688213054a154422c807514af04b40364a518a2214542478213098e03441bf4a4d8996084c28a81bd00da118c2a284cb098e084c247829109b5263e18482fb114e263c17d8307061a293452884690a260eec231806b06c224d24c7c2ff05f60c1c184830d14aa24f449b8a49131d24f6183830d078e24f4524899494ab26841e3899c94a717a42d04a51860e0c2c1b08992949f0c244534a4d85f60c2c18683b9076e144c525c133127529261b08a4782660ee2512c029144904b60968131042529160128055148727442174a418bd217e251fc0390585282e25f82931415148625f8520947b08bc0cb424183ae09022c7c14f0b1d04f610181ff027917362e682f0947716dc2e84a398052014451bc321146b15a42d585d684830a441204a339422027a518c56d145f185c2f94237894a13320e9c1d3046d28b630f861c81af0e1409180d69457288c0284003809e000c06b45b78c2e16da514c5f50575289e03c804f01ae275c2af4a25809e0ae4511c5690b5616fa30dc5e50c2a173a2d8c5b10b66186a510c295037d287e0c184028ab315640ee4a1d86c20ee250dc17f037d282625e822f1411286614b8460942f082c0ff8196899b12f411784cc942b12f42664a0d819e027a306c229051a0ab22edc60d0bb523e607e88f883bb07440ee495d89822832306c61f0c19140626a850089ff075411081f4886f12a421b83ed090a13fa4a9c95301ea25722aec55d0b61284e1e683ec942312f425382270999283e04680c28af7168c2bd4a0d879a100a2d1c6190b45282e26c85208ab3168c2ac857b018510160c384590809282625084cc940f1224109457d89aa123a2adc55b0af927360eb89cc940b075c25f84d9091d07ce0ea81f283ef07540fb49cd89b22732501c1b31099280620f843093ff187c2ed49fd89aa147a0e2c83710660b6441a41c38386082c0e2418b82a2062a2bbc6030aed07c60ea81f093f7075c1204505895614121fac4c1030a0f3c20043f187e211f41fa47cf8f061f3429587ce93f308b40cb45ef86c20b422abc5570bdd17d62fa85b98c1616e24fbc229032e0d6e10582ac833312ec1ad4195832a08040cc49f5830e0f3420049f3804e27c602881cb13df158430b859e8b2b18542ca455580a2158c2aa85b9057527b61ec842e93d715944f4c6030bc116662ab859893cf16f42c8c5e90b21165e30b859693cb06dc03149e380c6274e4e985968b1f009c2c7805093c310940da819c8bbb00b40c783e102b10d5e1ab84790bba186430345c18c2a17024efc41f085d27762ca86150abd276e01f806293b3018c174819c8ad718542b549d78c2a16024eac58313a7185c2b649d18bf217a42b3458f82b2158c305858e83f707e40fd82a0939f13040c18212939b0a4c12249cb8f96102c36c49c988121e924e3c183080102d61b480b506fd27160c182cd0805270e0ad81650041) (ReplayFast.packedGroup 6 0x157c2cc856b0c112776013814f00aa27744f04a5587c20aea528c3350571293e2f6856d0796014a4e9c9d300c529362af80548a4713542914a4b827e01b2524c3cd0801291602e807493170c444c54349835e072a19ec33d0692123a514c38301b5289e2df8a1f8ad2013a501c363017d17d601585f493fb144c1db49d393a606724fac4af06a527ce270843493c7053c0ce49db89c210c24e4c361059d271e0d989c50ada018a4e2c597083e06cc2e380130339270620f85c6937f06cc4f1893c936f17142f849b5936a06722fac42f0bea263a4a1c5c5128526d62cd85cc936303d402949ad8206200a4d5c55f00a526961c085cc9327054401043418682123a4c8c0fb004a01524bac10312e9263e19a82bc8947128c1e683ee8c3f00d430f498d8c0a1142493c383124d262e1fc82ca9313107c2e24981870a1432066c0c9019a084a4bbc04500d925d603e80a092c7014400080629297017449fc04d00e924f620f89398366067a1d4c41d036e18540318065075200342e2429389b20a4c1214625836e251230cc12301ae00240304617803e027a30ac41d036e114a033c00b00cd182e20f81b30c13018c005819c8c0f15ac2f6c1b3128915860d980628aab00a42aa40b5898602d2286c02512791316183856085730abc15c42bd855e0af215bc2af056d0aee15782ba896f12dc262435989760d6225cc4b90a19142e25c850a858f0ac416342cb85620b2a0efc407139107460e881de85930ac416445b3820624fa2d5c1d7127115fe2d9857e8b3716ac2cd45938b56164a2c4c5ab0b1115d62d585748b8f185c2e3458d8c2e16322c5c5ed0b1517f630c86068bd317a431245a98bd216a22e1c60b0b85171630a85c48bcb18542fe45c98c2a179223cc60908f10bc62e482f08b8f171c17845cb8b960bc22e2c5c505e1251618989da9283130450f460d897e27f2202c4c10809150e2a1860c926313044fa424583ae0912291c4bf0a45147e25f851e810f076c04341f583aa07d2201c4c10805180e26089c6880313042004483898627121b4c4c306d10c1624183048bcf180c2f3461f842603340f2809e8bbf0abc2ef46058bd2181230ec41f148917e628484528bc317d4217458385b200a419185d10796013a2b0c2dd064505ee274839682e705ec00c81728a1f185c2c1429d803e0292001c00306260a7449888488797185c2b0429d800624c414e830f0626214a14ec0d900e6000c1898931053a036417a885101fe20a214ec0d900e60a72160c5e10c0616ea14ec003062624c442a80d900060c4c188893110ae0c1c187831306220a7417482f5058210c42fc85e90ace014c414429d8a4a144c23684f5028a04fc33986950d120a7425c850f0c3a187c2f583ca91f7250448f80f711f5250607980ff130124fe0938802926301c406c491389d210c2488c05113de073a271c515037a118a160c4e309d2252a06cc00301b20c1c44b40d9800603641838313109d03660378003061e0c1c16081210266049c4bd891901e60b9c06c42c180060c1c16080eb106e03cc07c887910062192160c003060e24441878837117a22fc17484f51186138c1604911860e0c4446046078c0e11e2487c0db001e0682485c23510f12016402887891bb08d44bf45f3803a05d22efc02907b215522d0c3950a2f177c2e8429b8be6185c2e84003912a000c46e8945121601cc488831712820c6449f84dd121e145c489851308da153c14d896301fe13a402985670bd216844984963836607342cf86170ac2014c40080eb01f225d44b1896d8256200a4a8c9ed07b228a24a2c2f511b9250e2f889ec926324c40e6492780f2036a485c07111b9090e0eb824291bb000c46e890b0602249a485c8dd00060c34485806f122125064d484e91361242e18088dd9216237249fc4e309ca26aa493c9a509d2268a488c94109d224fa487c91109d22432485c2f9124e243c4d289451215243e1748309121e26c44a18990924f0be41748927134a242c4c689438052250a4a2c98d00520ba44a1c50100a1249e45a830b061a000c26e84e3124e250c4a284f50a2604fc0a283b7073a0db42a649278006138c185839f0266249a4a3c17703ca084a280c5670bd217e44f64003800622521a2c4f50a020eea001c34500e6000a49bc18f110d000e00188ae925314741dd451785d224544db84c7135d0d1649485170c2e167c1a28a03039923761748835116a131c4584345800624a41a2884d11ba0c5c4598319116e0a7c12588b908da13d409a812b035627ec37b48dd9252145c30b859f11ba251c49b494d88da144c2314947800624a41a2884d063222dc14f88b908da237e0d5865a91bb04fc494884d062e22cc18c88b70a2e185c2cf88dd039a0a7c46f434585d226944858345098e00a44d182f9131924e626b8242926f073446ec2e9126210c42fc85e90ace014c0d988dc926306cc4a0492f87860e5a496c229055924ae2ca85f09253000c03888ae92270ba44da8913098e26b2402c23504b915a62d585688007000c186884c900303cc0294003900a048418482e70266049c4c4880112ee01bc48780f30005177e30b85de900b0c34402884c924f22cc45b88df89ea22e2402c06f05d222d421885f90bd2159c41a8895068a014c079802501d621dc431880380fa038a400c2e90862)) (q (ReplayFast.packedGroup 6 0x1820ccc4970331258e1868962892314d424846f381da1bca3cdc3090f350046009801094bb00b452e4a61855e29824c7c02b131d2c9609584f48bc3178415d413b82760a5c0364b2196420c8a591c2d715652c8651d82ba961f159c2128b0e95870b7c5614b1f85be0aec51d8ab2963b0b7c55944338be210ca1d7c381075d0ec630d83b0957f0f0c55f44eb820604a427582890299286650c845e8c070f343014abb819a2aea584c0351611288e0148a2313212c6e0668810944b0abc512456f807e15ba303c6070b9d182e2e7856b0ba2165c3054ab193ce158254cc9c10ba10246048802094c70c24558410b82162a624ecc2b107020c3c2e2499383660c341918a9b0ba2002c2cb819c8bb70d841bc45b183662762132c381150508661328a62833302b410c85db033113ae03e80e089a301244c942bf857e0fb417f8352850b133c275828489230874248824d09a20a84275c5b109d512b625681f29633125c10c41d389a2074a0cfc28f08c5066e5208a0081b716544eb819f03360bbc00780da896313bc2a641f7844612c40b481f683eb089c0fa4b17844e129c0f94b15883e204a589c9ef00a525160d989448a7b0a7c272853c928b2514262421b8396086c0e64b1181fe014a586c04500412bb61b183ff04252a7e2b58aec8ee7158454f81ca84bb0a7c12e45f38366072a22ac0450baa115430282ef089d145e1c18b0c872f145c1cb42ed8a621dca175c0150be50976272825c80230bac00882ed161a08d42c38b0f8b320682586c23501ee036a585c081024a038a584c1e902e12c1e08982a904f927ae4f58052960b0fa41f2848e96072af44c844558baa173c30285c907620eb4090835500da0b540d783f708a92c06099836100da0b541de81af15af0fdc283845494f30f041848324943f054430f4a0f808a0fec16945e386160c922e5c2df15ae2b9a178c41f046a0bc42e585810b32036c0078ab888ef287c2f14395808a17ba19cc4f708950cde1ca805283f30ce423b8336818f085c50740c1818e07e40604219843212da023c04714f128d651a8ada841f083c0cb4aff8c32157a57ec13901d128de00f801901490a7601a829d02f1013e51b804e94f7005453d4afb806a0294571c01f02ed1be61e585d10dcb0b7c19146e3823a028a24ac495096d093e371824f0ca6092432b424f8dc6092c12786e48de701e40128ae301b51b8e32a86e304aa1bca24cc4990e2e126c3744499893e126437740b381661c1437782490df102ce05986f304a21b92059c24d04ae1b8a057c0b3015e0082405c50d10152be6014805080c70c340314af785be1f9257aca9b0fb12b8657088a295e70464578c4f907392bbe0c786ce95db173c191461993ae15ac18b861895d70f2c574c5d106452b9e1ec82df057529c60148a7095cb02e40104ae38b02159402a45eb945a17aa570c2df05ba22823b1c25b049e1d8a56fc30d06452b5e51d832295ab2b5c56a4add831e223a535c02914d52b6e183832295b3130425f845e902300d404f47c980f6027a2aac2af0aa91da61ec83db10211d5e3e4876904a21d5a4eaca7313aa035a542c035014602840ea8a8495af2b5c36c84170f8d2b5e20c84130d9d2b5635e8799082a1e92569c369059a0dfa568c41d06161712567c327085e0b5c1e982c2959b04841aa83b29597044c154814c959303ec4c8839593d60e52563c3810612171a562c36d05a12b0e2b185b905720cbc1ce4ac186c227f255fc5090761249e09583b8811f249c047825107310b061608398957b28d41924abb83c6027a55cc41f03412ade51d82b8955703d4014804e8f43005400e81788f370e042e54797804e0f6c55546bf899e142a142c52b050a0a82141c28305411aee3cb86bf0d76101c35c47978f36105420787968f371e84205879a95370c3419185d700c5135626a8520925f0e04497406182460e1454d8060956b009c0284ab386160c8a4a2c5d712892ac61e0831e8fff01f43ff43518b8a17c421842918522200a1a0c3510681032e06880cb042503562cb83cb083e171c029805101aa00140d0496d820625b22ebc5750bad164e2c985fa955f16ac0744aad8b86174a555c42f155327440284aa7946a0142552c3830b8d2a8e09983ba954300940284a9f8ad6167254ec1b30ad616544f289e7801606722eec14f005a0f842ee89e70575254620f82af12a12a6e2ba85cc953304e44014a8f89622a3a54bc14f02b12a1603d8212931b26342e549b7883a26dc5424a6d862229b254ac41f136e10ba549c02d07c60af2548c36305a12a3e0b681f2951b06dc032419d883e06724f2c31913c915be0db89450ade170c4c54a8b86c2100416a42918522039a528c02b14a12a2621284508ae718142b94a87862a1142542c3e3083a10ba254c4a907dd2a0e18a85c493db107c4f64a81837606f41094a7f82c2008253ec0410086084a53dc01d02ed29e6024821294ef0b6c53ac02907b229c6538804e9447288c4c74a73862e048c0324a7194460aea534c029036629a44a24a6f80fe123a536c4250b8d02a600f8174814702a400b80a2884f109c0cf4a6994d215b2535ca2b057129a61e5805094cf049c0364a65806a05d400f80a094c70a3c2d54a6181f60cd45124a5f806e1ffa52ec2db14a9296e00582ca94b313cc24746098ace) (ReplayFast.packedGroup 6 0x7044bb8baf024e1f743ea87f90fde281c3ef481980561f72404c0291766202453082ff10312c360ec81db16192fd608480b694b7296c55a4963861a06cc4b186e497e70c6c49f4bf1831e1f82587c20703fa07645874bef85f61fca5f6c1af1265258e2e885cf079615ac4b14beb953600045e64b89836a2e225f4c1a504e92e260d9880696eb0c1c2f6856b0b9e1b9257ac1b315e92c3e0ea819702e12c2651789de8e87095c126874287330bbc1cc403380662082545c5cf0bc5296e2b185b905be2de2412c48d040e2a2c4124a438a26153a027c025009d19b633a82510cd9003e0148055161e157c00789d70a2d08f603e823d16e9262e5c485ce8b870b742e146179486014a300c6171611170e1628b591145114620e831108a217fc30085970b86296c0ce4973800a067230dcadb155a262a1d9c61b0765255e076897292a7254c07980ff12ad2ec607480e3020e090a503c425176112062408a0696a7095c32f47a5957a0142139c11303d209ca35ec7a50f3e103c35e485f96a621cc076885e935b04544d6411d868e047230cc0f50c312f9e11a8be4969f2d3c46283c51195006600f8019146e051c0534be585ce0ba44874477805203fc23b8be389ca24ba5e3c425178d2f860d789e297bf01f4081809e96732ce415d4bdd851a118a401c10d10052f1e0148bc697b7091413a494783aa07640b840e781ce02142474041806a2e0c00e8041128d2f6609380e897af03fc07989789663040c5984bd5825628725bfc4e115532aa45bf4b33966615925e9c3170b892b7e4f483988baf007c00c80a680cb0c3456f85d700c92f4607c80ff12d52cc603e861e935b2c2c08a8035135a01f45984bcf897a12fc2a84bcd861a2d2a554c02915512bb62a9854f0996145402382d115da0b4a5e5c0470bdd2f261ba8552978f0c640dcc1b90c1318240284ab180a2159c2af85990ad62ac255bcab706452f162d582930a9d2936067861681b708d407980db1499017e0d7812100bd2d760f48b5c97870c2c5a54bb181da2ec45264af182fe28f208ec11d15e12cae01483d916552f06154810702992efe1a38ad2977b0d1c1ce4bbb822a0e725d1c0cf068e2e8a379c0fb09c2204a25cc3850de504ee09d84b896930c3c5a444b9897222fa2aac3d905b615525b1c153004104ee09d8aa780520144347cb630acd17ae20a868e89730b7c55343c9897217ac1e44bad86162eb25bec0cf16f92a9e09d85df154d2d9612681cc823304641ce4aa782762ef4553802917752a9e0148aa7008a0c8c1848b6511992ef609d8029176622d25ddc0510796174455988d2971b00a45c64bb980522eca5dbc307176b00a437c805097672a9c56d4bb1862a2d2209dc06f02752ebe099806c827704ec41b4bad883a11425d5c35502420eba5d4c1e5014504ee037813a974f13a421a498d884a263209dc2df02752e960228b64974704540504ba1837a295a371c1330dc52e7e0898b7d83d2028a5b2c36102660ef416a845d00d92b9e1c1882c827720f409d8b71105d04ee41e82af027620e4573882b16ca011441a8307173e2df441d4b9f907220f4157896d105a0e0c0228835060e2ba25b2cb6510760c245bec3811532298a5b2c13312da01b44168b6506160c1c41f883506c20b5422e83bc96cb0e0c574ca9906452b9e52885b90ba6298c5be8323156620ec1e38307107e04cc42088350dc7144c306c361077904ee41e8ae70b66045406780350dc60d1c416839d0142028c00d81ef027620ec184838515d20d1615789c0827704cc1a283bb029a04ec2a0860c95cf20f4415802b16ca2b9a5b0c28b0559046e08d81e916c2007c408435786660cc41ab4943855e107c4a146e3868e1b8a5cec3ff05a92e6e0a983d0973301141b082d4972f17442db8b78972b10742184b938a32136a5c8c0310346046c0f480a7171f007c0bc4b8d860e172a5b3cb670b792a561c08a9497170f640158b6505752e261c18ad0970f290421a4b858b2a06725c1c1d503b205da136c41f13b107c60b1822304da07c25c0c02b0b952dfe1ec843496fb00ac19a8b3a96f7144c2a84b79805a295252ec1d503b211fc24683ed02ed28ee2628a3b14b92dde1fc8b5a96eb04340734b6f96da0c8a2f0c3d9083e2dbc00285e096e718145ad4b7187b200b42e582e90bc10bc61c180f705e12dbe4f6892b03392db614d89ec96b710945ad4b6b803e05c2371c1e90dc52da60de897696cf29044ef4b658b7a2d8e52089ec88a706d422949b7855e26da5b0c1a316112d7e04080e896bb01f4086881096b706d42284b5985b622ba53fc16f14fd02a600b80a8877f12fc2618133077d2d5e26084c3008a0b525aac12701c92d4e07980f910b52c3e01480f3046a2c3c02a4b5186160c1c45b4b4f87820f1c4684b4d860e0c244594b4b954e0c8a5a4c3850b892a0e1c0842515052d1e1c1838112f52d160ea81d704f502de0ed81d701cd02c605b80b110212d0e16c8ada958713f408c8029158601425a0c07d021a00d40f480a6967f0f4c16f8554945728ac15e4b3d87962cd259dc2b9167328ec1934b3785ae17ba59ac5d114f12cce4f4892e966304a4268861e965f07840b94b2d898602ec1094b1f87c22c7a2fcc3150bf12cae16d82ba96530aec593ca3b14c5125e0f48172850b14ac1424061862e))) (q (q (ReplayFast.packedGroup 6 0x11fe1f08a9688df10743cb445187822c0a20dc2dd0c3506460bf8190882707fc105819705d510361e086c8881306cc2f043ef80920ffc169431f8b420c7a1e4c2df0bbd06d61fc81b508a10e261c48b94876b107c489438d96121742194c48900a10c161c68529079108261158a14840b07d401a8b16818f02342bd80c683eb129c0fa40dd81ba090205ec0bd15c9075e0028054838f075c0ed8bd880970ed41c0881c8067082403887d900660c1410382050096071c104847f03fa1fe43f981b708de285419484088067106c02580330fb21fe436a87d507db107421785f10bf615ac2b489e500020142019c04b0852106c1038205038e123423f83ef0d8a00c41e983ed1712251c01981a300761f643fc87e306322a744df85f10b3a2d9421a43ef8da2012c214847f091a0fbc5f88b890d6d0c1602583048813104c20486db0e6a10ec20387308813102420686e108761cea209c7330dba1cf421d84130e710a6e0db83190ee508263f5804b07e610a4238404b8d9a012c365405793be28c42b0404b8db20a6c0fe8207032e012c01886c514ba0f4c019803b0fd601bc4ef87d90be206cc361404b83fa081c0cb848d08fe2fc41f786b900ae00cc103820900de0b84025405783fa081c0cb8bf108fe12341f786b905ae0b943b486b300ae2084586803b0fb22bd43f546b985fa1da435c8af70fd51b66039829a8daf25cc028429b85361b2c0fe8207032e1b543ea87d913be17c42fd856b0b2a15a45b980508dab0f4c1ed83d90dae1f8214dc29b0d9b10a4365429b8d9a01c4246847f0daa0f4c1f683ef00722c343f487eb13be0a6c26246d583fa081c0cb813b0daa1b5e5c180390fc91b560fe8207032e2fc40d486b30da30f6c3f046cd80e2207a365c3f30fd611ac3f946c580622e0a361c56b00c50ed60eb81db07062bf440740bb876a0a6405d8521090e0da235ec5270f751a4e0148a2a88331a2420c86908d030a34290464f8d021a241c686928823193c208468394da2b82327c64f07260e3c3c9464f8f160e443c446478c9e1a0c1c8838d0c8d193e36286cb071e193a341c6830c9103c635e80f501e223ba35ec92101da25aa267c0e501710f2626783a7050e0f22345c4150d811a1e201863e874b1a2c34384150c91077e0ef83a48d77002c4da468d8782182a342c87b107203cc44c46838d860e4c365467791f6226a321c89f11360f1444b464180922e7220cc5330d2505d60a8817481f303e420c895301f6255a20cc0f9102906e618c841d0371104633b867d071a19e21d1c3a30d7a103420c86d487471af43e584110db1077e0ef83a30f3d03e607c864111ce03dc476464181de23e207cc0f912a518fe35d863f0812105c20986d68c7f18fc20684110da118fe36684190f890e963cc87c3081a1f1a1d1c4130f9506065de89cb0f8d026e04d81810d060eac3464181874e0e94342409b8c8218fc1d186428123026c048417d830205f2558c38107822ac2497c4e1125d182e186860b06492fbe2cb89c1179b06d4009819c895b058c256417d82fa0082541c2af15051df60c7888a8eab1d54124877c977b2ef436784070da92ef620a840f0f85164e54b859313bd2a2e5688a8a977318542e8404f81f6013a506c1bd00d912b611184ac940f075411182128a470a5c29147cf941a1f3c503878696b301145d74a0d8a0e28324f0c52f13c12d261588b4894db0b7c5ac449184fe124230ac2b114d90f9618c861487a30f941e8429180fa0a42046c49f0119045608a8bbc903f0fcc40f4455862a11524eac07901e227525cbc13909e928d616e8a3500a52de601b80cf069625d2567c02f12e92a1e20e8a86866f0cdc2b383cb065e29042e88ace96e7000400285b096672dcc2ea4b1f861a2b2616f8b970dc92b1601682df07c22ce21e8c15307f60f42546c31915191ece22c89308b970c342e5800115351ec63d887770a561eca558c3351591289e07d899109c22cca506c7cf141a281e2978a06941b149c3c24a078a6a1f424f0c5270a5a1df2393c7010e4e14ac394490f8052289c15e48ff87b20f8447f48f188ce1184289847491d306cc5584827827601d2412c41d12250f3e09c83ba83a30cbc06785da830b06141e78402811b085c04681d0903300d40f48178902b241447480f111e120261ba8ac4900f0b6c2b740b9865602e404345898b12166c48747fb883e131a3eec32f147d03561e58051000e03523a5c0270f2e0ba45a546d3808a0b4a222c115019e11122e9c3f716b50fce1f98bef0fc916f60ea81db1419155e55985d11696165c244c00513c111161a380a28837081c0fe819687e71fcc5f787dd040e07f416f819707e620240ecc1d903aa00d40bb43f38836081c0fe81970636123423f83f3100e01d220dc20703fa065c16f831b03b2075c0ea806f083600d40b88177161a069421d844505ca1d2c3b087a704a21fec5dc88148837123423f83f30fc2081c0fe819705be0c6c2448205005a2de41f08b1f0b7a16e42ab85d306460c9c184818f0d9e1ae420d82e5008a20942348ba50a42209c29686d28fbb1fcc10381fd032e1f7440382df101317743f0480783b2075401881a702e11f763ea8a0710320b7c4048b4b179a1f741858806940f1f5416f881910122d2c5e683090fb22e943f747dd90320abc1038205008a) (ReplayFast.packedGroup 6 0x2b8a20dc42508a5071617d81c4871b0bfc1c682dd0ab20c1c41f883b07f22acc20d85d5007618145d781af15110e3616e85590b0620fa011c0230ab20e34417443585f620ca1c6c559004628ec41982fb004615641c6883c804710d42d1858b05ba0c1c5a581d30046009407580f510ba1ffc0d044358b16168c17c888a822b10d426e81148b47162c5db8884867311a419c458b85ba009c5d945839072298c1c08bb88abb04ec47044d7958e2cd2132c26509ad0e662748399098d156e07f8be2872f0e041e0839714f10e3626283db0719156616e855905e20bf4037884a8ab30c0c1838945063604ec42a854796da1b922a1cba91509125e0d284968a5b20b4291c4251549141616f8a54866f0cdc02944d78b9e29e2080c597145e280406a89c1033a2ae41c581b1020113060418b04896f0f2c2cb832886930fdc205834908c112861e584a085830b0415b44b393162aca257c1b7153512b6282837e8943174426242f1860e2a7c2f6401180220bc20dac2dd0369126e2ff8b5a809f0f0402741cf853e073a0bdc0ff02f5125603e80370041124e22e8522882b12cc27f42cb860e0b2c26243a395aa25741d1438987122b42207c71b0e32102c35843f5814e0ddc04f42cb955a0b2a1cdca830b9d0d6e0bf846086a30aa42a94313897a12fc2a5420f8406083a10fc21f096d0aee01482ba813b128404e42bf979e2bb2150c0451601010e01286f28083010c020428b860e160a007c0f3001d0a065fa89ac84ff12bc15f426f8512088412f82ac81df09bc076890101de23ca137c95b12aa03cc4754267883e0d42063c28b17b902ae05580c6818b02ac0624263828a01b2130c20106b5096e2a18259829209ea108c31308550836260820d042212fc49d416b8626160a03cc0ef005601e20afc15f02d6008212ac5110aa1092e336824904ae19c2112c65316a6195a095c12b01c9087601a81e9034a044c300421983b602145824125824a2d7a0fdc9690786259a0fbc48912ba117a0f9c429032507c639287290a5a1c720eec3710659064e1f987ea83230fd4524817682d30c5c1c089c681bb0a6c0db800113e1030e082891c8117022c12a81dd0b4a168c2ad85af03f6030a062c2170116126c12d8558813b151c104408d865e0de202cc7ab0eea02343a78059044a1c440c88247151e1e7404e87ad04b219fc04c81f10d1502761128247151e1e74131868a80b31c440c881690d821dd431b87ab011a1d3c04e86110ab6099c39b87a9018a02ac35580dd0eca093402c87ac81bb086406e87ad04b219fa062c21d0189016621f824704ce1cdc10c8765049619fc02c81ad02da10520c8c7950eea1eac046874f013a184c2ae8539043a0a84140827f0e6e1d9438882610432153444f4169811a1d3c0b481630e2105a6046874f04461e543ba87ab013a184c2ae8539043a05a412381f309660dfa0b4c2a10502064439b409d8eea1e5429c821d092a1e3425b84930f3a09bc36081f7044605a404b809d02fa064a137c21d096e124c3ce840f0f521e8c3d981c90e6d02363d587950eea14e458c87ab0eea1e541378637011a14e410e86130aba0a0c0a186aa84df023429c821d16321844309855b0aba07ec062408d8a72091c12a825704921c4433f87ad0eca135c58c860f0b461ea402c843f035a05540a38637011a1e341cd850484c709bc25640dd84c60372133c1c90e221dd41338221151e105620a879c83a72bac029409b8292051404d410183a604042c585a68b3b011c16a44fd94fa01b202dc05b088206aa246c4c1030e084a244c45f030e118a23fc7710f4e09343b0442b836623a420f80050002274a1f0c02d08fd0e461288652857b1234244423786f208dc1be41a1857a21d40d0887905ea21ec1c8888307c22dfc43f43e183420bdc43c4391857a21d407580ed10b6068443c82f510f603fc439839110fe13dc1ce8871032a0f840c78693065e191a1cec4f703d206945834391834221e417a887b057a21d41ec802900a21a4c2b38393170d0af60d082f310f1068607580ed10b60af443d80ff10e606845f982fb07222cfc43a439187220bec43a4391819e0e441e383c1110621f4154813302990e460148ac505be21c459d832f066b07a42eb833484ef009c11dc30d0f49068615e887b10fe068420f8a01101a17c452080050002001c2b585950baa1e6c0ce85b1098a21f40d7884516b221da0d0c2bd10f603fc43980ed10b603ac1c884e111060aa426e839d07b610ac43881e904ee08cc305884503421e940288309060e159c43e88770b3208ec5ac41a1800a001c0d085990baa1e6c26285e310fa21dc3718880873b277c52085d5098a178c1928a7910ee2204186887d0dc6211215ec59d05fe21fa08cc7b70f7214d43bc40ed81da0af4044885f073a16d427e887902320d0c56188748b6b21e443f859d87921672261cabd15690e7607680fb10f50af607680fb10f603b401280eb098601442b38563148216e42da843509ba0e741978343057a21d22dac3d90b3b0be443a457b8ad610742e2800d13c9130e07682f710fd0b3e26184c1059d15de3df87c10a6a1dfa294c22d045e0df2246c48d0e0a149c381448d8a5e14ac39544898e5e1c1c29a872c866b069440c408f85b6254203cc07907060cd452885b50b76275c2bb89e9011d)) (q (ReplayFast.packedGroup 6 0x1fc0bb85050957053440484aa8a0b2b6449682ab054a0d6e4e7835a895710a41f98ad907620f4403a814500d604cc23184ab0aa615bc33b85830afa162c28289208b1703fc07989828b07154c44f857d878a0462255c4ab0af915be2a98419113e157612586690cc619ac248866089cb265c4cc84e507861c822acc91d137625a4511899a858f2f5c163891683f722ec51181fa846b245c11a8918867f0cfc582453d85be224a1c8c65f0722195228bc7bb0f6e14bc3bc450581ee23f2273c64d0bd61a421b7c035171e0dba262c03509a2084c0238363019a02fa1b7c03510221e84053836f07ea0b4207ecbd111de03f449044a188760464027c84114e226844cf89610612013a23bc2df115910ee21d83c50782267c5388920887710ec48f8a7113391116375872104ae1bfa21dc3c712de249451189a087c32cb402382d086d70dac16a43b186060ec2121c293033e090a1eec1350a3a0ef21d8c3b111120ec40a988af05fe0ec441b8075032a0ec418388bb07ba21e407a83e0886f044c55d43e1808a0f842348933118606bc4bb8b59027e10dc45e43e187c224ca21bc3c30c910fe60228a6687c319340d78a4a87bb01145f68a6687630bfc1d883dd05f622121eec3b1105e054c443888b07ba223416f83c1061228e21eec82f174a258c42343b187c20f7452d82fb11490c8618483b106410f7603a83e107ba0f841fc819517da10dc4bb8b59027e049c5a7887d031e11a407a864c886f10dc5ac81af004e01442b383cb0b3217444f182e9064910de0c78933035e25dc09f81270c9203d443e443586aa0eb21f0c3f900ea011421a883b16b206bc0c781cb0b3e16341f0894f106510d61848ac908690fe61fc8153156a158c2dc80270a0a10b617d88a087f3054c41a43e786122ed21eecb3d156900b601682df164e14121ebc36f05a10e7657f8aaa86931be455543418c82084a19ec965156226ca19cc3c10702168453c433594a617ca064c03503d2044c06487c881b700a406d40d781ee035a18fc1a5165d01e603c884285e32abc225404b9036012c405880e858b033c16242c781ee23da0a9c2ff02a50b160d28101003e206215dc1270299097609a8928846b0f0c48e415382a60c0c522415385f6170c17d82f105f6001445d8153063e013400282c504ba0b944518a6114d62be4432832f0ace157c2b180cf006a0e744ba8a530b32275c2e085b906f2225c43c800905760d5411a834917ca0b1a12ec153063e013400282c505ca228c4618a6114d62be4432832f0ace1c2c067803512ea16a40d28879112e002412e431f863e0b14199c2fb0d050c7e17d831f05e30014178431f88d2054c002831f0666225c45d88a31186298407f8af908ee139414f88650ace22f42d4896d10090cce00288bb114629845358865065e0cd218fc2c505ca00141e9843b086e1c3c45d88a314e20e4c535425d846a097216ec18f105d054e0a982dd00e60014427415385ba20a2048c153006a01045b181770122024c04b854285bb01bc16e4307831e2222178c8a30bba222216ec071000a20da16cc20b12ba2862145c91b06722472002c2dd000906d606781b4800b1314303800480470f2c4d8400589420012004c1a101ea1a12002c02300120cf4550800482d703d40d0400580120c1c158800515b5008e0b580090046014c145889d01fe0b2617c88c680470024011833d05162154550886b03d2111446380f50b660682145c2fb02d72514164828b11520024425816b00460c1c16e84c51696174401283cb01aa218416c8875068e2d0444942d9954220041eb886085170bfc0b5c28b02d62dd4452416b8516008c004816b149e03fc07a80fb112621d41c6886082d70c1c00482d9063e05aa145c2c9114a0b24004828b05e203fc449428b80120a2c452833301f603d41ee886086670024183831b058a1a0c0e9428b86660a2c1648341114a002407a83dd90960f5e2d98874871b033c5ae431f94d60e3c51c428b85160e34452802303d20c1c16280cf02262d74051832f063622a443a839d070622b41e38683063d0e361458341914a002443084a113210a2e1458008820307a40898810800b17441e58051000a165c5178a011572094c080433d80a60022199cb8d00110bc651a800885970f9c5cd423d847a0d045a042c9976e00220e2c4e707ae10b208ac3dd06660ada046c33d0a320eda004c2dd05e2071421482c90012156418d808d11b62d0c2e88a2f0ab20c1c5c083d9022a235a0e2c0090ab20c6c16482ff03890b2617c8009928a00220e2c55d121106d61a58b9e801315640048838811b04ec4194009801206d42ac83070562023426285d1145e107c55284d713b6236441d8b2511c902360da8559056213142e88a2f083e0e344ed8923108100262ac883d05f606d416280230ab20c1c18d81c5107220cc17284c50ba217542e7850f0b6e17a42e08a511056033c00482cb05920fdc1aa83f9035e156426285d10b6e294441580cf0baa294c0e5840b011a0ada1fcc0cf08ce1184283846910820f1c29e8831046e0872004c035000200245908ab707a60cbc4ba882d0a2e20c419ac113066906d62ac81b5107d0e3641c8ac7107506d61c68559036a20f21c6c559071a0fe44a288e287f30e3417d82dd0ab20c1c1fc856f11b62ccc58e4453802e) (ReplayFast.packedGroup 6 0x225c29e8099045e057a070c0e7024e076c0704165809610f40b240e795b213cc276824301cd05960258019076201d406185ab16aa03e4224817303ea139a0afc35f065e0dea055c16302be190c31686eb0d3602ac389415f888a057c34c86fd060a1c1a0b1c6ef0c621c5c055869e82bf095c3788697060a1ba206dc20d0ec61cfc129874c818b1d2435486790f26031431a40c3852a2da2040c293033e27ea025c2fb00ea012c2348b57008a006404081f502be036c09f8a4b141a116422d81bb0da60b545cc82d706c6281c22082bd023e030c5a7840e82bf08840a28b6112ed036e00c81f500ea012c214814d024e03e41208441010b197c32a865d0922195a040c075009611a4022801901020524525845908b61b4c16a8b9905ae0dc42208177057a047c5a780c2810301d402584690762006404089f7088205ca040c14d0266049c07c824103de190c220865880970ec403a8b57008a00641e8844b009607540fa815f02c6059406d811f1496020406f80851502079c24784db08ba060206dc1f501b6106407c812716aa09bc0a6416583ea154c2a48149082a051414984cf06f5036e44f80fd09cd012e22582fb00ea011400c83b107a2012c0b280eb023e052409f8a4b038e092c0c689c315e2037c04280db0f9e11745cc81d9076607f45a781ce83b30464321853303b1036e0d7811f01d62d5c44f81fd058e11741e784db04a2123c06184b5065e072c4f780da858f03ac3698b9905ae030c2d2843a849701145258a0d0032047c0e382fb07620554214845301d22ec4149848708f6117c1e783530496285410a835b0f620a7424f82c707fe1f44298878487ff18f405586ae8767190c3dc42c7858e0dae3218779050a1eea1adc11f113e0944061829d058e2d3c3dc42c784ae1e1c3bc86a7060a1dda14ec29d0eb5030e061899b137629844b4429d8d461d443ae83050ea50a6631986a501561dba126c24d0e99094623b88c2849b1d3c3508749060a1d1a125c231140612320b2c04b076201d400c8165028a27dc4bb845316c2038c11580f909cd059603a814d0266049c07c824102ca0806321868882cb092c333404b876201d4022801909c6012c08f8149027e292c2a98bc515e2114c074404b80ea138c22583b1008a012c4e1820f02ca076c1008505147a154a025c3b1003201d45ab80450852012c0a282ab12ee114c0c9836a841b19f433782510cc9012e03a8b570852154c0a6812100d6049c23083ff0096132c096404b87e6012c3fe41ef84961984335824d0cc5025e44b853d0cf500660678018812b01d40a18b688033025421e809500320ec40f280970126056a0bcc7210e3e14d437f415b827e00cc03a804516ae056a04bc07516ae01141d8801903ca0254019803502f2025c2688ba106b505e604a8019088216cc1d88b5708d228440f281ef006600d41e880a106f6299403d807f06aa285c4fb8a071502123c4fd814d07de2d6426d812105ae141c0bc8643169e0b1c32e820d0a7214cc33a420d91ba19520bcc6590aba19dc1938309076505de295820c81b7014c49283391241006606d83b1142e29ec04a803502f205dc14e801881b7168c0bc8103076227ec04a8075028e01145258459053201d40228a4b15e2116c22c81af08d227dc0c6810301d610fc17d8b9901b614ac5a78897039f08d458981ce81b7227c06d8b4f03f9168e0bc83b1006a07fc04a803302ee29ec0a880cd15f60a7603a8a4b08b2081a14cc207053905e61d8803502f2285c14c417982f20ec401a81ff012a11a4019858b02ee27dc03a803312ee06ec066814c82f305e4098807482f30ec4058803503fe025401985a1088205e21a6c34d0145168600f8a1e8aef00d403e84d1166104de09b8a0c8a5715dc4f087bd0a561dea106c445113d07fe5ab820c83fb07f43aa876683fb07f412b82510ebd07f63a0824d0e8907663ac87cd04a21daa04cc89711360c2419c81d3120902562be83b103b207fc56c85a3012a07940498099008e07f214fc15f089507f656c807502b70dac52540958762076401a80cf0402025451e85a115f502561d8803503b207fc08189fb019e168c0fe809502b508061008151041605da0adc3b115b201d40a4804514960084103845d0b52056c14f45a9808a08c41b5ca0315010a7e2a8829f0dda1bdc1248700853f07c444f4207808a0dac36941fd876200d40ff810303b20bec06780a515f6006c03d807f041608a41d883d100ea292c1bd81fd08be2b4c24185da83fb06bc4fd8ad907620f440fe845d173213541038897053e036e4bf899b01b62472103c5830b4a1d5a0ecc20703b106fe24481bf08c5169e2c188968b4704fc0ff429f8eae0a7c2d145a58b461d0c3ad82490ed9168e3c184070f01160e2c1889a83fb154c2888a5883b307f40cb81d88b4328f453d880883ff07fc2bec29516d201d22aec2c7112d07fe1d881ff03ca075403a84c595b20ec41ad807b04262a041ff846086b700d4268812d0989082e107835b032d07fe1d881ff076215f4107820b112e00d421485bd019e2f7c40880a3058e006c00f880913f605e428284490ab915f61d880350531082e1d8857d03ff07fc1058035032e0a665268176852b0a6414a84628b17007c0a88b1a8afb0ec421483f3006a033c5ef8811014627ec00d801f00f6)))) (q (q (q (ReplayFast.packedGroup 6 0x120c3da87bb0f6e18ec3a983ab0331007600e83b1003206941e8804f006610e404981eb03c2020c12f826903fe026422d8457051a02942ce804702ba059c04d80208133013c1d880190126020c12f81ff03c207ac21c8033060606941e8809f09b602a4175848f0066052c03a814512ee02645404083809e11a40498019076207840f58439006600740d283d1010612fc22d8457141609e40528167142e065c2ce817d020e02e2052c4bf05d6062c16a836306be084c28d848e81070ec400c81a5009e11a40498a110066078404f82bd087202a400e83030852029413c823300ea02ac05380830749029e07880a68157049c07140a791fa03b44ac40a5828e056a049c04f087211a401983b1003206940b980930452027c505825a8127013c01983b1087200640d2817308d209d45058093013f285c1078197139e05fc233409380320ec40d2827d009e11a421c817302ca1e8400e830300ea292c22c820701030c0c1d881a504fa09d45058107046610a415e8083027e0202041cb4f051625fc4b484b9137902061d881a502e608b410a82751416091c0aa84290149013e00e83b1003206941e88ad908960fa402781d503c205840b7808104be09a4063814b008e008404980830d020824243827f06f6026e05c814501c9024e56c848909b613041094081876200640d2844b009e05bc0b081e103aa0f4c56c801d05f60c0c04080930107144428a8b05008e0084041832b0681024e00c83b1034a0c0c17d801d08960f4c02781e102c205bc04081d507a2282c5088279020e2b642be80470a42008424380b904fe021c057837a81032b6424484630a9e075450887cf010203ac0788279051e084c5858882809f0ec400c81a508960f4c00e82fb060607cc0278085142e082c13e8275045e03ac0408553141502062a58092809f0ec400c81a5013607cc02782a3054e0aa40408a0b04b1020656c848908be084c0238035059a032c0a280be809f0ec400c81a50136112c1f483d104ea02040278bc90a9e154c0ee8a04809f0bec04080190762007418181a504ea282c16b827d08960f4c0758727009d020600c83b1034a09f40838275010227342a7408187de00641d881a504fa041c13a8303003a112c56c82fb1416118c147809f0101024e3e78092813f27d424382448103069413a828f141609f40f9844b07a60554065808101d604fc04f40818e4e0202052c49902c61c8c14286fe813f093402782990f1e14dc3d34035808e2a44109401d8032044c1d88019006a07a40d2809f04f609f4144801d0872125c40c8245041e08a40a88480803b007404fc019076207a40d2844306dd007600c83b103d206945a2827d010a007201ac1e9006a01f40868803052213441fa80b701620b3c30f40198606006203fc0b3113e190c0bc404b8df61b9c12486f48033006421c804a803b026c01a80a707ea20441f789f902e200741eb404b8096052403f404f809e156204cc367017d024e2ac8477009d020623b855880ff060402580eb15b20ec400c83eb07a601d40228a4b037601fc08f8443010207d453f80e101be08645c984db08ba1b4c16b85a70942156408c84e503f608d2040c01900ea0ec41e8807f0096110c0618147027e06040aa808101660a4c1218bc50776121c13f80aa8103006403a83b107a22b6403f81f307d2012c08f844301860114525813f030203ac1f58429112e039c040829304862f141dd848702ee026413f8a15053a0ecc10a849f06d5020607481250432026c5408b93045e160a03fc075008a012c00c83b100fe024c53f407f8096040c04081810032110c0598897076201d402581030102060401a8b0f0186051c56c8019013e28dc052817100fe082c1178b051726160a04fc3b100320fac073804b020602040c08035161e03ac56c832f067e2e4c04c409b802e2daa042ca170452082a025c181076200641f4842900ea027c07e808101f2012c0fa84ff08860212025c09f076200640c0807503e603f407c80810096110c56c83b107d20e4404d889f0412106204dc14512ee06ec0228923054a226c1b182d508ba026a025c09f076200640c0807503e603f407c808115b20fac214824f01ce19ec2218075174a080403a804b0ade053426583710c8204b207ec3e9024e2d542218b0b01c60a4c0a08017003e06340fa84ff0f9e152c07e865a831b05c411782290f9e152c07e8225113d027e03a80c3076201140c08ad9006a16f426280cf040607945ef809f01461684040807f02e208a412784ab112d0606223801882ef227c32183b30d7a1eda0b2ca3d0c820dc41f740fd81fa227a0a0c24309b208fc244848081c3154c2a48141052603a45af81db054902561f783e0803300640b2803300ea02540a18b5701c1059656c801900ea02540f9814301c325dc0dd80ca809701d40a1804512ee153c2a9845d06e60b5200cc04b087a2b6400c80e1027e047c02583b100ea0fe406181bb0b5605941078a0708920bc400b8b8e82cb0ec422480a901d1057e224817281c3012c21e804b02ca03845048019085201d450b89f70b56057c07c84490326082c111824f113e19cc348852f174a135434a415f93ee0aea073c53d112d038602584ed09e62b640b2801907620f442148075142e16ac07080f908920bec0c98923091e082c1118229049e) (ReplayFast.packedGroup 6 0x54c020803108d2082c111801d09ee0c0c2768243066611240254069942e083c29f822f147a273c0bf846480c70bec00c803108d201a4036807a8047018c011856c80ff03dc47a406d8852054c00c8041003a00c429f84bd076211a4034830309ee01d4271848908be100c04881f502bd00c617d8030809f0b940274031803210a40a98041003a110c018809d05ca10f4027c08515a900c618182fb05fe10a40a98019008200741728075087a0ec421481530032010400e80690062013c56c8ad503be083c50b81831282281c23e84850a0606943d08baf08ba2a8a027ca111412057a018c30305f610a40a9801900820074224842902a60064020801d0062013c504833305ca285c38686fb09aa14bc388403185f6054c1d880190852010400e806900da10fc0b98a1100fe00c40ba80a905d62d8c172868680ff0ec4034842902a60064020801d00da10fc0b98a11009e0ccc17287090e1a14e437d406d85f601a400c806d00f70b9456a406d80d210a40a98019008200741d88a1102bd01a6214815300320104221801c8097012c053404187e6205a00ec01d00d201042348513018e248c0df406b920625c407a8986808301a400e83b1008201ac11480850872110404f813300d901ae0208069003a0ec40358439088204cc0368aa280d7010400c82fb05ca0ec4034801d018e01ac22581a5055a08ac56a406b95b200641d881f70a322c141ae8a4680d300740348469148501a600c809700d601ec0348041088200740998a17077e01fc040822308b613f203fc3b10f422ebc22d8aa280f70074035804100d211041d8801902e60bac50880ab175d01ae034801d0082054c00c83b10666112c0d2889501362a8a034c439088e0064199870a80830c0c03a401d803a11a40208a17010a082c117855280830ec400c833300fe06940d3801d02a6010404982fb05ca029c03a8469018e2b641558149028a13f40348a81161627ec06d829f00f607d456a4041803a11a41d8807f034e024c03a81a500d6154c23484e30626129c0fa82270a9e010404c851114de0a7a035c4690aa60ec40a98019034e069423482fb014e0ccc17282ff00d6026e149847e81332e6c1fe845d14ad01ae00c82fb05ca0ec40d2809900d5024e223807f8032007423482fb06660b94385405b88a6204202cc32b0135007617f801c809f269c48a899507ce26ca00ec019012e01641d8804f01260c0c03a8145003a0a3403681a500b624b456a406d851a12fc225845b00da13f411482ea803b01641d880930606052c0a28075009e006400e81a513ee098431f8ad50d0e0614202848b06fa01b400a809a803b01641d880930606051403a804f089600744fb817305d6088450682ac803b051403a83b10032007404f82eb015601b202cc04f00b201fc1d881a514160064199844108fe169a03fc059141612fc1d88093060601d402780190896115c22d80a500fe18fc50b822309fa02ec0a18236814b2fa40f08279027e292c20984fc80b30c0c02780190666054c02c80a48103088c04f405981020ec418182fb009e0064199815303d201644d389af122a0cf44ca40ab880a18fa040c303009e006419981530102029602c80a4814f225c481889b07ce2612040c3b10126013c00c833302a6069413e811302e603ac04f808100b20cbc4d389af067226ca027c019009e025e17d82e4809f284400c833302a6013c1048149028a052c25280c50822268c4d483c5135d013e04980970762013c2208a1114162fa400c833302a611fc44a404f9422013c0b9847b142e1482052c9a7135e24544d9889f01fe0c240e940978762024c0528a11034a006404c844100d70ec4181807505f612f400c833308be12242318403147a01ac0de809108a603a408f80f901b6025a04cc44101310296508804f02e6132404f40998896117c24481a50806121412140938606024a02cc0590132278417640938872024a04cc7950f26149c3c8409380320ec41f5809905ca0b640fb8521090e111c0498085074609841f582e5029608744fa80a48127006416c81f70a42121c505815307620fac04c82e50d060f4c053847f0125029e139827913ea051c052c0b506f5026621c8303088e0ec41f48209142200641f5868307a6054c0fb8a0b013209d4049409b817a0da204cca11041202ca049c8971206261c44d898500522ca200cc2ff00310076114831e80330c0c00e801900ea2a8c22d8b5880330ec400c8093060607cc00e831d034a0f4422584fb09e2123c1b289350771024e1d8801903e6007418e80930a3a146458283650c820ee40978213054e00641d8801d03e6024c28e831d0a322c141b28641077204bc10981e1124e110c0d28bda812710e424483bb08c62a8c5104083805600a4415402187de0b3c01a401d876200640d2801d09e2110c21e84f7004209ac3408173091208a40cb40218032007427b843d060600842be84d4809f284426681728043006400e84fb087a2b6427883b107a20c0c0f9848f08c6110c0d28021013e05cc05482eb04e20d7c168832d06ee053403580748043007422183b1003206940f0843d09120c7c4fc84f7141213ec56c84f107a20c0c0f9848f08be118c17d8153085201d4035814d01d600841af852906f60b5c19781f1169e0a2c512899a8043145c35682510f1e)) (q (ReplayFast.packedGroup 6 0x12206cc86b08a22332068c3c111990126170894f06c2272416780490802121450e83b7026a147c5e580cb1045031e04682e1059d023617083ef06c227241ee83fb019602342ed40c589d2099a055c4c705de02aa061c34f177502a623a801908e502061ed8080814f0f1419240a581f613844c880430aca0bbc56f40938336159a045c2db171501d62f88a0080b30a9c151821280af07b41a6401d836e0c6421284b70c1215b40534017802e015c45480590602024c02b8059002e01d400e88ad000a02a4450401d802e015c4198059014a005c02b809301160c240d5801d0c4e030c1c380ef01da0d1c06787150c5e07e42ec857f0181029603a808b00b204245aa812703560a4c052801c8127015c04940a9808a2bcc40480a88187014c32d855f027e1a741d0898880af015c061808b00b20c241808bb51079030e02b808b0612151a02bc057117d02ee1f18b671525015e045813b109e0c5c1ec89ed0366015c2f8800b170901ee1ec869280b3005c02c88a900b201ec46340a78002279203dc08b014e016403d40ad8002158203dc3c10612001416f86e500f617442db8a51022a21ac067863b018215e42bf89ff0c26087c3db837506e21ebc3da8331015a0d62053c8bf00b3005c05388a5014e02ec00b80590116030c1848a790ba228bc1da83811126068c31389c08187029c00b819507e2027c44240a78176022c09d80c306120f6405340c38176022c53c85d106120e041a240bb802e228c45d813b0176213a05fc9b5001605a205dc0bb011502f616d840881770c5c05cc381128502be00288a08127005c4514059904e024c0458017015e016448340af8116024c00b809d1149024e00b80750276228a00bc0af002e024c05ac005116902be17e82f9015d02ce19a8566815f02cc057801c816701d4049808b061202bc19285cf0b9217543028a530ba2165c17080b50da60fdc5ad80b2816b005c46340b392920d541238381006a0ebc1d681af050e073410d82830b5a28b428584d3084d02be049801701160f04463401785fa005a053c9df0be2165442880570366279a04ec30907820e0453c809b8f4a174404bc0071381021e0c783db02b1005e00b8841010e005c049808b0612224426182f9169d021e00b88410126005c045830905f22d3c46583251606174443783cb036a2c4444f403592922eac4bb401d83561c7200bc0930116021c01a8195000a005c1a18af3035a24dc35a4017800a0c2400b82d7064617441e5801d156a221a00ec195121a0b742064017812e00dc067834b06f225d400b801d0133044c52f40878116024c01a82f905c2021c01b80cf06960dfc16184a30da601d2043c09b032a021c3be86b5035a0aa404c409b832a0b7436483c11071026604380750fda0264445846f119102665e780ae810f0c241e08b030986217201ac03505f2021a00ec0051162001453c801d0ba20e5c1e584e900a6240a04bc0051162001418483c1106a2c0c4314087800a22c402cc30907820e0453c8629153100d603a803905f20b845ab8045161a1b4c02c8035019e0d2c51f86031262098c52580a302da029a02cc6d3129201641b18b0d16ae021c1fc8187054a025c2658a3d03ea2a040c840978aa6124c2a84087823e03e446f405992920d8c1af86d3161a0aa404b8087024e0fe45e0805901a2123204bc94906be1b4c586804516ae13445b1809d0801024e04988be806b0b841a580cf07de0dfc27184cb0069024e17e8092801b0e0420f8169001a2f4a049c2f9012e022c04d8099112e20dc45d80ff00a615944f4856714820b84049409d89de0afa04cc8c3106e22ec04c809c81630c545f7849a813306d443280fb1322274404c409d813a20da04cc1b510ca0b8415489490132280204dc08b012e026c03a88bb112e036405885b3002221e2058c897117613a441b80ff10ca009458a409b836a20dc45788bb01362192057c0af057d024e07f8092815f2524507835f09dd025e17e8307032a025a055c0ff13d605ea054c4f906a1029e35a86df03921c0202cc12904720162052c69d074e1ca204fc3db15dd026e04d8aa0813b0244427409b84da157a048c3170855005e00f80168117233404888bd013601bc45382df0115026e03a80910276229a048c0911199025e0d486b481230bf4048807481272e9c1cc83d30fb9024641d8091007222f404d809305c22c3438581ab036a25241af8b5711a2025c15482bf141e13ba04dc00505ae0be446888b3118a252420f84c7113606d41548869004a03ec40680998c3a13741e9855306da28fa04bc8cf10d200945e14091917a0654048807501260b8402286d3107623443f7888d07b624cc23786cf035e233c1e6826309520afa049c005116502460c7888c8117264c4294085836e2eb2040c18f0b2501fe1858bb480f70b7c3c7406b808a142418483c50b9e01ac22a85c9035e0fdc4bb8acd05a901b625b85fe80d701141e283150a1217542e784550c0a17241fb85f905aa0bbc21a4069873629e2031c42504c9016608380e4801301340044017802e0162027c4bb06ad012e10b808a80830b7c2e54031803223c200ec06b01fe01fa00cc2fb003200c4214815300820074025854108d207dc04e804e80970bec031842902a60064020803108d200740348b7b00320b940318a170852) (ReplayFast.packedGroup 6 0x6d42a2803280d30cec0114033800e0ba41738013066e0102003c00500661614009800500660104003842b1099001e002803300d20f044598007078e248c45c406980660104009800509862c0c055888710c606d444a403385f2004c0208069001200cc2158850806701a40048023011a004a011c0130092253c5ea87d90fda06cc3ef803b0045002600382e1059e0fbc009804108520c6c022833b12921b4c5078b4f06c60d7c29280170066116422b82a514ce25dc09684cb01b6153400484dd0126014a034c0130f4a0c94034802500d62de4433804100261e94012832500d60214046c04108560274429406b802617441e58053034226c4035408592da10ac42140698082004c19285d10796165c06383f9035e1b5a003c08d00260014020800701aa213406e83ed036e105c5f54007811a021403482f9000e0104214831b169e149403f406985c201040348048810b001c020842906361fe40248084811b001c0098005008210a418d808d012e026c053802d1165029e2c280a181ea03ec07681a08137010400980530ace29042cc855f000a0be44588bcd0711025e046803d0025023600288b7000e0104214831b06760216467802d878a01fa003c007005a0c2c1848b510676233a016c0070026001402087a5064a00b401285d10baa0bbc1e58a2f14a61814217843100a613741c5809b010a06bc17c808d1161001e0098041009617442e783cb145e15ac02880530002001c0508a8b10ae0c3404b40a185de10c41c5809b13ca0be4428409b85f2232204bc041009617441e5809700a102365ac808d07f20e140d0408d918a030c43440858082072c2058bac805b0104009809b0649004e009800505fa20d2009c2fd002600b203fc471002d01b62ea85cf0c0a01e2009c06d00260bf441d88290d1a010203cc56b075101b617e87d5009101ae020860b10a101a603187d8802701bc009802d85f220e2009c33b00de01a4226883b06121f4c3eb8041078229e42e885d50b9e28bc52985c913be004c20b82d70059004e0208a790ba2165c517838107820c2420f89df14022ba44ed81c507aa137c00982b3033a17f40d781b10c4225dc35f80e080d320ec0208429063611c441f8017061601ac0534041808202d40028041005610b2020c069008200ac17c88a8808301a401588a905fa01a4463804110aa0c3401587f711520fcc41e806d111e01e4469807f119a036453c85d10b9e0f2c30c8b1110fe227411e83fb059501fe01580690fee22a41f9808c80f301a441e8041003a2152036c069107a010442a802b0fee22a41f98ab500da234c13b808d01a101b61e585d10abe15ac034802b0082215445489e50bc600ec4a780d080d30c0c02082fb00560c6c00c884b1066013e00e88aa80970c942f1830d10ad0106037804516ae00ac02088a9107a012c01e88d3009e0b244668309005622a41f98a7901b217441e58053162226c4075889d10fe07a409b858b0929013e0158041067622a2025c041107a011418d888f004e2ad42b385910352053c0ca8add1266163c48886b502ae06bc1ef80a912ee292c29281430c8a012c315404185f60c6c00c802b106622ac01ec06d061603bc2ab40358616011459b80df064500b60e581af006900ae020830105be00ac4c98069118e013c16f802b00d200f44668a790b9e15ac186802d111e02b4034802b007a233453c85d10b6e294443580cf022200bc287830d16422adc1e9832f01422e445678077113a035c43f403d85be01a40158005116a00f446987f70fe60c341b0864107ba032c58f86e5111e17442e785b70ad6294443581110a860cbc05682b8809f013c16f89930055013e034883d016a01a4014802b118e013c068823a809f01a4015830d17aa0d2443f402b85be01a418d813b005603a45b788548057013c034831b027603040278069063604ec42a803d10ae001442682df16e2211c03c8849022e0f6403f8327167217442db82b7065e2df4015884280ff0f1c560885880f301a418d813b10aa00f442b8005109a0b7c5b88847009e1f6c3ec84e906c22f5432083dd108a01e406683d901ee0e0c08882c1065e150a027c069063604ec42a83c910510106034831b104d00f60208069063604ec0278853007a01fc157808501830c044284085883a135a027c07f0602010402740638bde272401d83f713ca15cc0424041808200f2027c069063604ec027884517aa0014426404f80d20c6c09d8851007a0abc071403d80fe0c0403482af118e00f403188cc807b01a400288b517aa0b7c034831b027621fc1cf8005116a21543f887f5061611341578ab3095e1744000803d0b6e2a945908ab714a21084211849d066221ac0278479019e0d842bf8471018218e203fc069063604ec03f883d105201060db804081c70b7c25940698636006407180d5060601a2077c2d70ba61b4a071c30306360064034883f01de0c6c00c8069107e038c1f388ce81df258c42b406985fe01fc41c80ef00d220ea077c2df00fe0abc41c8ab30ba20c2c2db8a51105625b429640ed92da218a068c0d1118d03a6186830910a5039e07981a081cb107c4c4843280f301e442240e3954600645ac82970382061c5cc40e182420c8206fc5d50c0a0a8206dc0a908ae132c25840d5800a22da063c3cb01aa06840294049818e))) (q (q (ReplayFast.packedGroup 6 0x3401882f7007900360038091119d0016017800d000a013a006c2fb001a00940038020801b00bc0068033000e0bcc4554033805e022417c808c801b0034044802f05e60232006c025006600c401280510abe001c024800d119d012601280510abe15ac003802f11561fe402485ed116d00ce04a8007119100c600388d2805f2f1c15a8005007a02cc17a88c88043024c01e400f80d6003c016401f80de01aa003c00705e6001200dc2fd1489001e02e893f000d005601180630082289c009401185fa01aa003c06b05fa001602f801f000a005400d4005800e001400880a91151004602f801f00220054018401180be00c400f800705ea00140108011119a231c43f816b0739004602f8005003e00c4010805d05ea00cc0b58af90abe275c2b38599009a21f40178011113500be0038113005e0f640ca83f101422232026c02105ea00cc57c800d0abd00ce157887b00c22312010c2e3000e0bd41f782cf019e040c2758033016e008446688c7040615dc4478ab50aca27a4023889d0ab6235423682a50106132c12a4047819e13ac1718103016e0b3c01082030aee0fbc02382a703c6028c0ca8809046100ce08180b7019e13ac08182e300420f64349832f12ea028c1bf81e3040900c600c8005009a209a00fc005003e00c404b80ab115100c600f8097000a00cc018846d05ea22d401480510ace29041ec88b113e622e2019ca69000900c600f8097000a1a0c2ef8068803f001c00f88a9000a02ac00fc00500be006c00f8a691169007e2aa82f507b22aa434984dd11620cbc1c984e90c9e044c44a401b9296001602f80050062007c00ac2e30bde005400d80cf06c20df450e89fd027e28ca00fc007000a01cc4198073003e20f2018c031000a0bdc0524031800a01cc4198031000a01cc17a8839055e20ec418831707020f6427480e480630014039883308520014039803107e2065447f82f510720b743638195107620bc1e1809e8063017c214800500e6017400f802f819e04040ed801b019207a45ae811300ae0b8c16782d307de284c02c805b029a04f40cb401f817a20d2002c02f00d60064034800500da017c180896d00460214045400580a60064034801f00be0c040888019000a0fc40ca83d90d8e192c011838f0175007e02f80cf0222015c00c805d0346046c080801f04ba20645098a1b006100be5228053003201a40178301055e00cc04382af00c600b418b812300cd00ce0328061006500be00c806901820abc036805f005e01f45d1806300460c5c1c080c48183017c0678acf065e00641c68069017702ec005408b89d2022a008cbe7002102b615789a480cf107c0d989c5136a15b4033405f800e017a047c32f0bb5022e20f80ad1271020e23682e307de032c01082ab099612b415f405f8106017c454808b015620ca045c08300e6014a041c05f010622d40458a691079022e041807300d1020e553808300e6022a041c05f0106023c41a408b80be00ac0458040816b107c02140a580e620f202fc0b50182030c45488610fce1f94171802500a20fbc2af856b01520d842f782f50076229402f88ad014a0cbc1ee80cb0bb5030e553886b05ea231c059ca2314c2264420b80b2818302d4034805300821a3c55040b5816a030406180c780e620ca061c073105602bc41e40c1816a01cc17a8838816b01ac02083010046014c03480af883e0f642fa40ad92562802030c41f03660182023c015003610dc02340ab84222282054c091114d027e04f846d1081029e4c489aa80c30c5c1c286bb00c102860c7864a80bf144c4a6805f077502762b689e4811b0234012886080f30c6403c409b86222dda04bc46b003102560dc88c6812706e4034408d837222a2003c2f7003100060c7800700020a6a003c18f036e001a03aca9d00e900160028306810f00145a34085800a242a036c005112d01ae002883680d3001445f4065800a26e2031c0051179014e00288a2809700144af4041800a219201ec005118100e6002897c806b00144bd4033800a25e2016c00510f100ae00288ae8047001445d4013800a230a005c00511110026002884e800f0a6c0e5800b0b3e1634043400580560014057802b000a0104003884b061a008c2158832800f0024003802b000a1f9c0208429063601bc4198013114e0c2401683c5115a005c01982d71696074c012874b10c22214140811d01ce224a019c8a7008a1f943f389490da60d7c1b1845914ce25dc43a81210262050c04a898109962efc430402d8056001400988a7061201bc4198041000e1f9c3d284c3064a009444285d110c20a040634009805600140208429063622ac1858033114e0024425806d005a012a019c02b000a22ac004884b036e010450e806302420b5c032400980560014455800900470c04003c02b000a229400383c1078e229c4568361004627f4455402380560014011884b061a229400383c1114e2f5443a8383008215ec03185cf1645001e002802b0082001c011c005005622940208013114e01bc04e8832802700140158035174a22aa004c03d1065001e305884a800b001400485850056001c0c48013000a001c1868009109a2d3417480a100a600cc2b38015007216645d78be1110d002617c800700d2002401180e880d3001c18482e90026010403488c5098e226c3cb888d0072) (ReplayFast.packedGroup 5 0x18c1c08009132200542af852513b200ac02282e10da600041fb842900c6002453380170162116401e40058006008c0088005003201a41a5803700c60e04003800d05860b8401582b1061e029a006c007000a006403483d3083e006430b8068800f2de40b540058002018c1c08009007a001402282e105f60b4c03483f701610016031803d062a0e0401582b105f601a420e800500fe0f0c28484e10019001618a8a948007008c001803d000a001c009c2fb00d1001e0008009067600ac18882b1083a001c0168aa50bfe026a003c0010012042c09c880300d6131c036400580020024001833b005600f40118041000a01ac0008311001226442b386051546141c20d40038002008c00c806900120cec01582b1000a01ac003802d02d60e0c20f801b00261384021881304ce01040138003036a002a00dc02d070601ac00d80410a1a048427a401b800201ac0b5802d00120cec01582b1003201a400d808500da04cc0678aca8037107c1c180190b121734001801b145201dc04c401b8b0e16042cc856503ae2ae2003c00100d60064034800900462e5c00985b3016a0102002c00100de0022000c00500e6001418080010045001652282f50002001441c4001800e01cc000400d8b8a171c31185ff0019001e00e8021000e001400d883f106620ec18c80b8803b0074002883c80430bcc000401d85ee0002006c44f080e14ea000ca45003a00c4036800d000200bc1c6800a801b008400680628043009418c8381006615b4181802117de00e2010c00706060e7c01280330ae2179c18c8123004201fa019c1b714e600b2000c01d000201b4018c025104a17c42b585e500f2189454683e500c600ac09085070c190006000801d860601a2000c01d00020092017c025063200340318381136e0bf4029401d801600bc0d182fd001a00740188052803b034c01281b7000e01741c0801d071601d2018c2af004a10740db8319017e018a017c02d004a10740db831905fa00340318a7313aa15d4056804a803b00d408781c30ca1006e002801b00d6003600e8bd5003600341578007007a00b418c8523000e006c01e81b7063200741b0856d0bfe2794546803b02420b5456b83bc803b006c003803d005600fc04e803d0b2e00740168105025608cc181893d00d100761c18614803701cc0028007001a0abc00e8bd515ce006a00ec005107e201c41a401b800a001c41f81b706320b8c4e483f71319003600682f30036003602980c7000b00740038025001a001443682f3115625b417a88c902d600bc46985df14ee0f6416b88b703a2243a017c2f7004b001c01e402187022afa006c01d000e)) (q (ReplayFast.packedGroup 4 0xcc0158001001a00a42df8569004100a61ec898f001100660138019004e00bc01a8073001e00c401580f50066003401480550ac616e406783d914ea2cac48782d7011e005a01ac0270002009c004802b006602bc012403385e600ba018c027000100ae0138015003b009c015801c805f009c002402d80520092015c2f5127e009e038800305f2014c09d82ff0005009602980710019007600e800e80470bcc00640219322002200fc06f003b01cc00240018002215200dc00110ad00660008844802f0004426401580022142009c001109100460008846801f0004414400d8002212a005c00110a500260008842800f000442c400580020022001c00500060004004813b00a5001600080230006014c0048019007a00140318007008225b4037802d00d603d400789dd00da002c08981a5058a10e432d40078002001403180090006014c011800700de01ac3418a60800f0004004839500de0b5c530806a800b000c01180010012007c1c08019007a0c5402982af084a17342cd8a830abe0ca2001c0130002008c21480050082000c03183810012107c003802d001a00ac037806b1322143402185670242005c170860512ee1b4c0d783f708b22a1c01e400d8002107c0048b490abe264400f40078002002400f8001083e008c00280410006) (ReplayFast.packedGroup 3 0xc8027003a005400180130002007c3fd800e8007009c017802b0032009c0008003000e107c00f800f001a002c01789db008617c42fb800913b227a40198017125e00940b58a83008e006a001c019004e000420f802f00062bcc00a80050012008c013801f001e006400085011321001600c802700062bcc00a8005003e003c0008b41006600440168080800b009c00c8001083e007c007816b00660094016850100a9000e197802100060014179807b0049001600c80710001000e00c8005000604ec014402b85ea0052014c3430049008600f800f00e201aa006c00d00330bdc017400d804e006400f800f12da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17449 : (runProg 6 (evenMask 217) (s17449,get4 s17449 0) p17449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h24 h38 h52 h56 h68 h72 h80 h85 h102 h108 h112
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6130,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1380 91),(R Z2642 u116 116),Z3821⟩,⟨⟨(R u65 Z443 65),(R (R Z6777 u4 4) u68 68),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1558 27),(R u121 Z2935 121),(R Z5161 u56 56)⟩,⟨⟨(R Z694 u16 16),Z6982,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u102 (R u101 Z1940 101) 102),Z3206,(R (R Z5460 u22 22) u56 56)⟩,⟨⟨(R u91 Z970 91),Z7383,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z2278 37),Z3441,(R Z5743 u56 56)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6654,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1421 91),(R u37 Z2712 37),Z3882⟩,⟨⟨Z507,(R (R Z6839 u4 4) u68 68),Z507,Z507⟩,(R Z1629 u16 16),(R u121 Z2973 121),Z5237⟩,⟨⟨Z724,Z7026,Z724,Z724⟩,(R (R Z2033 u8 8) u38 38),Z3260,(R (R Z5492 u22 22) u112 112)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z7762,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2386,Z3550,Z5780⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6730 u4 4) u68 68),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1494 u85 85),(R u102 Z2795 102),(R Z5066 u112 112)⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),(R (R Z6861 u4 4) u68 68),(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,(R u102 Z1756 102),(R u121 (R u91 Z3040 91) 121),Z5381⟩,⟨⟨(R u80 Z806 80),Z7142,(R u80 Z806 80),(R u80 Z806 80)⟩,Z2152,Z3294,(R Z5591 u112 112)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z7846,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2437,Z3642,(R Z5852 u112 112)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6754 u4 4) u68 68),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1531,(R (R Z2855 u103 103) u117 117),Z5115⟩,⟨⟨(R Z665 u69 69),Z6898,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u108 Z1846 108),Z3172,(R Z5428 u22 22)⟩,⟨⟨Z918,Z7256,Z918,Z918⟩,(R u108 Z2201 108),Z3373,(R Z5668 u56 56)⟩,⟨Z1344,(R u52 Z2557 52),Z3746,(R (R Z5974 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6198,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1385 91),(R u52 Z2650 52),Z3841⟩,⟨⟨Z459,(R (R Z6798 u4 4) u68 68),Z459,Z459⟩,(R u91 Z1580 91),(R u121 Z2941 121),(R (R Z5174 u56 56) u112 112)⟩,⟨⟨(R u80 Z701 80),Z6998,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u37 Z1960 37),Z3219,(R (R Z5466 u22 22) u112 112)⟩,⟨⟨(R u91 Z982 91),Z7700,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2332,Z3449,(R Z5754 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6713 u4 4) u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1425 91),Z2753,(R (R Z4659 u56 56) u112 112)⟩,⟨⟨Z511,(R (R Z6845 u4 4) u68 68),Z511,Z511⟩,(R u80 Z1648 80),(R u121 Z2977 121),(R Z5270 u112 112)⟩,⟨⟨(R u80 Z753 80),Z7047,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u72 Z2056 72),Z3267,(R (R Z5505 u22 22) u56 56)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z7782,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2398,Z3603,(R Z5785 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6737 u4 4) u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1501,(R u102 Z2799 102),(R Z5081 u112 112)⟩,⟨⟨(R u80 Z592 80),(R (R Z6872 u4 4) u68 68),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1787,(R u108 Z3094 108),(R (R Z5399 u56 56) u112 112)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z7161,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u108 Z2157 108),(R Z3311 u112 112),(R Z5610 u112 112)⟩,⟨(R u24 Z1206 24),(R (R Z2458 u16 16) u44 44),Z3666,(R Z5858 u56 56)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (R Z6759 u4 4) u68 68),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1538,Z2887,Z5124⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6906,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u37 Z1880 37),Z3178,(R Z5434 u22 22)⟩,⟨⟨Z924,Z7271,Z924,Z924⟩,Z2222,Z3380,(R Z5694 u56 56)⟩,⟨Z1350,Z2585,Z3756,(R (R Z5994 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6362,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1391 91),(R u52 Z2657 52),Z3863⟩,⟨⟨Z488,(R (R Z6805 u4 4) u68 68),Z488,Z488⟩,(R u91 Z1591 91),(R u57 Z2947 57),(R Z5187 u56 56)⟩,⟨⟨(R u80 Z708 80),Z7006,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u37 Z1970 37),Z3239,(R Z5472 u22 22)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z7736,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,Z2345,Z3495,(R Z5771 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6720 u4 4) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1446,(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z4964 u22 22)⟩,⟨⟨(R u91 Z544 91),(R (R Z6850 u4 4) u68 68),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2981 121),(R (R Z5320 u22 22) u112 112)⟩,⟨⟨(R u80 Z758 80),Z7085,(R u80 Z758 80),(R u80 Z758 80)⟩,Z2122,Z3274,Z5545⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z7788,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,Z2406,Z3619,(R Z5812 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z6742 u4 4) u68 68),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,Z1507,(R Z2829 u56 56),(R Z5088 u22 22)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z6877 u4 4) u68 68),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R (R Z1813 u97 97) u103 103),(R u57 Z3112 57),Z5405⟩,⟨⟨(R u65 Z859 65),Z7172,(R u65 Z859 65),(R u65 Z859 65)⟩,Z2163,(R Z3315 u112 112),(R Z5621 u56 56)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z2537 u97 97) u117 117),Z3690,(R Z5871 u56 56)⟩⟩,⟨⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z6765 u4 4) u68 68),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1545,(R (R Z2908 u88 88) u116 116),Z5136⟩,⟨⟨Z678,Z6921,Z678,Z678⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3193,(R Z5442 u22 22)⟩,⟨⟨Z930,Z7344,Z930,Z930⟩,(R u108 Z2257 108),Z3386,(R Z5713 u56 56)⟩,⟨Z1354,(R Z2590 u116 116),Z3810,(R (R Z6017 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6578,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1398 27),(R u52 Z2667 52),Z3875⟩,⟨⟨Z497,(R (R Z6833 u4 4) u68 68),Z497,Z497⟩,(R u91 Z1598 91),(R u57 Z2952 57),(R Z5211 u22 22)⟩,⟨⟨(R u80 Z713 80),Z7011,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u37 Z1974 37),Z3251,(R (R Z5488 u22 22) u112 112)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z7743,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,(R Z2354 u38 38),Z3524,(R Z5775 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6725 u4 4) u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1476,(R u102 Z2791 102),(R Z5032 u56 56)⟩,⟨⟨(R u91 Z554 91),(R (R Z6855 u4 4) u68 68),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1734 u38 38),(R u57 (R u27 Z3012 27) 57),Z5376⟩,⟨⟨Z765,Z7134,Z765,Z765⟩,(R Z2143 u44 44),Z3283,Z5572⟩,⟨⟨(R u21 Z1164 21),Z7803,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3635,(R (R Z5848 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z6747 u4 4) u68 68),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1516,Z2839,(R (R Z5095 u22 22) u112 112)⟩,⟨⟨(R Z642 u5 5),Z6885,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1819,(R u121 Z3144 121),(R Z5412 u56 56)⟩,⟨⟨(R Z906 u22 22),Z7187,(R Z906 u22 22),(R Z906 u22 22)⟩,(R Z2194 u44 44),Z3331,(R Z5647 u56 56)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u52 Z2553 52),Z3715,(R (R Z5958 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6771 u4 4) u68 68),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1550,(R u57 Z2929 57),(R Z5150 u112 112)⟩,⟨⟨Z688,Z6926,Z688,Z688⟩,(R u102 (R u101 Z1936 101) 102),Z3200,(R Z5452 u22 22)⟩,⟨⟨Z934,Z7371,Z934,Z934⟩,(R (R u108 Z2271 108) u112 112),Z3432,(R (R Z5734 u56 56) u112 112)⟩,⟨(R u27 Z1365 27),(R u52 Z2600 52),Z3816,(R (R Z6022 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6146,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1381 91),(R Z2644 u116 116),Z3823⟩,⟨⟨(R u65 Z447 65),(R (R Z6778 u4 4) u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u27 Z1559 27),(R u121 Z2938 121),(R Z5165 u112 112)⟩,⟨⟨(R u80 Z698 80),Z6983,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u102 (R u101 Z1941 101) 102),Z3207,(R Z5461 u22 22)⟩,⟨⟨(R u91 Z971 91),Z7387,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z2285 37),Z3443,(R Z5747 u56 56)⟩⟩,⟨⟨⟨Z35,Z6678,Z35,Z35⟩,(R u91 Z1422 91),(R u37 Z2714 37),Z3887⟩,⟨⟨Z508,(R (R Z6840 u4 4) u68 68),Z508,Z508⟩,(R u80 Z1635 80),(R u121 Z2974 121),(R Z5243 u56 56)⟩,⟨⟨Z739,Z7029,Z739,Z739⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3263,(R (R Z5493 u22 22) u112 112)⟩,⟨⟨Z1138,Z7770,Z1138,Z1138⟩,Z2388,Z3564,Z5782⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6731 u4 4) u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1495 u85 85),(R u102 Z2796 102),Z5072⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6862 u4 4) u68 68),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R Z1762 u97 97),(R u121 (R u91 Z3041 91) 121),(R Z5383 u112 112)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z7143,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u108 Z2154 108),Z3299,(R Z5594 u56 56)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2438,Z3645,(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6755 u4 4) u68 68),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1534,(R (R Z2856 u103 103) u117 117),Z5116⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6899,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u108 Z1849 108),Z3173,(R Z5431 u22 22)⟩,⟨⟨Z920,Z7259,Z920,Z920⟩,(R u108 Z2205 108),Z3375,Z5670⟩,⟨Z1345,Z2560,Z3749,(R (R Z5986 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6202,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1387 91),(R u52 Z2651 52),Z3854⟩,⟨⟨Z471,(R (R Z6800 u4 4) u68 68),Z471,Z471⟩,(R u91 Z1584 91),(R u121 Z2942 121),(R Z5175 u112 112)⟩,⟨⟨Z702,Z7001,Z702,Z702⟩,(R u37 Z1961 37),Z3233,(R (R Z5469 u22 22) u56 56)⟩,⟨⟨Z985,Z7725,Z985,Z985⟩,Z2339,Z3456,Z5759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6714 u4 4) u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1427 91),Z2758,(R Z4937 u22 22)⟩,⟨⟨(R u27 Z518 27),(R (R Z6846 u4 4) u68 68),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u80 Z1651 80),(R u121 Z2978 121),Z5276⟩,⟨⟨(R u80 Z754 80),Z7058,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u121 Z2106 121),Z3268,(R Z5506 u22 22)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z7784,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,Z2401,Z3613,Z5787⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z6738 u4 4) u68 68),(R Z139 u68 68),(R Z139 u68 68)⟩,Z1503,(R Z2801 u117 117),Z5082⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z6873 u4 4) u68 68),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,Z1788,(R u108 Z3097 108),(R Z5401 u112 112)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z7162,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u108 Z2158 108),Z3312,(R Z5613 u56 56)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z2460 u16 16) u44 44),Z3668,(R Z5863 u56 56)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z6761 u4 4) u68 68),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1539,Z2888,Z5125⟩,⟨⟨Z671,Z6907,Z671,Z671⟩,(R u37 Z1882 37),Z3180,(R (R Z5436 u22 22) u112 112)⟩,⟨⟨Z926,Z7282,Z926,Z926⟩,(R u108 Z2251 108),Z3382,(R Z5702 u56 56)⟩,⟨Z1351,Z2586,Z3758,(R (R Z5998 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6382,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1393 91),(R u52 Z2661 52),Z3864⟩,⟨⟨Z491,(R (R Z6829 u4 4) u68 68),Z491,Z491⟩,(R u91 Z1592 91),(R u57 Z2948 57),(R Z5188 u56 56)⟩,⟨⟨(R u80 Z709 80),Z7007,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u37 Z1971 37),Z3245,(R (R Z5474 u22 22) u112 112)⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z7739,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z2348,Z3496,(R Z5772 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6721 u4 4) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1447,(R (R Z2778 u22 22) u38 38),Z5002⟩,⟨⟨(R u91 Z546 91),(R (R Z6851 u4 4) u68 68),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2982 121),(R Z5321 u22 22)⟩,⟨⟨(R u80 Z759 80),Z7123,(R u80 Z759 80),(R u80 Z759 80)⟩,Z2134,Z3276,Z5546⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z7790,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,Z2407,Z3620,(R Z5813 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z6743 u4 4) u68 68),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,Z1510,(R Z2830 u56 56),(R Z5089 u22 22)⟩,⟨⟨Z618,(R (R Z6881 u4 4) u68 68),Z618,Z618⟩,(R (R Z1814 u97 97) u103 103),(R u57 Z3118 57),Z5407⟩,⟨⟨(R u65 Z866 65),Z7177,(R u65 Z866 65),(R u65 Z866 65)⟩,Z2168,(R Z3316 u112 112),(R (R Z5634 u56 56) u112 112)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2541,Z3691,(R (R Z5953 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z6768 u4 4) u68 68),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1547,(R (R Z2910 u88 88) u116 116),(R Z5144 u56 56)⟩,⟨⟨Z679,Z6922,Z679,Z679⟩,(R u102 (R u101 Z1932 101) 102),Z3195,(R Z5443 u22 22)⟩,⟨⟨Z931,Z7347,Z931,Z931⟩,(R u108 Z2259 108),Z3388,Z5714⟩,⟨Z1355,(R Z2591 u116 116),Z3811,(R (R Z6018 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6606,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1399 27),(R (R u52 Z2673 52) u56 56),Z3879⟩,⟨⟨Z499,(R (R Z6834 u4 4) u68 68),Z499,Z499⟩,Z1606,(R u57 Z2953 57),(R (R Z5215 u22 22) u112 112)⟩,⟨⟨Z714,Z7013,Z714,Z714⟩,Z2011,Z3252,(R (R Z5489 u22 22) u112 112)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z7747,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,Z2374,Z3525,Z5776⟩⟩,⟨⟨⟨Z88,(R (R Z6726 u4 4) u68 68),Z88,Z88⟩,Z1477,Z2792,(R (R Z5038 u56 56) u112 112)⟩,⟨⟨(R u91 Z557 91),(R (R Z6857 u4 4) u68 68),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1735 u38 38),(R u57 (R u27 Z3015 27) 57),Z5377⟩,⟨⟨Z770,Z7135,Z770,Z770⟩,(R u108 Z2144 108),(R Z3285 u56 56),Z5574⟩,⟨⟨Z1193,Z7807,Z1193,Z1193⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3637,(R (R Z5849 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u102 (R u72 Z289 72) 102),(R (R Z6748 u4 4) u68 68),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,Z1519,Z2841,(R (R Z5098 u22 22) u56 56)⟩,⟨⟨(R Z643 u5 5),Z6891,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u52 Z1821 52),(R (R Z3155 u109 109) u117 117),(R Z5421 u22 22)⟩,⟨⟨Z910,Z7238,Z910,Z910⟩,(R Z2195 u44 44),Z3337,(R Z5648 u56 56)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u52 Z2554 52),Z3716,(R (R Z5960 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z6773 u4 4) u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1551,(R u121 Z2931 121),(R Z5153 u56 56)⟩,⟨⟨Z689,Z6927,Z689,Z689⟩,(R u102 (R u101 Z1937 101) 102),Z3202,(R Z5454 u22 22)⟩,⟨⟨Z935,Z7372,Z935,Z935⟩,(R (R u108 Z2272 108) u112 112),Z3433,(R Z5735 u112 112)⟩,⟨(R u27 Z1372 27),Z2632,Z3817,Z6058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6148,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1383 91),(R Z2645 u116 116),Z3824⟩,⟨⟨(R u65 Z450 65),(R (R Z6796 u4 4) u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1560 27),(R u121 Z2939 121),Z5171⟩,⟨⟨(R u80 Z699 80),Z6986,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u102 Z1957 102),Z3209,(R Z5462 u22 22)⟩,⟨⟨(R u91 Z977 91),Z7688,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z2291 37),Z3446,(R Z5748 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6682,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1423 91),(R u37 (R u21 Z2716 21) 37),Z3891⟩,⟨⟨Z509,(R (R Z6842 u4 4) u68 68),Z509,Z509⟩,(R u80 Z1642 80),(R u121 Z2975 121),Z5258⟩,⟨⟨(R u80 Z751 80),Z7030,(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3264,(R (R Z5503 u22 22) u56 56)⟩,⟨⟨Z1139,Z7773,Z1139,Z1139⟩,Z2389,Z3569,(R Z5783 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6732 u4 4) u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1499 u85 85),Z2797,(R Z5073 u22 22)⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R (R Z6869 u4 4) u68 68),(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,Z1765,(R Z3075 u44 44),Z5388⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z7144,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u108 Z2155 108),Z3301,(R Z5601 u112 112)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2443,Z3661,Z5854⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6756 u4 4) u68 68),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1535,(R Z2857 u103 103),Z5117⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6900,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R (R Z1867 u68 68) u116 116),Z3174,(R Z5432 u22 22)⟩,⟨⟨Z921,Z7264,Z921,Z921⟩,Z2207,Z3376,Z5671⟩,⟨Z1347,Z2574,Z3750,(R (R Z5990 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6214,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1389 91),(R u52 Z2655 52),Z3858⟩,⟨⟨Z475,(R (R Z6801 u4 4) u68 68),Z475,Z475⟩,(R u91 Z1586 91),(R u121 Z2943 121),(R Z5177 u112 112)⟩,⟨⟨Z703,Z7003,Z703,Z703⟩,(R u37 Z1962 37),Z3234,(R Z5470 u22 22)⟩,⟨⟨Z989,Z7733,Z989,Z989⟩,Z2341,Z3489,Z5760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6715 u4 4) u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1428 91),(R (R Z2774 u38 38) u56 56),(R (R Z4959 u22 22) u112 112)⟩,⟨⟨(R u27 Z522 27),(R (R Z6847 u4 4) u68 68),(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1654 u88 88),(R u121 Z2979 121),(R (R Z5294 u56 56) u112 112)⟩,⟨⟨(R u80 Z755 80),Z7062,(R u80 Z755 80),(R u80 Z755 80)⟩,(R (R Z2112 u97 97) u109 109),Z3270,(R Z5507 u22 22)⟩,⟨⟨(R Z1147 u88 88),Z7785,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2403,Z3614,Z5788⟩⟩,⟨⟨⟨Z247,(R (R Z6739 u4 4) u68 68),Z247,Z247⟩,Z1504,Z2806,(R Z5084 u56 56)⟩,⟨⟨(R u80 Z603 80),(R (R Z6875 u4 4) u68 68),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1799,(R Z3100 u116 116),Z5403⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z7164,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u108 Z2159 108),(R Z3313 u112 112),Z5615⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R u121 Z2516 121),Z3670,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6762 u4 4) u68 68),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1543,Z2893,Z5127⟩,⟨⟨Z676,Z6911,Z676,Z676⟩,(R u37 Z1883 37),Z3186,(R (R Z5439 u22 22) u56 56)⟩,⟨⟨Z927,Z7285,Z927,Z927⟩,(R u108 Z2252 108),Z3384,(R Z5703 u56 56)⟩,⟨Z1352,(R Z2588 u116 116),Z3763,(R (R Z6006 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6498,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1394,(R u52 Z2662 52),Z3866⟩,⟨⟨Z492,(R (R Z6830 u4 4) u68 68),Z492,Z492⟩,(R u91 Z1596 91),(R u57 Z2949 57),(R Z5189 u56 56)⟩,⟨⟨(R u80 Z710 80),Z7008,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u37 Z1972 37),Z3246,(R (R Z5477 u22 22) u56 56)⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z7740,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,(R Z2351 u38 38),Z3517,(R Z5773 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6722 u4 4) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1455 21),(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z5014 u112 112)⟩,⟨⟨(R u91 Z548 91),(R (R Z6853 u4 4) u68 68),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1712,Z2998,(R (R Z5323 u22 22) u56 56)⟩,⟨⟨(R u80 Z760 80),Z7128,(R u80 Z760 80),(R u80 Z760 80)⟩,Z2135,Z3277,Z5548⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z7794,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2427,Z3632,(R (R Z5819 u56 56) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z6745 u4 4) u68 68),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,Z1512,(R Z2831 u56 56),(R Z5090 u22 22)⟩,⟨⟨Z628,(R (R Z6882 u4 4) u68 68),Z628,Z628⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z3132 121),(R Z5408 u56 56)⟩,⟨⟨Z883,Z7178,Z883,Z883⟩,Z2170,Z3322,(R Z5636 u112 112)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u52 Z2542 52),Z3694,(R (R Z5954 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R Z6769 u4 4) u68 68),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,Z1548,(R (R Z2911 u88 88) u116 116),Z5146⟩,⟨⟨Z680,Z6923,Z680,Z680⟩,(R u102 (R u101 Z1933 101) 102),Z3197,(R Z5444 u22 22)⟩,⟨⟨Z932,Z7364,Z932,Z932⟩,(R u108 Z2263 108),Z3390,Z5716⟩,⟨Z1356,(R Z2593 u116 116),Z3813,(R (R Z6019 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6610,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1401 27),(R u37 Z2703 37),Z3880⟩,⟨⟨Z505,(R (R Z6836 u4 4) u68 68),Z505,Z505⟩,(R u24 Z1608 24),(R u57 Z2954 57),(R (R Z5218 u22 22) u56 56)⟩,⟨⟨Z716,Z7015,Z716,Z716⟩,Z2016,Z3257,(R (R (R Z5490 u22 22) u56 56) u112 112)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z7754,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R (R Z2378 u109 109) u112 112),Z3545,Z5778⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6728 u4 4) u68 68),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1483,(R u102 Z2793 102),(R Z5040 u112 112)⟩,⟨⟨(R u91 Z558 91),(R (R Z6858 u4 4) u68 68),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1737 u38 38),(R u121 (R u91 Z3029 91) 121),(R Z5378 u56 56)⟩,⟨⟨Z776,Z7136,Z776,Z776⟩,(R u108 Z2145 108),(R Z3288 u56 56),Z5578⟩,⟨⟨Z1194,Z7811,Z1194,Z1194⟩,(R (R Z2433 u103 103) u112 112),Z3639,(R Z5850 u112 112)⟩⟩,⟨⟨⟨Z300,(R (R Z6750 u4 4) u68 68),Z300,Z300⟩,(R Z1524 u22 22),Z2850,(R Z5099 u22 22)⟩,⟨⟨Z647,Z6892,Z647,Z647⟩,(R u52 Z1824 52),Z3158,(R Z5426 u22 22)⟩,⟨⟨Z911,Z7242,Z911,Z911⟩,(R u108 Z2197 108),Z3339,(R Z5649 u56 56)⟩,⟨Z1330,(R u52 Z2555 52),Z3718,(R (R Z5962 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6774 u4 4) u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1552,(R u121 Z2932 121),Z5155⟩,⟨⟨Z690,Z6931,Z690,Z690⟩,(R u102 (R u101 Z1938 101) 102),Z3204,(R Z5455 u22 22)⟩,⟨⟨(R u91 Z964 91),Z7374,(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R u108 Z2274 108) u112 112),Z3437,(R Z5736 u112 112)⟩,⟨(R u91 Z1378 91),Z2633,Z3818,Z6070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6162,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1384 91),(R u52 Z2649 52),Z3835⟩,⟨⟨Z455,(R (R Z6797 u4 4) u68 68),Z455,Z455⟩,(R u27 Z1572 27),(R u121 Z2940 121),(R Z5172 u112 112)⟩,⟨⟨(R u80 Z700 80),Z6995,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u37 Z1959 37),Z3211,(R Z5463 u22 22)⟩,⟨⟨(R u91 Z980 91),Z7699,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2329,Z3447,(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6686,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1424 91),(R u37 (R u21 Z2720 21) 37),(R (R Z4355 u22 22) u56 56)⟩,⟨⟨Z510,(R (R Z6843 u4 4) u68 68),Z510,Z510⟩,(R u80 Z1644 80),(R u121 Z2976 121),(R Z5264 u56 56)⟩,⟨⟨(R u80 Z752 80),Z7043,(R u80 Z752 80),(R u80 Z752 80)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3265,(R (R Z5504 u22 22) u56 56)⟩,⟨⟨Z1140,Z7775,Z1140,Z1140⟩,Z2392,Z3595,(R Z5784 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6734 u4 4) u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1500,(R u102 Z2798 102),Z5079⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R (R Z6871 u4 4) u68 68),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,Z1786,(R u108 Z3090 108),(R Z5397 u112 112)⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z7158,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u108 Z2156 108),Z3303,Z5608⟩,⟨(R Z1199 u88 88),Z2449,Z3663,(R Z5857 u56 56)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6758 u4 4) u68 68),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1537,(R (R Z2858 u103 103) u117 117),(R Z5123 u56 56)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6901,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u37 Z1879 37),Z3175,(R Z5433 u22 22)⟩,⟨⟨Z923,Z7267,Z923,Z923⟩,Z2211,Z3378,(R Z5691 u112 112)⟩,⟨Z1348,Z2577,Z3754,(R (R Z5992 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6262,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1390 91),(R u52 Z2656 52),Z3859⟩,⟨⟨Z484,(R (R Z6803 u4 4) u68 68),Z484,Z484⟩,(R u91 Z1590 91),(R u121 Z2945 121),(R Z5179 u56 56)⟩,⟨⟨Z705,Z7004,Z705,Z705⟩,(R u37 Z1969 37),Z3236,(R Z5471 u22 22)⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z7735,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,Z2342,Z3491,(R (R Z5770 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6717 u4 4) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1429 91),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z4962 u22 22) u56 56)⟩,⟨⟨(R u91 Z541 91),(R (R Z6848 u4 4) u68 68),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2980 121),(R Z5296 u112 112)⟩,⟨⟨(R u80 Z757 80),Z7067,(R u80 Z757 80),(R u80 Z757 80)⟩,Z2117,Z3271,(R Z5508 u22 22)⟩,⟨⟨Z1148,Z7786,Z1148,Z1148⟩,Z2404,Z3615,(R (R Z5798 u56 56) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6740 u4 4) u68 68),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1506,(R Z2827 u56 56),Z5086⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z6876 u4 4) u68 68),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R (R Z1812 u97 97) u103 103),(R u57 Z3106 57),(R Z5404 u56 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7166,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2161,(R Z3314 u112 112),Z5616⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R u121 Z2529 121),Z3689,(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z6763 u4 4) u68 68),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1544,Z2899,Z5128⟩,⟨⟨Z677,Z6916,Z677,Z677⟩,(R u37 Z1885 37),Z3188,(R Z5441 u22 22)⟩,⟨⟨Z929,Z7286,Z929,Z929⟩,(R u108 Z2253 108),Z3385,Z5708⟩,⟨Z1353,(R Z2589 u116 116),Z3799,(R (R Z6010 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6570,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1397 27),(R u52 Z2663 52),Z3868⟩,⟨⟨Z495,(R (R Z6831 u4 4) u68 68),Z495,Z495⟩,(R u91 Z1597 91),(R u57 Z2950 57),(R Z5209 u22 22)⟩,⟨⟨(R u80 Z711 80),Z7010,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u37 Z1973 37),Z3247,(R Z5479 u22 22)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z7742,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,(R Z2353 u38 38),Z3519,Z5774⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6723 u4 4) u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1470,Z2790,Z5020⟩,⟨⟨(R u91 Z550 91),(R (R Z6854 u4 4) u68 68),(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1733 u38 38),(R u57 (R u27 Z3003 27) 57),Z5334⟩,⟨⟨Z764,Z7131,Z764,Z764⟩,(R Z2139 u44 44),Z3280,Z5550⟩,⟨⟨(R u24 Z1158 24),Z7795,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3633,(R (R Z5847 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z6746 u4 4) u68 68),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1513,Z2837,(R Z5091 u22 22)⟩,⟨⟨(R Z640 u5 5),Z6884,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1818,(R u121 Z3138 121),Z5409⟩,⟨⟨(R Z904 u22 22),Z7182,(R Z904 u22 22),(R Z904 u22 22)⟩,(R Z2193 u44 44),Z3326,(R Z5639 u56 56)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u52 Z2552 52),Z3696,(R (R Z5955 u4 4) u68 68)⟩⟩,⟨⟨⟨Z406,(R (R Z6770 u4 4) u68 68),Z406,Z406⟩,Z1549,(R u57 Z2917 57),Z5148⟩,⟨⟨Z681,Z6924,Z681,Z681⟩,(R u102 (R u101 Z1934 101) 102),Z3199,(R (R Z5450 u22 22) u56 56)⟩,⟨⟨Z933,Z7365,Z933,Z933⟩,(R u108 Z2264 108),Z3417,(R Z5721 u56 56)⟩,⟨Z1357,Z2594,Z3814,(R (R Z6020 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6618,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1404 27),(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨⟨Z506,(R (R Z6838 u4 4) u68 68),Z506,Z506⟩,(R u24 Z1621 24),(R u57 Z2956 57),(R Z5220 u22 22)⟩,⟨⟨Z722,Z7022,Z722,Z722⟩,(R (R Z2032 u38 38) u56 56),Z3259,(R (R Z5491 u22 22) u112 112)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z7758,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,Z2382,Z3546,(R Z5779 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6729 u4 4) u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1489,Z2794,Z5065⟩,⟨⟨Z560,(R (R Z6860 u4 4) u68 68),Z560,Z560⟩,(R u102 Z1755 102),(R u121 (R u91 Z3038 91) 121),Z5379⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z7139,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u108 Z2147 108),Z3291,Z5588⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z7835,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R (R Z2434 u103 103) u109 109),Z3641,(R Z5851 u112 112)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z6753 u4 4) u68 68),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1527,(R (R Z2853 u103 103) u117 117),(R Z5100 u22 22)⟩,⟨⟨Z650,Z6895,Z650,Z650⟩,(R u52 Z1830 52),Z3166,(R (R Z5427 u22 22) u56 56)⟩,⟨⟨Z914,Z7249,Z914,Z914⟩,(R u108 Z2198 108),Z3372,(R Z5656 u112 112)⟩,⟨Z1331,(R u52 Z2556 52),Z3743,(R (R Z5966 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z6776 u4 4) u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1554 27),(R u121 Z2934 121),Z5156⟩,⟨⟨Z691,Z6956,Z691,Z691⟩,(R u102 (R u101 Z1939 101) 102),Z3205,(R (R Z5457 u22 22) u112 112)⟩,⟨⟨(R u91 Z967 91),Z7376,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R u108 Z2275 108) u112 112),Z3439,(R Z5737 u112 112)⟩,⟨(R u91 Z1379 91),Z2639,Z3820,Z6082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17449 ok17449)
